import OMAStatements.S_oeis_a362884

-- Credit: @siddsg7
/-! Both conjectures for A362884 follow from the exact period-44 pattern of its
2-adic valuations. Put b(n)=a(n)/4 and y(n)=b(n)b(n+1)b(n+2). The eight-term
polynomial recurrence for b excludes odd denominators, and the valuation of y gives
the sum of three consecutive valuations of b. Two initial valuations then fix them all.

Mercio gave the polynomial recurrence and proposed following 11-step 2-adic neighborhoods
for the companion sequence A276175 (https://math.stackexchange.com/questions/1905063).
The companion valuation pattern was identified in Sil's A276175 formalization
(https://github.com/TheSil/mse_1905063, commit 2e5b1c397ae89af800c4aee585a9d0eac982d962).

The independent certificate below uses 32 neighborhoods, each advanced by 11 terms.
A row stores an integer center, four linear coefficients, a precision, and a valuation.
The initial perturbations have 2-adic orders at least 6, 7, 7, and 6, respectively.
Cross-multiplication bounds the error of each affine approximation before cancellation.
The last four rows of each neighborhood land in the next, and the last neighborhood
returns to the first. Every divisibility test in the table is decided by the Lean kernel. -/

namespace DyadicRecurrence
open OMA.S_oeis_a362884

def b (n : ℕ) : ℚ := a n / 4

theorem apos (n : ℕ) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => norm_num [a]
    | n + 4 =>
      rw [a]
      have h0 := ih n (by omega)
      have h1 := ih (n+1) (by omega)
      have h2 := ih (n+2) (by omega)
      have h3 := ih (n+3) (by omega)
      positivity

theorem exchange (n : ℕ) : b n * b (n+4) = b (n+1) * b (n+2) * b (n+3) + 1 := by
  simp only [b, a.eq_5]
  field_simp [(apos n).ne']
  ring

private theorem polynomial_update {r s t u v w x y z : ℚ} (hv : v ≠ 0)
    (h0 : r*v = s*t*u+1) (h1 : s*w = t*u*v+1) (h2 : t*x = u*v*w+1)
    (h3 : u*y = v*w*x+1) (h4 : v*z = w*x*y+1) :
    z = r*w*x*y - ((t*u)+(u*w)+(w*x)) -
      v*((t*u)*(u*w)+(t*u)*(w*x)+(u*w)*(w*x)) - v^2*((t*u)*(u*w)*(w*x)) := by
  have H : s*t*u*(w*x*y) = (t*u*v+1)*(u*v*w+1)*(v*w*x+1) := by
    rw [← h1, ← h2, ← h3]
    ring
  apply mul_left_cancel₀ hv
  linear_combination h4 - H - w*x*y*h0

/-- Every normalized term belongs to every subring containing its first eight terms. -/
theorem ring_of_eight (R : Subring ℚ) (h : ∀ i < 8, b i ∈ R) (n : ℕ) : b n ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 8
    · exact h n hn
    · obtain ⟨j, rfl⟩ : ∃ j, n = j+8 := ⟨n-8, by omega⟩
      have hv : b (j+4) ≠ 0 := (div_pos (apos _) (by norm_num : (0:ℚ) < 4)).ne'
      rw [polynomial_update hv (exchange j) (exchange (j+1)) (exchange (j+2))
          (exchange (j+3)) (exchange (j+4))]
      have mem (i : ℕ) (hi : i < 8) : b (j+i) ∈ R := ih _ (by omega)
      have m0 := ih j (by omega)
      have m2 := mem 2 (by omega)
      have m3 := mem 3 (by omega)
      have m4 := mem 4 (by omega)
      have m5 := mem 5 (by omega)
      have m6 := mem 6 (by omega)
      have m7 := mem 7 (by omega)
      exact R.sub_mem (R.sub_mem (R.sub_mem
        (R.mul_mem (R.mul_mem (R.mul_mem m0 m5) m6) m7)
        (R.add_mem (R.add_mem (R.mul_mem m2 m3) (R.mul_mem m3 m5)) (R.mul_mem m5 m6)))
        (R.mul_mem m4 (R.add_mem (R.add_mem (R.mul_mem (R.mul_mem m2 m3) (R.mul_mem m3 m5))
          (R.mul_mem (R.mul_mem m2 m3) (R.mul_mem m5 m6)))
          (R.mul_mem (R.mul_mem m3 m5) (R.mul_mem m5 m6)))))
        (R.mul_mem (R.pow_mem m4 2)
          (R.mul_mem (R.mul_mem (R.mul_mem m2 m3) (R.mul_mem m3 m5)) (R.mul_mem m5 m6)))

def dyadics : Subring ℚ :=
  Subring.closure {(1 / 2 : ℚ)}

theorem every_term_dyadic (n : ℕ) : a n ∈ dyadics := by
  have half : (1 / 2 : ℚ) ∈ dyadics := Subring.subset_closure (Set.mem_singleton _)
  have h : ∀ i < 8, b i ∈ dyadics := by
    intro i hi
    interval_cases i <;> norm_num [b, a] <;> exact half
  have hb := ring_of_eight dyadics h n
  have hn : a n = 4 * b n := by unfold b; ring
  rw [hn]
  exact dyadics.mul_mem (show (4 : ℚ) ∈ dyadics by norm_num) hb

theorem dyadic_rep {x : ℚ} (hx : x ∈ dyadics) :
    ∃ (k : ℕ) (z : ℤ), x * 2^k = z := by
  induction hx using Subring.closure_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨1, 1, by norm_num⟩
  | zero => exact ⟨0, 0, by norm_num⟩
  | one => exact ⟨0, 1, by norm_num⟩
  | neg x _ ih =>
    obtain ⟨k,z,h⟩ := ih
    exact ⟨k,-z,by push_cast; linear_combination -h⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨k,z,h⟩ := ihx
    obtain ⟨l,w,g⟩ := ihy
    refine ⟨k+l,z*2^l+w*2^k,?_⟩
    push_cast
    rw [pow_add, ← h, ← g]
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨k,z,h⟩ := ihx
    obtain ⟨l,w,g⟩ := ihy
    refine ⟨k+l,z*w,?_⟩
    push_cast
    rw [pow_add, ← h, ← g]
    ring

lemma dyadic_conclusion {x : ℚ} (hx : x ∈ dyadics) (hn : x ≠ 0)
    (h0 : 0 ≤ padicValRat 2 x) (h6 : padicValRat 2 x < 6) :
    ∃ z : ℤ, x = z ∧ ¬ (64 : ℤ) ∣ z := by
  obtain ⟨k,z,h⟩ := dyadic_rep hx
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.mul hn (by positivity), padicValRat.pow, padicValRat.of_int] at hv
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  rw [h2, mul_one] at hv
  obtain ⟨w,hw⟩ := (padicValInt_dvd_iff (p := 2) k z).mpr (Or.inr (by omega))
  have hw' : x = (w:ℚ) := by
    rw [hw] at h
    push_cast at h
    apply mul_right_cancel₀ (pow_ne_zero k (by norm_num : (2:ℚ) ≠ 0))
    simpa [mul_comm] using h
  refine ⟨w,hw',?_⟩
  intro hd
  obtain H | H := (padicValInt_dvd_iff (p := 2) 6 w).mp (by norm_num at *; exact hd)
  · exact hn (by simp [hw', H])
  · rw [hw', padicValRat.of_int] at h6
    omega

def y (n : ℕ) := b n * b (n+1) * b (n+2)

lemma y_step (n : ℕ) : y (n+4) * y n =
    (y (n+1)+1) * (y (n+2)+1) * (y (n+3)+1) := by
  change _ = (b (n+1)*b (n+2)*b (n+3)+1) * (b (n+2)*b (n+3)*b (n+4)+1) *
    (b (n+3)*b (n+4)*b (n+5)+1)
  rw [← exchange n, ← exchange (n+1), ← exchange (n+2)]
  unfold y
  ring

def companionVal (i : ℕ) : ℤ :=
  ([0,0,0,0,3,2,1,0,2,3,4,0,0,0,0,3,2,1,0,2,3,4,
    0,0,0,0,4,3,2,0,1,2,3,0,0,0,0,4,3,2,0,1,2,3] : List ℤ).getD (i%44) 0

def normalizedVal (i : ℕ) : ℤ :=
  ([-1,2,-1,-1,2,-1,2,1,-2,1,3,-1,2,-1,-1,2,-1,2,1,-2,1,3,
    -1,2,-1,-1,2,-1,3,1,-2,1,2,-1,2,-1,-1,2,-1,3,1,-2,1,2] : List ℤ).getD (i%44) 0

lemma word_balance (n : ℕ) : companionVal n =
    normalizedVal n + normalizedVal (n+1) + normalizedVal (n+2) := by
  have b : ∀ i : Fin 44, companionVal i = normalizedVal i +
      normalizedVal (i.val+1) + normalizedVal (i.val+2) := by decide +kernel
  have h := b ⟨n%44, Nat.mod_lt _ (by decide)⟩
  simpa only [companionVal, normalizedVal, Nat.mod_mod,
    Nat.mod_add_mod] using h

lemma normval_b (H : ∀ n, padicValRat 2 (y n) = companionVal n) :
    ∀ n, padicValRat 2 (b n) = normalizedVal n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | n+2 =>
      have nonz (i : ℕ) : b i ≠ 0 := (div_pos (apos i) (by norm_num : (0:ℚ)<4)).ne'
      have h := H n
      rw [y, padicValRat.mul (mul_ne_zero (nonz _) (nonz _)) (nonz _),
        padicValRat.mul (nonz _) (nonz _), word_balance,
        ih n (by omega), ih (n+1) (by omega)] at h
      omega

theorem result_from_companion (H : ∀ n, padicValRat 2 (y n) = companionVal n) :
    type_of% @OMA.S_oeis_a362884.main := by
  intro n
  have h := normval_b H n
  have bounds : ∀ i : Fin 44, -2 ≤ normalizedVal i ∧ normalizedVal i ≤ 3 := by decide +kernel
  have hi := bounds ⟨n%44, Nat.mod_lt _ (by decide)⟩
  simp only [normalizedVal, Nat.mod_mod] at hi
  change -2 ≤ normalizedVal n ∧ normalizedVal n ≤ 3 at hi
  have hz : a n = 4 * b n := by unfold b; ring
  have hv : padicValRat 2 (a n) = 2 + normalizedVal n := by
    have hb : b n ≠ 0 := (div_pos (apos n) (by norm_num : (0:ℚ)<4)).ne'
    rw [hz, padicValRat.mul (by norm_num : (4:ℚ) ≠ 0) hb, h]
    have : padicValRat 2 (4 : ℚ) = 2 := by decide +kernel
    rw [this]
  exact dyadic_conclusion (every_term_dyadic n) (apos n).ne' (by omega) (by omega)

end DyadicRecurrence

namespace AffineCertificate

/-- The rational number is divisible by 2^m in the localization at 2. -/
def Good (m : ℕ) (x : ℚ) : Prop := x = 0 ∨ (m : ℤ) ≤ padicValRat 2 x

private theorem down {i j : ℕ} {x : ℚ} (h : Good j x) (hij : i ≤ j) : Good i x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

private theorem gadd {m : ℕ} {x y : ℚ} (hx : Good m x) (hy : Good m y) :
    Good m (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]; exact Or.inr hx
  by_cases h : x+y=0
  · exact Or.inl h
  · exact Or.inr (le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add h))

private theorem gneg {m : ℕ} {x : ℚ} (h : Good m x) : Good m (-x) := by
  simpa [Good] using h

private theorem gmul {m n : ℕ} {x y : ℚ} (hx : Good m x) (hy : Good n y) :
    Good (m+n) (x*y) := by
  by_cases h : x*y=0
  · exact Or.inl h
  obtain ⟨hn,hm⟩ := mul_ne_zero_iff.mp h
  rw [Good,padicValRat.mul hn hm]
  exact Or.inr (by have := hx.resolve_left hn; have := hy.resolve_left hm; omega)

private theorem val_equal {x : ℚ} {c : ℤ} {w : ℕ} (hn : x ≠ 0)
    (hc : c ≠ 0) (hval : padicValInt 2 c = w)
    (h : Good (w+1) (x-c)) : padicValRat 2 x = w := by
  have hcq : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hvc : padicValRat 2 (c:ℚ) = w := by simp [hval]
  rcases h with h | h
  · simpa [sub_eq_zero.mp h] using hvc
  by_cases he : x-c=0
  · simpa [sub_eq_zero.mp he] using hvc
  have hs : (c:ℚ)+(x-c) ≠ 0 := by simpa only [add_sub_cancel] using hn
  have hh := padicValRat.add_eq_of_lt hs hcq he (show padicValRat 2 (c:ℚ)<padicValRat 2 (x-c) by omega)
  simpa [hvc] using hh

private theorem of_int_dvd {m : ℕ} {a : ℤ} (h : (2:ℤ)^m ∣ a) : Good m (a:ℚ) := by
  rcases (padicValInt_dvd_iff (p:=2) m a).mp h with he | hv
  · exact Or.inl (by simp [he])
  · exact Or.inr (by simpa using hv)

def orderCap : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k+1, a => if a%2=0 then orderCap k (a/2)+1 else 0

private theorem cap_dvd (k : ℕ) (a : ℤ) : 2^(orderCap k a) ∣ a := by
  induction k generalizing a with
  | zero => simp [orderCap]
  | succ k ih =>
    simp only [orderCap]
    split_ifs with h
    · obtain ⟨t,ht⟩ := ih (a/2)
      refine ⟨t,?_⟩
      rw [pow_succ]
      have ha : a = 2*(a/2) := by omega
      calc a = 2 * (a/2) := ha
           _ = 2 * (2 ^ orderCap k (a/2) * t) := congrArg (2 * ·) ht
           _ = _ := by ring
    · simp

structure Jet where
  center : ℤ
  slope : Fin 4 → ℤ
  prec : ℕ

def Jet.linear (j : Jet) (u : Fin 4 → ℚ) := ∑ i, (j.slope i : ℚ) * u i
def Jet.eval (j : Jet) (u : Fin 4 → ℚ) := (j.center : ℚ) + j.linear u
def Jet.linOrd (j : Jet) : ℕ :=
  min (min (orderCap 35 (j.slope 0)) (orderCap 35 (j.slope 1)))
    (min (orderCap 35 (j.slope 2)) (orderCap 35 (j.slope 3)))
def Jet.lo (j : Jet) := min j.prec (min (orderCap 35 j.center) j.linOrd)
def Valid (u : Fin 4 → ℚ) (j : Jet) (x : ℚ) := Good j.prec (x-j.eval u)

private theorem lin_good {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) (j : Jet) :
    Good j.linOrd (j.linear u) := by
  have h (i : Fin 4) : Good j.linOrd ((j.slope i:ℚ)*u i) := by
    have hi : j.linOrd ≤ orderCap 35 (j.slope i) := by
      fin_cases i
      · change j.linOrd ≤ orderCap 35 (j.slope 0); unfold Jet.linOrd; omega
      · change j.linOrd ≤ orderCap 35 (j.slope 1); unfold Jet.linOrd; omega
      · change j.linOrd ≤ orderCap 35 (j.slope 2); unfold Jet.linOrd; omega
      · change j.linOrd ≤ orderCap 35 (j.slope 3); unfold Jet.linOrd; omega
    simpa only [Nat.add_zero] using gmul (down (of_int_dvd (cap_dvd 35 _)) hi) (hu i)
  simpa only [Jet.linear,Fin.sum_univ_four] using gadd (gadd (gadd (h 0) (h 1)) (h 2)) (h 3)

private theorem eval_good {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) (j : Jet) :
    Good j.lo (j.eval u) := by
  apply gadd
  · exact down (of_int_dvd (cap_dvd 35 j.center)) (by simp only [Jet.lo]; omega)
  · exact down (lin_good hu j) (by simp only [Jet.lo]; omega)

private theorem low {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) {j : Jet} {x : ℚ}
    (h : Valid u j x) : Good j.lo x := by
  have := gadd (down h (show j.lo ≤ j.prec from min_le_left _ _)) (eval_good hu j)
  simpa using this

def addOne (j : Jet) : Jet := {j with center := j.center+1}

private theorem addOne_valid {u : Fin 4 → ℚ} {j : Jet} {x : ℚ} (h : Valid u j x) :
    Valid u (addOne j) (x+1) := by
  change Good j.prec ((x+1)-((j.center+1 : ℤ) + j.linear u))
  change Good j.prec (x-((j.center:ℚ)+j.linear u)) at h
  push_cast
  convert h using 1 <;> ring

def mulJet (a b : Jet) : Jet where
  center := a.center*b.center
  slope i := a.center*b.slope i + b.center*a.slope i
  prec := min (a.prec+b.lo) (min (a.lo+b.prec) (a.linOrd+b.linOrd))

private theorem mul_valid {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) {a b : Jet} {x y : ℚ}
    (hx : Valid u a x) (hy : Valid u b y) : Valid u (mulJet a b) (x*y) := by
  let m := (mulJet a b).prec
  have h1 : Good m ((x-a.eval u)*y) := down (gmul hx (low hu hy)) (by simp only [m,mulJet]; omega)
  have h2 : Good m (a.eval u*(y-b.eval u)) := down (gmul (eval_good hu a) hy) (by simp only [m,mulJet]; omega)
  have h3 : Good m (a.linear u*b.linear u) := down (gmul (lin_good hu a) (lin_good hu b))
    (by simp only [m,mulJet]; omega)
  have hh := gadd (gadd h1 h2) h3
  change Good m _
  convert hh using 1 <;> simp [Jet.eval, Jet.linear, mulJet, Fin.sum_univ_four] <;> ring


abbrev CoeffClose (m : ℕ) (a b : Jet) : Prop :=
  (2:ℤ)^m ∣ a.center-b.center ∧ ∀ i, (2:ℤ)^m ∣ a.slope i-b.slope i

private theorem coeff_close {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) {a b : Jet} {m : ℕ}
    (h : CoeffClose m a b) : Good m (a.eval u-b.eval u) := by
  have h0 := of_int_dvd h.1
  have hh (i : Fin 4) : Good m (((a.slope i-b.slope i : ℤ):ℚ) * u i) := by
    simpa only [Nat.add_zero] using gmul (of_int_dvd (h.2 i)) (hu i)
  have H := gadd h0 (gadd (gadd (gadd (hh 0) (hh 1)) (hh 2)) (hh 3))
  convert H using 1 <;> simp [Jet.eval,Jet.linear,Fin.sum_univ_four] <;> ring

abbrev ValOK (j : Jet) (w : ℕ) : Prop :=
  (2:ℤ)^w ∣ j.center ∧ ¬ (2:ℤ)^(w+1) ∣ j.center ∧ w+1 ≤ j.prec ∧ w+1 ≤ j.linOrd

private theorem jet_val {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i)) {j : Jet} {x : ℚ}
    {w : ℕ} (ok : ValOK j w) (h : Valid u j x) (hn : x ≠ 0) : padicValRat 2 x = w := by
  obtain ⟨h1,h2,hp,hl⟩ := ok
  have hc : j.center ≠ 0 := fun e => h2 (by rw [e]; exact dvd_zero _)
  have ha := ((padicValInt_dvd_iff (p:=2) w _).mp h1).resolve_left hc
  have hb : ¬ w+1 ≤ padicValInt 2 j.center := by
    intro hh
    exact h2 ((padicValInt_dvd_iff (p:=2) (w+1) _).mpr (Or.inr hh))
  apply val_equal hn hc (by omega)
  have H := gadd (down h hp) (down (lin_good hu j) hl)
  convert H using 1 <;> simp only [Jet.eval] <;> ring

def exactJet (j : Jet) : Jet := {j with prec := 35}
def leftJet (a z : Jet) := mulJet a (exactJet z)
def rightJet (b c d : Jet) := mulJet (mulJet (addOne b) (addOne c)) (addOne d)

abbrev StepOK (a b c d z : Jet) (w : ℕ) : Prop :=
  z.prec+w ≤ (leftJet a z).prec ∧ z.prec+w ≤ (rightJet b c d).prec ∧
    CoeffClose (z.prec+w) (rightJet b c d) (leftJet a z)

private theorem advance {u : Fin 4 → ℚ} (hu : ∀ i, Good 0 (u i))
    {a b c d z : Jet} {A B C D Z : ℚ} {w : ℕ}
    (ok : StepOK a b c d z w) (hv : ValOK a w)
    (ha : Valid u a A) (hb : Valid u b B) (hc : Valid u c C) (hd : Valid u d D)
    (hn : A ≠ 0) (hr : Z*A = (B+1)*(C+1)*(D+1)) : Valid u z Z := by
  have HL : Valid u (leftJet a z) (A*z.eval u) := by
    apply mul_valid hu ha
    exact Or.inl (sub_self _)
  have HR : Valid u (rightJet b c d) ((B+1)*(C+1)*(D+1)) :=
    mul_valid hu (mul_valid hu (addOne_valid hb) (addOne_valid hc)) (addOne_valid hd)
  have H := gadd (gadd (down HR ok.2.1) (coeff_close hu ok.2.2)) (gneg (down HL ok.1))
  have H' : Good (z.prec+w) (A*(Z-z.eval u)) := by
    rw [← hr] at H
    convert H using 1 <;> ring
  by_cases hz : Z-z.eval u = 0
  · exact Or.inl hz
  have hl := H'.resolve_left (mul_ne_zero hn hz)
  rw [padicValRat.mul hn hz, jet_val hu hv ha hn] at hl
  exact Or.inr (by omega)

def table : List (List (List ℕ)) := [
  [
    [1,64,0,0,0],
    [1,0,128,0,0],
    [1,0,0,128,0],
    [1,0,0,0,64],
    [8,134217216,512,512,256],
    [36,134215680,134215168,4352,2176],
    [666,134142976,134209536,30976,79424],
    [222111,84395520,128757760,49075712,31613440],
    [14099116,120803392,116905728,105330752,49405760],
    [10322520,30513280,4044800,93824640,27218048],
    [114849616,15841024,99289088,106936064,61940480],
    [43529515,39142976,91209984,121354304,50642752],
    [24786441,65606144,115327872,38933376,88545664],
    [85697173,67751296,34497664,105080704,130857472],
    [112552137,120036928,5656000,79414912,63651008]
  ],
  [
    [43,64,0,0,0],
    [9,0,128,0,0],
    [21,0,0,128,0],
    [9,0,0,0,64],
    [90518984,46311936,31214080,87397888,15607040],
    [65202652,13588480,133945856,82210048,77009280],
    [18942186,35091456,36739072,51275008,64960832],
    [91923999,132829696,31136768,42801664,74577408],
    [7135900,62034112,59977088,70018496,74338496],
    [118041160,32775808,29892352,82668160,6054016],
    [2069520,134020352,86627840,58083584,126356736],
    [96180811,81780160,46985600,130216128,80904128],
    [80964333,624640,25130880,60645760,81652096],
    [44290685,46260864,18312064,13122176,88794368],
    [91158315,24855872,40661440,19402112,39170752]
  ],
  [
    [11,64,0,0,0],
    [109,0,128,0,0],
    [125,0,0,128,0],
    [43,0,0,0,64],
    [55440,133895168,64512,56320,80640],
    [90246088,77176832,61074432,116551168,14359936],
    [100407356,29044736,23781376,119874048,63394112],
    [3764127,117382144,14342144,84253696,120846848],
    [34997778,104024128,65499136,9160512,18459968],
    [120717836,50355584,111506176,27419776,33890944],
    [74055080,125110528,91381248,47471872,23363840],
    [50939793,14672704,8987904,77995840,58644800],
    [3061077,14497280,114645376,34657664,94894464],
    [32815081,41194880,15237760,117541760,61625344],
    [27826947,44389952,125291712,41748864,122111168]
  ],
  [
    [17,64,0,0,0],
    [85,0,128,0,0],
    [105,0,0,128,0],
    [3,0,0,0,64],
    [118429552,75228160,126325760,31583232,15824640],
    [118623880,59449344,64646144,60865024,34709632],
    [4667972,73535488,10715136,9307648,4657728],
    [25327583,27290624,102473728,65739776,68614656],
    [105303818,81275072,115396224,15449792,55794368],
    [80903140,91090816,36635648,104166528,55432832],
    [69485256,104327936,55079936,121383680,125465344],
    [42695185,81221312,7330688,16325056,77696448],
    [29002993,97588224,51368320,52831104,80574848],
    [124598673,70511232,26825088,72202880,51952384],
    [86738225,90590528,109904576,59774080,30497472]
  ],
  [
    [17,64,0,0,0],
    [113,0,128,0,0],
    [17,0,0,128,0],
    [49,0,0,0,64],
    [78957640,34344448,126329344,39518720,47378688],
    [23104740,51427328,59471360,52246784,4035712],
    [121530986,131849216,124395520,126017792,63148608],
    [109839199,93664768,36229120,42477056,65587712],
    [95663764,80842304,18477312,56184384,54196544],
    [104710952,79164544,107403264,27424384,25342080],
    [30814000,108701440,117217280,8791808,65270528],
    [23285459,2184256,119887616,52075072,105297216],
    [115634729,9875968,65297280,91835264,86004096],
    [123567445,81234304,115292288,57666432,123201024],
    [42307073,116221504,549312,48486016,97044672]
  ],
  [
    [19,64,0,0,0],
    [41,0,128,0,0],
    [85,0,0,128,0],
    [1,0,0,0,64],
    [28256744,123806208,98898432,120090112,98909440],
    [85804460,120002560,133919232,9136384,129323392],
    [2393410,95622144,132151296,37320960,76169536],
    [50594975,113449472,50437120,49005056,94322176],
    [110111228,46064320,68724608,101523392,94441152],
    [79002824,25378432,86516480,94804608,12408960],
    [123933584,68732160,74550784,72798464,23143680],
    [7503723,50117568,105077632,27899584,87525824],
    [46532573,9652224,93820800,89385344,69706112],
    [51980429,102696576,55584640,11177600,132835584],
    [78582027,119997760,10069440,6448512,40291008]
  ],
  [
    [43,64,0,0,0],
    [93,0,128,0,0],
    [13,0,0,128,0],
    [11,0,0,0,64],
    [65548560,21050368,109247488,62430208,81156864],
    [127069512,64004096,104721408,78347776,23333248],
    [103207900,116862976,66052096,14742016,102174016],
    [64607519,13761536,26073088,1670144,122860032],
    [42691322,108564032,115214848,111062336,24143680],
    [93817532,95238528,78527232,90846336,2478720],
    [91069064,17402112,95964672,84552960,55050496],
    [31368921,45238592,55497472,48189760,124604224],
    [129192597,76379648,37638528,45563264,90042752],
    [6816073,42099072,114255488,5611392,24236032],
    [57069979,93863488,18770112,104558976,78997696]
  ],
  [
    [25,64,0,0,0],
    [21,0,128,0,0],
    [73,0,0,128,0],
    [27,0,0,0,64],
    [118113424,30489600,16116736,48321536,59059968],
    [21654840,55517184,32928768,50730496,86210688],
    [86195228,28643328,58392576,121518592,15319616],
    [109812255,63280128,110477312,40018944,55579136],
    [63721658,7113408,19011712,31291584,111489216],
    [31903268,21981056,8079360,102397056,35262080],
    [76527240,77075200,24542208,41722624,68922112],
    [57867105,30842048,129668480,130387904,4210624],
    [31771873,9769984,21758336,116755328,41677184],
    [20286497,57175680,25058688,130297472,601856],
    [19780705,100490560,13706944,86002816,98011840]
  ],
  [
    [33,64,0,0,0],
    [97,0,128,0,0],
    [33,0,0,128,0],
    [33,0,0,0,64],
    [32541064,128048640,130155008,4080128,69148928],
    [133210404,39942144,120337920,131842304,133030016],
    [118853114,41344000,84959232,77588736,111062592],
    [18178335,79422976,100069376,35239424,110899712],
    [82378428,133168192,2775808,94647360,126608192],
    [31415416,115273856,32372736,132925056,217216],
    [120610832,115873536,33662976,21567232,9782016],
    [52931003,117346880,53107968,90926144,92838720],
    [24379209,119771648,101561216,67650432,3869056],
    [77830037,4826496,129035392,102141824,31945216],
    [29171513,131862080,109106624,54412928,79901888]
  ],
  [
    [59,64,0,0,0],
    [73,0,128,0,0],
    [21,0,0,128,0],
    [57,0,0,0,64],
    [84172040,54286848,11377152,111478272,116020480],
    [127265276,33282048,120965632,25068800,115831168],
    [92012250,16856064,3430400,88091904,67905856],
    [13652255,72950272,100965376,114534912,125830656],
    [46760988,92648640,91570560,72690112,84131008],
    [88276424,75406976,22333184,59394688,121360512],
    [45920272,133696768,77235712,81041664,124124416],
    [124073035,125327808,35833216,50064576,51684288],
    [114602445,50481152,127694720,32567680,6396288],
    [105030301,33385088,71164800,85525120,47435008],
    [53154667,13649216,82172352,76610944,47112896]
  ],
  [
    [11,64,0,0,0],
    [77,0,128,0,0],
    [29,0,0,128,0],
    [43,0,0,0,64],
    [9360,60953600,15360,39936,85424896],
    [96030280,86220800,117779456,78065152,26613120],
    [121812668,76099584,118284288,39756288,38693184],
    [21533855,91495424,131356672,36150272,131885568],
    [121458594,52868160,31818752,68117312,73347392],
    [95803372,69981568,36463360,82527360,1049216],
    [841832,34965760,27655680,6110464,25149696],
    [40266721,121376576,100253952,66810688,15234368],
    [34534101,44332544,26315136,70444416,98249088],
    [27161257,34188672,102107776,84464512,52440064],
    [109848499,53978688,119227584,95353216,51383488]
  ],
  [
    [33,64,0,0,0],
    [85,0,128,0,0],
    [41,0,0,128,0],
    [51,0,0,0,64],
    [122021808,68391936,109822976,65092608,36611840],
    [116133352,118235136,24148992,21131776,790656],
    [113439476,12619776,102662144,94481920,38826560],
    [51198047,35142656,74932224,59223040,3713536],
    [86847466,100412608,48882304,71975616,99907264],
    [104538724,121700224,56019968,25523328,90441344],
    [67677768,112687872,61965312,109517568,99312384],
    [57184049,132825792,63508352,60683712,12992960],
    [114499921,1201152,59879808,131658624,106473856],
    [53822769,108147328,4024704,79954560,59704064],
    [113271377,65506624,104311488,2565248,65239744]
  ],
  [
    [49,64,0,0,0],
    [81,0,128,0,0],
    [49,0,0,128,0],
    [17,0,0,0,64],
    [79436488,5811712,35611136,101351936,43831552],
    [17668964,34748416,107607552,89868544,87534720],
    [129246090,18471936,2793472,72216832,4934208],
    [80064223,2725376,66654208,130106880,100276736],
    [56163684,106515008,5129472,111639104,133754176],
    [116534984,3976320,118183936,114202240,127365248],
    [75085040,28870400,123090944,131041024,41980672],
    [14664227,130625600,129524480,44998208,123085120],
    [10713705,7369216,82676608,16890752,69091712],
    [65083349,36929920,14573696,82686848,79429120],
    [56362737,17012288,117434816,27825792,19062976]
  ],
  [
    [35,64,0,0,0],
    [105,0,128,0,0],
    [85,0,0,128,0],
    [49,0,0,0,64],
    [19186984,10932736,38363648,19193344,46034176],
    [63533516,19503104,114385408,38109440,59617664],
    [111163698,117560320,13514752,112836864,43200832],
    [72873887,32532992,71048192,47403520,4869632],
    [34243452,13813440,86424448,75408320,47217344],
    [23675976,4013696,71650048,117963392,114673792],
    [126218128,26334464,9190912,87892224,113513728],
    [70215019,131332032,3125120,16806592,98610624],
    [128702653,127993856,83859328,114620800,67391872],
    [41267885,118886016,90742656,61888128,83808512],
    [57690443,35685696,52219328,97883520,91880128]
  ],
  [
    [43,64,0,0,0],
    [61,0,128,0,0],
    [45,0,0,128,0],
    [11,0,0,0,64],
    [24971536,43987968,90520576,81157120,43703040],
    [93954504,63610880,67513344,95829504,49455488],
    [116475996,66138112,32104448,95711744,100468032],
    [18763295,30669824,24467456,127761408,77816320],
    [52601546,70658624,11824640,13748544,50105152],
    [95680284,18575744,119008000,118084736,91091584],
    [59976264,64145664,127823360,96537856,61260032],
    [102029161,121144640,35217152,72525120,112823104],
    [8671637,108590592,109265280,129650048,36970880],
    [36432777,12687744,78352000,56698752,96872448],
    [110553803,98307648,91734208,96141696,60805312]
  ],
  [
    [41,64,0,0,0],
    [21,0,128,0,0],
    [9,0,0,128,0],
    [11,0,0,0,64],
    [16368080,72657920,9821184,75293696,42557184],
    [36010008,108404736,124240896,55193088,90105984],
    [54779020,122064896,5373952,70484480,6120000],
    [15118495,114336768,66355200,133985280,91177472],
    [60954842,5603008,71335040,37625024,100969664],
    [125308452,55031680,44126208,105231488,107298432],
    [86449928,1925888,7113728,81892096,66525952],
    [110809281,98474176,1030528,3378112,18568128],
    [42608065,95507456,6758784,94428032,62120320],
    [103861953,113792640,86250880,75789952,65713920],
    [110748353,19561792,15666880,119676032,93194944]
  ],
  [
    [1,64,0,0,0],
    [65,0,128,0,0],
    [65,0,0,128,0],
    [1,0,0,0,64],
    [8712,133660160,16896,16896,278784],
    [99132324,64944128,52606464,72339712,52754560],
    [32476954,38984704,11657216,112982272,28206656],
    [124815007,74008064,83210240,117790208,34488832],
    [72107596,67008576,20344576,7344192,42706752],
    [84355480,38545536,82614272,132556416,16339072],
    [133134032,68351744,71469056,22460160,127607552],
    [105440715,67300928,100813056,30539840,9516864],
    [18952585,21549568,130163584,63435648,29555072],
    [88148117,122117504,122606720,38467456,17361408],
    [10913513,117022272,91512256,83756672,121179328]
  ],
  [
    [11,64,0,0,0],
    [9,0,128,0,0],
    [21,0,0,128,0],
    [41,0,0,0,64],
    [840,24398336,10752,109819392,1280],
    [89564828,133715968,54557184,45743360,15176064],
    [55751562,105706496,72161280,28742912,132634944],
    [95270943,4600320,114367488,82541056,80958976],
    [34894492,54413504,25470336,90729920,3655872],
    [21744456,81034880,15978240,12380800,28360832],
    [99818512,52862208,14841344,55650560,64859392],
    [92977995,89376192,88189312,106703040,42944],
    [130925485,346112,9172864,91324800,89278848],
    [21027773,34771584,2800512,49334912,40875264],
    [34491883,120923456,8823232,65187200,73798336]
  ],
  [
    [11,64,0,0,0],
    [45,0,128,0,0],
    [61,0,0,128,0],
    [43,0,0,0,64],
    [11408,73143296,31744,23552,48823040],
    [18587336,1941504,29584384,98299392,130264448],
    [36624188,24326144,126279680,62792192,7037248],
    [49968543,32119808,55040000,43228160,48503296],
    [11480690,46010432,68413440,111492928,51811648],
    [48377420,51416448,23565056,79029376,87106176],
    [60669992,77383936,64298496,44899584,9076992],
    [111034737,116919104,70798592,3508032,126939456],
    [124620245,95548928,94206336,110687616,107370880],
    [108622057,61891968,118469248,43080576,127304704],
    [47684579,35731008,110222528,129583488,36304064]
  ],
  [
    [49,64,0,0,0],
    [85,0,128,0,0],
    [105,0,0,128,0],
    [35,0,0,0,64],
    [13702384,47842304,32879616,84921344,128751360],
    [7229128,129835008,45665280,129272320,52371584],
    [130941796,122359808,26836992,98399744,20640320],
    [51432159,95505408,25894912,29129728,68196864],
    [117061834,120099008,108312192,35186368,91656896],
    [15396580,69111680,7607296,73692288,90797696],
    [41480648,69634816,37852160,12389120,11391744],
    [118166609,133140160,12059520,111047104,89322944],
    [104385457,112841728,3346816,98485120,74488192],
    [66507857,34945664,125993344,99879552,121801472],
    [11237681,74329408,50778816,39261312,27785920]
  ],
  [
    [17,64,0,0,0],
    [49,0,128,0,0],
    [81,0,0,128,0],
    [49,0,0,0,64],
    [86858824,36179456,23716352,7913984,78967040],
    [22761060,82688000,133576192,102725888,121816192],
    [57617130,113302528,39854080,12214528,131383872],
    [100208223,116471296,108777472,24159744,39234048],
    [87550260,102725184,82692352,97007168,33214784],
    [86846056,37954688,10041344,108607104,34992256],
    [10720944,99100416,128653312,108472064,90370816],
    [67558515,59300928,42802944,71504448,63888704],
    [65280553,41202176,41794432,106916736,13988224],
    [83519189,85219712,55519360,103553920,6338048],
    [102575201,73508416,79770048,63846016,34543808]
  ],
  [
    [51,64,0,0,0],
    [41,0,128,0,0],
    [85,0,0,128,0],
    [33,0,0,0,64],
    [2408,97370624,89485824,3584,55270656],
    [85285484,85989376,124916224,56162560,3920256],
    [39843810,52466688,39450624,895232,70508864],
    [33722527,36403712,94772224,59744768,33316352],
    [101280444,70228672,13451136,48265152,120485568],
    [19195976,109944448,117945088,87186048,75856000],
    [85174416,73622784,26701312,104034560,32048384],
    [727595,78144448,77190016,90037952,45793728],
    [55944349,41125888,33642368,34785664,69206400],
    [92125261,121632384,71038848,5406336,24533248],
    [26470667,57230656,5338560,20252032,66996928]
  ],
  [
    [43,64,0,0,0],
    [29,0,128,0,0],
    [77,0,0,128,0],
    [11,0,0,0,64],
    [127975696,81081344,71793664,99884032,56187648],
    [90109512,117743616,21916672,28376576,58669440],
    [4201692,17510400,6545408,91746816,103611712],
    [70641439,111016960,60610560,12680192,101847552],
    [90716314,68830784,82563584,1008960,116666176],
    [51232636,20097408,67672832,118453376,127406720],
    [128117256,29362432,51023360,95284480,36012288],
    [58419705,121323840,49212160,47348032,71911232],
    [30595221,14710272,94777728,30104960,74469760],
    [119606729,88985984,132167296,103853952,11829248],
    [31994363,25124416,68655296,83759488,123287744]
  ],
  [
    [57,64,0,0,0],
    [21,0,128,0,0],
    [73,0,0,128,0],
    [59,0,0,0,64],
    [91834896,73489408,70650880,28259328,124800768],
    [89168248,26025984,58381312,23455232,18937984],
    [114548028,105123840,80281600,67676672,11772480],
    [110300447,69891072,83968000,38274048,127775232],
    [124122746,118780608,17301632,24518848,11364544],
    [16406820,21170048,59987968,56259712,37990016],
    [106403208,48018176,118725632,14648064,100862720],
    [28815777,71455936,94485888,45115328,33990592],
    [116246433,92787712,111493504,52374400,22745472],
    [91808481,122076800,12684672,128482944,57868032],
    [33777761,4570432,72152768,61492352,19507904]
  ],
  [
    [33,64,0,0,0],
    [33,0,128,0,0],
    [97,0,0,128,0],
    [33,0,0,0,64],
    [32541064,128048640,4080128,130155008,69148928],
    [68503204,117340160,93386240,29622528,70324352],
    [48411258,53730304,3039232,223488,104848960],
    [16327711,76277248,13496320,81409536,4461056],
    [35606364,97576000,29012736,61021248,93240128],
    [42982328,115155072,18044928,68486784,25202816],
    [100054928,7182080,124266496,81401600,115884800],
    [105217371,46144064,56993024,60351552,16565056],
    [111703881,128815616,102044544,27550592,46147968],
    [28850453,5010816,27974784,47300480,126829056],
    [108051353,27774528,27141568,7939712,95716544]
  ],
  [
    [27,64,0,0,0],
    [73,0,128,0,0],
    [21,0,0,128,0],
    [25,0,0,0,64],
    [94451080,114145792,94452224,24864256,129250560],
    [81863996,67033088,78064128,31126784,80277888],
    [6854714,119911424,21420032,128515328,75401536],
    [64298271,100188672,42212352,82823680,128640512],
    [60748636,17431744,90843520,38326720,96457920],
    [67413576,35864192,56506112,15305344,26325120],
    [45599504,78605568,117089792,43776256,55188736],
    [70454667,129937856,17681792,14271680,16903104],
    [33417485,91490304,96515968,17371520,127089024],
    [111927005,48265856,105714560,112464512,49765632],
    [21819243,3310912,119474624,38231424,50913984]
  ],
  [
    [11,64,0,0,0],
    [13,0,128,0,0],
    [93,0,0,128,0],
    [43,0,0,0,64],
    [5264,36574208,48128,7168,24410880],
    [1675080,72851456,50441216,25210368,118441344],
    [7493564,108867584,75554816,109945344,66214208],
    [49706655,132652032,33249280,111123456,118082048],
    [16259906,116386880,115821568,3775296,22378816],
    [109723820,59131264,33145600,100041856,88359552],
    [50124776,23595264,45760000,65207552,58016000],
    [68757761,75794240,45996288,103291712,8449344],
    [97562837,100365824,70740352,45942144,75991424],
    [12420905,129768832,89807488,131457920,57596928],
    [6266387,70403648,19330240,81729920,68869312]
  ],
  [
    [1,64,0,0,0],
    [85,0,128,0,0],
    [41,0,0,128,0],
    [19,0,0,0,64],
    [72240,129594368,107520,220160,231168],
    [16504232,9576448,129375232,75407872,18780288],
    [45525460,53710848,6848512,130039296,92312128],
    [107963743,122641408,41410560,70667264,85395968],
    [129746474,123258048,111278720,35789504,26820288],
    [118992740,79585152,60800000,117470336,51144320],
    [40091464,48552704,37774336,77216512,130024192],
    [97023217,111905472,47638400,25009600,54581696],
    [100899473,59610112,41578880,35279744,85297536],
    [106459761,128901760,75512192,87929472,78592],
    [55574097,117484864,116120256,126624896,12835520]
  ],
  [
    [49,64,0,0,0],
    [17,0,128,0,0],
    [113,0,0,128,0],
    [17,0,0,0,64],
    [46566088,117222912,32875008,104088064,16437504],
    [109978852,40843264,21542400,53053696,123264128],
    [128723978,128900096,24158208,131952896,94140992],
    [9513439,95262208,1314816,119129600,89913856],
    [44030980,46740032,56040704,86139456,20104512],
    [74769928,99998848,64206848,54089344,76460160],
    [124976240,66455296,86292480,112232192,82285312],
    [46697411,61913152,122366720,64296512,10635584],
    [88523369,109474304,124971904,98818944,105079168],
    [72864085,12865920,107630720,61858688,49991168],
    [87572817,132044352,66697664,97252992,88551616]
  ],
  [
    [3,64,0,0,0],
    [105,0,128,0,0],
    [85,0,0,128,0],
    [17,0,0,0,64],
    [54696,133050880,66048,81408,89672960],
    [100510988,5806080,19055104,86765824,58143104],
    [54099602,83907584,25999360,56856832,103387456],
    [95157151,115870208,37198848,106394112,102575616],
    [61532860,99225280,52896640,4148160,11145920],
    [64774344,45932160,118209280,100547200,112830592],
    [236176,115553536,97148416,84443392,122959104],
    [62278315,62017472,77477760,87968448,1209792],
    [40588285,120375296,39442304,65018240,121631104],
    [118708973,123281024,98488192,85878400,118055168],
    [90634571,102843712,28638656,32961920,59472576]
  ],
  [
    [43,64,0,0,0],
    [125,0,128,0,0],
    [109,0,0,128,0],
    [11,0,0,0,64],
    [24974608,118895616,53066752,43703296,43719424],
    [38246088,4628480,100314112,18923008,64360832],
    [17117532,24719360,122544128,117666304,59438400],
    [53671967,80804864,124803072,9403392,28918272],
    [29172330,57696832,83949056,88330560,15278912],
    [43658972,77480320,109759232,30561408,914048],
    [6293448,37816576,118599168,127552768,65585408],
    [99030409,25582912,128005888,27049280,5436224],
    [83167509,113915392,63775104,68169088,32620928],
    [55920265,109955456,20405888,43997056,27260928],
    [47314923,65220160,5910720,50020736,69771456]
  ],
  [
    [9,64,0,0,0],
    [21,0,128,0,0],
    [9,0,0,128,0],
    [43,0,0,0,64],
    [74566480,81185792,104397824,14926848,59653888],
    [15645784,58466304,72360960,95026688,19949696],
    [59211180,70881280,93585408,49279488,83706432],
    [4767647,51872768,851968,59036672,116990464],
    [102092762,74868416,67454080,84808896,131667136],
    [55935396,102455168,10518528,29815936,119643776],
    [67296008,56951552,86404096,37401344,73284352],
    [71245377,64295104,81928576,85545920,87329728],
    [22144129,71603200,25010560,29768576,41484672],
    [93722369,76408448,30754176,105457280,22193920],
    [58784129,61390144,93961920,29924480,38505152]
  ]
]

def row (k i : ℕ) := (table.getD (k%32) []).getD i []
def prec (k i : ℕ) : ℕ := if i < 4 then 27 else (if (k%32)%4 < 2 then [14,13,13,13,10,11,12,10,8,7,6] else [14,13,13,13,9,10,11,9,8,7,6]).getD (i-4) 0
def val (k i : ℕ) : ℕ := if i < 4 then 0 else (if (k%32)%4 < 2 then [3,2,1,0,2,3,4,0,0,0,0] else [4,3,2,0,1,2,3,0,0,0,0]).getD (i-4) 0
def jet (k i : ℕ) : Jet :=
  let r := row k i
  ⟨(r.getD 0 0 : ℕ), fun j => (r.getD (j.val+1) 0 : ℕ), prec k i⟩
def width (i : Fin 4) : ℕ := if i = 0 ∨ i = 3 then 6 else 7

abbrev BallOK (k : ℕ) : Prop :=
  (∀ i j : Fin 4, (jet k i).slope j = if j=i then (2:ℤ)^(width i) else 0) ∧
  (∀ i : Fin 11, ValOK (jet k i) (val k i) ∧
    (val k i : ℤ) = DyadicRecurrence.companionVal (11*k+i) ∧
    StepOK (jet k i) (jet k (i+1)) (jet k (i+2)) (jet k (i+3)) (jet k (i+4)) (val k i)) ∧
  (∀ i : Fin 4, width i ≤ (jet k (11+i)).prec ∧ width i ≤ (jet k (11+i)).linOrd ∧
    (2:ℤ)^(width i) ∣ (jet k (11+i)).center-(jet (k+1) i).center)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem checked (k : Fin 32) : BallOK k := by
  fin_cases k <;> decide +kernel

private theorem period {k j : ℕ} (h : k%32=j%32) (n : ℕ) : jet k n = jet j n := by
  simp [jet,row,prec,h]

private theorem integral_difference {x : ℚ} {e : ℕ} (h : Good e x) :
    Good 0 (x/2^e) := by
  by_cases hz : x=0
  · exact Or.inl (by simp [hz])
  apply Or.inr
  have he := h.resolve_left hz
  have h2 : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide : 1<2)
  rw [padicValRat.div hz (by positivity),padicValRat.pow,h2,mul_one]
  omega

private theorem run_window (k : Fin 32) (f : ℕ → ℚ)
    (seed : ∀ i : Fin 4, Good (width i) (f i-(jet k i).center))
    (pos : ∀ i, f i ≠ 0)
    (hrec : ∀ i, f (i+4)*f i=(f (i+1)+1)*(f (i+2)+1)*(f (i+3)+1)) :
    (∀ i : Fin 11, padicValRat 2 (f i) = DyadicRecurrence.companionVal (11*k.val+i)) ∧
    ∀ i : Fin 4, Good (width i) (f (11+i)-(jet (k.val+1) i).center) := by
  let u (i : Fin 4) := (f i - (jet k i).center)/2^(width i)
  have hu (i) : Good 0 (u i) := integral_difference (seed i)
  obtain ⟨hinit,hstep,hend⟩ := checked k
  have initial (i : Fin 4) : Valid u (jet k i) (f i) := by
    apply Or.inl
    have he : (jet k i).linear u = ((2:ℤ)^(width i) : ℤ) * u i := by
      unfold Jet.linear
      rw [Finset.sum_eq_single i]
      · rw [hinit,if_pos rfl]
      · intro j _ hj; simp [hinit i j,hj]
      · simp
    simp only [Jet.eval,he,u,Int.cast_pow,Int.cast_ofNat]
    field_simp
    <;> ring
  have run (n : ℕ) (hn : n < 15) : Valid u (jet k n) (f n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hi : n < 4
      · exact initial ⟨n,hi⟩
      obtain ⟨j, rfl⟩ : ∃ j, n = j+4 := ⟨n-4,by omega⟩
      let t : Fin 11 := ⟨j,by omega⟩
      exact advance hu (hstep t).2.2 (hstep t).1
        (ih j (by omega) (by omega)) (ih (j+1) (by omega) (by omega))
        (ih (j+2) (by omega) (by omega)) (ih (j+3) (by omega) (by omega))
        (pos j) (hrec j)
  constructor
  · intro i
    exact (jet_val hu (hstep i).1 (run i (by omega)) (pos i)).trans (hstep i).2.1
  · intro i
    have a := down (run (11+i) (by omega)) (hend i).1
    have b := down (lin_good hu (jet k (11+i))) (hend i).2.1
    have c := of_int_dvd (hend i).2.2
    have h := gadd (gadd a b) c
    convert h using 1 <;> simp only [Jet.eval,Int.cast_sub] <;> ring

theorem whole_sequence : ∀ n, padicValRat 2 (DyadicRecurrence.y n) =
    DyadicRecurrence.companionVal n := by
  let f := DyadicRecurrence.y
  have hn (i) : f i ≠ 0 := by
    have bpos (j : ℕ) : 0 < DyadicRecurrence.b j :=
      div_pos (DyadicRecurrence.apos _) (by norm_num)
    exact (mul_pos (mul_pos (bpos _) (bpos _)) (bpos _)).ne'
  let phase (k : ℕ) : Fin 32 := ⟨k%32,Nat.mod_lt _ (by decide)⟩
  have recurs (k j : ℕ) : f (11*k+(j+4))*f (11*k+j) =
      (f (11*k+(j+1))+1)*(f (11*k+(j+2))+1)*(f (11*k+(j+3))+1) := by
    simpa only [Nat.add_assoc] using DyadicRecurrence.y_step (11*k+j)
  have start (k : ℕ) : ∀ i : Fin 4, Good (width i) (f (11*k+i)-(jet (phase k) i).center) := by
    induction k with
    | zero =>
      intro i
      apply Or.inl
      fin_cases i <;> decide +kernel
    | succ k ih =>
      intro i
      have h := (run_window (phase k) (fun j => f (11*k+j)) ih (fun j => hn _) (recurs k)).2 i
      have he : jet ((phase k).val+1) i = jet (phase (k+1)) i := period (by dsimp [phase]; omega) _
      simpa only [he,Nat.mul_succ,Nat.add_assoc] using h
  intro n
  let k := n/11
  let i : Fin 11 := ⟨n%11,Nat.mod_lt _ (by decide)⟩
  have h := (run_window (phase k) (fun j => f (11*k+j)) (start k) (fun j => hn _) (recurs k)).1 i
  have he : 11*k+i.val = n := Nat.div_add_mod n 11
  rw [he] at h
  have hmod : (11*(phase k).val+i.val)%44 = n%44 := by dsimp [phase,k,i]; omega
  simpa only [DyadicRecurrence.companionVal,hmod] using h

end AffineCertificate

theorem OMA.solution : type_of% @OMA.S_oeis_a362884.main :=
  DyadicRecurrence.result_from_companion AffineCertificate.whole_sequence
