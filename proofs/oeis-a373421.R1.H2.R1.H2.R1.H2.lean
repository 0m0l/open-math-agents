import OMAReductions.R_oeis_a373421_R1_H2_R1_H2_R1

/-
OEIS A373421: the last three residue classes.
Together with the sibling steps, this gives the pentagonal case of
Somu and Tran, JIS 27 (2024), 24.5.1,
Conjecture 13, with the sharper threshold from A373421. The imported
reduction supplies the practical multiplication and smooth-number lemmas.

Suppose n fails, write W = floor(sqrt(24 n)) + 1, and lift the two parity
roots of P(k) = k(3k-1)/2 ≡ n through moduli 2^a 3^b. Whenever a modulus
has enough divisor sum, its root has X = 6k-1 at least W. Many locations
of the excess X-W are ruled out by shifting k down modulo a smaller
smooth divisor. Masks below overapproximate the possible locations on
an integer grid; the lemmas on shifts allow both outcomes of rounding.

To handle all large n, both roots are forced to be stationary throughout
a long central stretch. Track a binary prefix and a ternary suffix into
that stretch. The sum at one tip and the difference at the other fix the
central roots in terms of the two scales. A pair of congruences then fixes
the normalized excess 24(P(k)-n) divided by the product of the scales.
The resulting finite set of templates is handled with practical shifts:
their bounds are linear in the two scales and can be checked at endpoints.
Two residual templates are covered after rescaling and a finite grid.

For smaller n the same tracks go from tip to tip. CRT recovers n in its
band, and short certificates give the remaining practical representations.
All tables are checked in the kernel; they supply no assumptions.
-/

/- Check the large tables in sequential pieces of one proof to bound
the peak memory used by concurrent kernel reductions. -/

/- Two root trajectories for ordinary pentagonal numbers. -/
namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal

lemma twiceP (k : ℕ) : 2 * polygonal k + k = 3*k*k := by
  unfold polygonal
  have p : 2 ∣ k * (3*k - 1) := by
    rcases Nat.even_or_odd k with h | h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · apply dvd_mul_of_dvd_right
      obtain ⟨j,hj⟩ := h
      exact ⟨3*j+1, by omega⟩
  rw [Nat.mul_div_cancel' p]
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (by nlinarith : k+1 ≤ (k+1)*(3*(k+1)))]
    ring

lemma squareP (k : ℕ) (hk : 0 < k) : 24 * polygonal k + 1 = (6*k-1)^2 := by
  have g : 6*k-1+1 = 6*k := by omega
  nlinarith [twiceP k, congrArg (fun x : ℕ => x^2) g]

lemma int2 (k : ℕ) : 2 * (polygonal k : ℤ) + k = 3*k*k := by
  exact_mod_cast twiceP k

lemma pdiff (k l : ℕ) :
    2 * ((polygonal l : ℤ) - polygonal k) =
      ((l:ℤ)-k)*(3*((l:ℤ)+k)-1) := by
  linear_combination int2 l - int2 k

lemma shiftP {m k l : ℕ} (h : k ≡ l [MOD 2*m]) :
    polygonal k ≡ polygonal l [MOD m] := by
  apply Nat.modEq_iff_dvd.mpr
  obtain ⟨z,hz⟩ := h.dvd
  push_cast at hz
  refine ⟨z*(3*((l:ℤ)+k)-1), ?_⟩
  apply mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0)
  rw [pdiff,hz]
  ring

lemma rootMul {k l m : ℕ} (h : polygonal k ≡ polygonal l [MOD m]) :
    (2*(m:ℤ)) ∣ ((l:ℤ)-k)*(3*((l:ℤ)+k)-1) := by
  rw [← pdiff]
  exact mul_dvd_mul_left _ h.dvd

lemma sameParity {k l a b : ℕ}
    (h : polygonal k ≡ polygonal l [MOD 2^a*3^b])
    (p : k%2=l%2) : k ≡ l [MOD 2*(2^a*3^b)] := by
  let z : ℤ := 3*((l:ℤ)+k)-1
  obtain ⟨u,hu⟩ : ∃ u : ℤ, (l:ℤ)+k=2*u := ⟨((l:ℤ)+k)/2, by omega⟩
  have h2 : IsCoprime z 2 := ⟨-1,3*u, by dsimp [z]; rw [hu]; ring⟩
  have h3 : IsCoprime z 3 := ⟨-1,(l:ℤ)+k, by dsimp [z];ring⟩
  have hc : IsCoprime z (2*((2^a*3^b:ℕ):ℤ)) := by
    push_cast
    exact h2.mul_right (h2.pow_right.mul_right h3.pow_right)
  apply Nat.modEq_iff_dvd.mpr
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact hc.symm.dvd_of_dvd_mul_right (rootMul h)

lemma sameThree {k l b : ℕ} (h : polygonal k ≡ polygonal l [MOD 3^b]) :
    k ≡ l [MOD 3^b] := by
  have h3 : IsCoprime (3*((l:ℤ)+k)-1) 3 := ⟨-1,(l:ℤ)+k, by ring⟩
  have hc : IsCoprime (3*((l:ℤ)+k)-1) ((3^b:ℕ):ℤ) := by
    push_cast;exact h3.pow_right
  exact Nat.modEq_iff_dvd.mpr (hc.symm.dvd_of_dvd_mul_right
    (dvd_trans (dvd_mul_left _ 2) (rootMul h)))

lemma binarySum {k l a : ℕ} (h : polygonal k ≡ polygonal l [MOD 2^a])
    (p : k%2≠l%2) : (2*(2^a:ℤ)) ∣ 3*((l:ℤ)+k)-1 := by
  have hc : IsCoprime ((l:ℤ)-k) 2 := by
    refine ⟨1, (1-((l:ℤ)-k))/2, ?_⟩
    omega
  have cp : IsCoprime ((l:ℤ)-k) (2*((2^a:ℕ):ℤ)) := by
    push_cast;exact hc.mul_right hc.pow_right
  have z := cp.symm.dvd_of_dvd_mul_left (rootMul h)
  push_cast at z
  exact z


def rootAt (n r a b k : ℕ) : Prop :=
  k < 2 * (2^a*3^b) ∧ k%2 = r ∧ polygonal k ≡ n [MOD 2^a*3^b]

lemma roots (n r : ℕ) (hr : r≤1) :
    ∃ k : ℕ → ℕ → ℕ, ∀ a b, rootAt n r a b (k a b) := by
  suffices ∀ a b, ∃ k, rootAt n r a b k from by
    choose k h using this
    exact ⟨k,h⟩
  intro a b
  let m := 2^a*3^b
  have hm : 0 < m := by dsimp [m]; positivity
  let f : Fin m → Fin m := fun x => ⟨polygonal (2*x.val+r)%m, Nat.mod_lt _ hm⟩
  have fi : Function.Injective f := by
    intro x y he
    have pe : polygonal (2*x.val+r) ≡ polygonal (2*y.val+r) [MOD 2^a*3^b] :=
      congrArg Fin.val he
    have eq : (2*x.val+r)%(2*m) = (2*y.val+r)%(2*m) := sameParity pe (by omega)
    rw [Nat.mod_eq_of_lt (by omega : 2*x.val+r<2*m),
        Nat.mod_eq_of_lt (by omega : 2*y.val+r<2*m)] at eq
    exact Fin.ext (by omega)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective fi ⟨n%m, Nat.mod_lt _ hm⟩
  exact ⟨2*x.val+r, show 2*x.val+r<2*m by omega, by omega, congrArg Fin.val hx⟩

def sig (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

lemma sigSmooth (a b : ℕ) :
    2 * sig (2^a*3^b) = (2*2^a - 1)*(3*3^b - 1) := by
  have hc : Nat.Coprime (2^a) (3^b) := Nat.Coprime.pow a b (by decide)
  unfold sig
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.sum_divisors_prime_pow Nat.prime_two,
      Nat.sum_divisors_prime_pow Nat.prime_three, Nat.geomSum_eq (by decide : 2≤2),
      Nat.geomSum_eq (by decide : 2≤3),pow_succ',pow_succ', Nat.div_one]
  have h : 2 * ((3*3^b-1)/2) = 3*3^b-1 := by
    have : 3^b % 2 = 1 := by
      rw [Nat.pow_mod];norm_num
    omega
  rw [mul_left_comm,h]

def cap (a b : ℕ) : ℕ :=
  12*(2^a*3^b)*((2*2^a - 1)*(3*3^b - 1)+2)

lemma cap_eq (a b : ℕ) : cap a b = 24 * ((2^a*3^b)*(sig (2^a*3^b)+1)) := by
  unfold cap
  rw [← sigSmooth]
  ring

lemma fit {n k m : ℕ} (hm : IsPractical m) (hc : polygonal k ≡ n [MOD m])
    (hl : polygonal k < n) (hu : 24*n ≤ 24*polygonal k + 24*(m*(sig m+1))) :
    IsRepresentable n := by
  obtain ⟨u,hu'⟩ := (Nat.modEq_iff_dvd' hl.le).mp hc
  have pos : 0 < m := hm.1
  have up : u ≤ sig m+1 := Nat.le_of_mul_le_mul_left (by omega) pos
  have pu : 0 < u := by
    by_contra! h
    have : u=0 := by omega
    rw [this,mul_zero] at hu'
    omega
  exact ⟨m*u,k,practical_mul hm pu up,by omega⟩

def radius (n : ℕ) : ℕ := Nat.sqrt (24*n)+1
def excess (n k : ℕ) : ℕ := 6*k-1-radius n
lemma rad_le (n : ℕ) : 24*n+1 ≤ (radius n)^2 := by
  unfold radius
  rw [pow_two]
  exact Nat.lt_succ_sqrt _
lemma le_rad (n : ℕ) : (radius n-1)^2 ≤ 24*n := by
  unfold radius
  rw [Nat.add_sub_cancel,pow_two]
  exact Nat.sqrt_le _

lemma inside {n k x : ℕ} (hx : 6*k=x+1) (hl : x < radius n) : polygonal k < n := by
  have hp := squareP k (by omega)
  rw [hx,Nat.add_sub_cancel] at hp
  have := le_trans (Nat.pow_le_pow_left (by omega : x ≤ radius n-1) 2) (le_rad n)
  omega

lemma above {n r a b k : ℕ} (hn : 0 < n) (bad : ¬ IsRepresentable n)
    (hr : rootAt n r a b k) (ha : 1 ≤ a)
    (big : (radius n)^2 ≤ cap a b) :
    6*k = radius n + 1 + excess n k := by
  have le : radius n + 1 ≤ 6*k := by
    by_contra! h
    apply bad
    apply fit (practical_smooth a b ha) hr.2.2
    · by_cases kh : k=0
      · simpa [kh,polygonal] using hn
      · exact inside (x:=6*k-1) (by omega) (by omega)
    rw [cap_eq] at big
    have := rad_le n
    omega
  unfold excess
  omega

lemma missed {n k a b u δ : ℕ} (bad : ¬ IsRepresentable n)
    (hk : 6*k = radius n + 1 + excess n k) (ha : 1 ≤ a)
    (hc : polygonal k ≡ n [MOD 2^a*3^b])
    (crossing : excess n k + δ = 12*u*(2^a*3^b))
    (pos : 0 < δ) (cut : δ ≤ radius n)
    (bound : 2*radius n*δ ≤ cap a b + δ^2) : False := by
  let f := 2^a*3^b
  have move : 2*f*u ≤ k := by
    have e : 6*(2*f*u) = 12*u*(2^a*3^b) := by dsimp [f];ring
    omega
  let j := k-2*f*u
  have hj : k = j+2*f*u := (Nat.sub_add_cancel move).symm
  have d : 6*j+δ = radius n+1 := by
    have e : 6*k = 6*j+12*u*(2^a*3^b) := by rw [hj];dsimp [f];ring
    omega
  have lm : j ≡ k [MOD 2*f] := by
    apply (Nat.modEq_iff_dvd' (show j≤k by omega)).mpr
    exact ⟨u,by omega⟩
  apply bad
  apply fit (practical_smooth a b ha) ((shiftP lm).trans hc)
  · exact inside (x:=radius n-δ) (by omega) (by omega)
  rw [← cap_eq]
  have sq := squareP j (by omega)
  have ss : radius n = (6*j-1) + δ := by omega
  have eq : (radius n)^2 + δ^2 = (6*j-1)^2 + 2*radius n*δ := by
    rw [ss];ring
  have := rad_le n
  omega

end Pen

namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal

structure Level where
  a : ℕ
  b : ℕ

def sz (v : Level) : ℕ := Nat.mul (Nat.pow 2 v.a) (Nat.pow 3 v.b)

def heat (v : Level) : ℕ := Nat.mul (Nat.mul 12 (sz v))
  (Nat.mul (Nat.sub (Nat.mul 2 (Nat.pow 2 v.a)) 1) (Nat.sub (Nat.mul 3 (Nat.pow 3 v.b)) 1))

lemma szPos (v : Level) : 0 < sz v := by
  change 0 < 2^v.a*3^v.b
  positivity

lemma heat_eq (v : Level) : heat v = 24 * (sz v * sig (sz v)) := by
  change 12 * sz v * ((2*2^v.a-1)*(3*3^v.b-1)) = _
  rw [← sigSmooth]
  change 12 * sz v * (2 * sig (sz v)) = _
  ring

lemma scaled (v r : Level) :
    2^(v.a+r.a)*3^(v.b+r.b) = sz v * sz r := by
  change _ = (2^v.a*3^v.b)*(2^r.a*3^r.b)
  rw [pow_add,pow_add]; ring

lemma heat_le (v r : Level) : heat v * sz r ^ 2 ≤ cap (v.a+r.a) (v.b+r.b) := by
  rw [heat_eq, cap_eq, scaled]
  have z : sz r * sig (sz v) ≤ sig (sz v*sz r) := by
    rw [mul_comm (sz v)]
    exact sigma_mul_lower _ _ (szPos r) (szPos v)
  calc
    _ = 24 * (sz v * sz r * (sz r * sig (sz v))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (z.trans (Nat.le_succ _)))

structure Band where
  l : ℕ
  h : ℕ
  g : ℕ
  d : ℕ

structure Region (n : ℕ) (c : Band) (r : Level) : Prop where
  pos : 0 < n
  bad : ¬ IsRepresentable n
  g : 0 < c.g
  d : 0 < c.d
  lo : c.l * sz r ≤ radius n
  hi : radius n ≤ c.h * sz r

def coord (c : Band) (r : Level) (e : ℕ) : ℕ := e*c.g/(c.d*sz r)

def OK (c : Band) (v : Level) : Bool :=
  Nat.ble 1 v.a && Nat.ble (Nat.mul c.h c.h) (heat v)

def At (n p : ℕ) (r v : Level) (k : ℕ) : Prop :=
  rootAt n p (v.a+r.a) (v.b+r.b) k

variable {n p k : ℕ} {c : Band} {r v : Level}

lemma bound (R : Region n c r) (o : OK c v) (K : At n p r v k) :
    6*k = radius n+1+excess n k ∧ 6*k < 12*sz v*sz r := by
  simp only [OK,Bool.and_eq_true,Nat.ble_eq] at o
  have big : (radius n)^2 ≤ cap (v.a+r.a) (v.b+r.b) := by
    refine le_trans (Nat.pow_le_pow_left R.hi 2) (le_trans ?_ (heat_le v r))
    rw [mul_pow,pow_two c.h]
    exact Nat.mul_le_mul_right _ o.2
  have lt := K.1
  rw [scaled] at lt
  rw [Nat.mul_assoc 12]
  exact ⟨above R.pos R.bad K (by omega) big,by omega⟩

def dn (c : Band) (z : ℕ) : ℕ := Nat.div (Nat.mul z c.g) c.d
def up (c : Band) (z : ℕ) : ℕ := Nat.div (Nat.sub (Nat.add (Nat.mul z c.g) c.d) 1) c.d

lemma ls_dn (R : Region n c r) (e x : ℕ) (h : coord c r e < dn c x) :
    e < x*sz r := by
  have hp := szPos r
  have hd := R.d
  have hm := Nat.div_lt_iff_lt_mul (Nat.mul_pos hd hp) |>.mp h
  have lt : dn c x*c.d ≤ x*c.g := by
    rw [mul_comm]
    exact Nat.mul_div_le _ _
  apply Nat.lt_of_mul_lt_mul_right (a:=c.g)
  calc
    e*c.g < dn c x*(c.d*sz r) := hm
    _ ≤ x*c.g*sz r := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ lt
    _ = x*sz r*c.g := by ring

lemma up_le (R : Region n c r) (e x : ℕ) (h : up c x ≤ coord c r e) :
    x*sz r ≤ e := by
  have hp := szPos r
  have hd := R.d
  have hm := Nat.le_div_iff_mul_le (Nat.mul_pos hd hp) |>.mp h
  have lt : x*c.g ≤ up c x*c.d := by
    have H := Nat.lt_div_mul_add (a:=x*c.g+c.d-1) hd
    change x*c.g ≤ (x*c.g+c.d-1)/c.d*c.d
    omega
  apply Nat.le_of_mul_le_mul_right _ R.g
  calc
    x*sz r*c.g = x*c.g*sz r := by ring
    _ ≤ up c x*c.d*sz r := Nat.mul_le_mul_right _ lt
    _ ≤ e*c.g := by rw [mul_assoc];exact hm

def ones (z : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 z) 1
def top (c : Band) (v : Level) : ℕ := ones (up c (Nat.sub (Nat.mul 12 (sz v)) c.l))
def hit (b i : ℕ) : Prop := Nat.testBit b i = true

lemma hit_ones {x y : ℕ} (h : y < x) : hit (ones x) y := by
  change ((1 <<< x)-1 : ℕ).testBit y = true
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

lemma inTop (R : Region n c r) (o : OK c v) (K : At n p r v k) :
    hit (top c v) (coord c r (excess n k)) := by
  apply hit_ones
  by_contra! h
  have e := up_le R _ _ h
  change (12*sz v-c.l)*sz r ≤ excess n k at e
  rw [Nat.sub_mul] at e
  have := R.lo
  obtain ⟨h₁,h₂⟩ := bound R o K
  omega

def stepD (c : Band) (f : Level) (u : ℕ) :=
  Nat.min c.l (Nat.div (heat f) (Nat.sub (Nat.mul 2 c.h) u))

def gap (c : Band) (f : Level) :=
  let d := stepD c f (stepD c f (stepD c f (stepD c f 0)))
  if Nat.ble d c.l && Nat.ble (Nat.mul (Nat.mul 2 c.h) d) (Nat.add (heat f) (Nat.mul d d)) then d else 0

lemma gap_ok (c : Band) (f : Level) :
    gap c f ≤ c.l ∧ 2*c.h*gap c f ≤ heat f + gap c f ^ 2 := by
  simp only [gap]
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    rw [pow_two];exact h
  · simp

lemma less_quad {x y w : ℕ} (h : x≤y) (g : y≤w) :
    2*w*x+y^2 ≤ 2*w*y+x^2 := by
  zify at *
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g),sq_nonneg (y-x)]

lemma gap_bound (R : Region n c r) (f : Level) {δ : ℕ} (h : δ ≤ gap c f * sz r) :
    δ ≤ radius n ∧ 2*radius n*δ ≤ cap (f.a+r.a) (f.b+r.b) + δ^2 := by
  obtain ⟨hl, hh⟩ := gap_ok c f
  have g : gap c f * sz r ≤ radius n :=
    le_trans (Nat.mul_le_mul_right _ hl) R.lo
  refine ⟨h.trans g, ?_⟩
  have z : 2*radius n*(gap c f *sz r) ≤ cap (f.a+r.a) (f.b+r.b) + (gap c f *sz r)^2 := by
    calc
      _ ≤ 2*(c.h*sz r)*(gap c f*sz r) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ R.hi)
      _ = 2*c.h*gap c f * sz r^2 := by ring
      _ ≤ (heat f + gap c f ^2) * sz r^2 := Nat.mul_le_mul_right _ hh
      _ ≤ _ := by rw [add_mul,← mul_pow];exact Nat.add_le_add_right (heat_le f r) _
  have := less_quad h g
  omega

def drop (v : Level) (i : ℕ) : Level := ⟨Nat.sub v.a i,v.b⟩

lemma avoid (R : Region n c r) (o : OK c v) (K : At n p r v k)
    {i : ℕ} (hi : i < v.a) (u : ℕ) :
    let f := drop v i
    let x := 12*u*sz f
    let j := coord c r (excess n k)
    j < up c (x-gap c f) ∨ dn c x ≤ j := by
  intro f x j
  by_contra! h
  have h₁ := up_le R _ _ h.1
  have h₂ := ls_dn R _ _ h.2
  rw [Nat.sub_mul] at h₁
  let δ := x*sz r-excess n k
  have δl : 0 < δ := by dsimp [δ];omega
  have δu : δ ≤ gap c f *sz r := by dsimp [δ];omega
  obtain ⟨cut,b⟩ := gap_bound R f δu
  have fa : f.a = v.a - i := rfl
  have fb : f.b = v.b := rfl
  have dvd : 2^(f.a+r.a)*3^(f.b+r.b) ∣ 2^(v.a+r.a)*3^(v.b+r.b) := by
    rw [fb]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _
  have eq : excess n k + δ = 12*u*(2^(f.a+r.a)*3^(f.b+r.b)) := by
    rw [scaled,← Nat.mul_assoc]
    change excess n k + (x*sz r-excess n k) = x*sz r
    omega
  exact missed R.bad (bound R o K).1 (by omega) (K.2.2.of_dvd dvd) eq δl cut b

def trim (x l h : ℕ) : ℕ :=
  Nat.lor (Nat.land x (ones l)) (Nat.shiftLeft (Nat.shiftRight x h) h)

lemma trim_keeps {x l h t : ℕ} (ht : hit x t) (hs : t < l ∨ h ≤ t) :
    hit (trim x l h) t := by
  change Nat.testBit ((x &&& ones l) ||| ((x >>> h) <<< h)) t = true
  rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  unfold hit at ht
  rcases hs with hl | hh
  · have := hit_ones hl
    unfold hit at this
    simp [this,ht]
  · have e : h + (t-h) = t := by omega
    simp [e,ht,hh]

def slit (c : Band) (f : Level) (u x : ℕ) : ℕ :=
  let z := Nat.mul (Nat.mul 12 u) (sz f)
  trim x (up c (Nat.sub z (gap c f))) (dn c z)

def teeth (c : Band) (f : Level) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => slit c f (Nat.add (Nat.mul 2 j) 1) (teeth c f x j)

def comb (c : Band) (v : Level) : ℕ → ℕ
  | 0 => top c v
  | j+1 =>
      if Nat.ble (j+2) v.a then teeth c (drop v (j+1)) (comb c v j) (Nat.shiftLeft 1 j)
      else comb c v j

def screen (c : Band) (v : Level) : ℕ := comb c v 5

lemma inScreen (R : Region n c r) (o : OK c v) (K : At n p r v k) :
    hit (screen c v) (coord c r (excess n k)) := by
  suffices ∀ j, hit (comb c v j) (coord c r (excess n k)) from this 5
  intro j
  induction j with
  | zero => exact inTop R o K
  | succ j ih =>
    rw [comb]
    split
    · rename_i h
      have g : j+1 < v.a := Nat.ble_eq.mp h
      generalize Nat.shiftLeft 1 j = b
      induction b with
      | zero => exact ih
      | succ b hb =>
        rw [teeth]
        exact trim_keeps hb (avoid R o K g _)
    · exact ih

end Pen

namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal
variable {n p k l : ℕ} {c : Band} {r v w : Level}

def meet (v w : Level) : Level := ⟨Nat.min v.a w.a, Nat.min v.b w.b⟩
def stride (v w : Level) : ℕ := Nat.mul 12 (sz (meet v w))
def link (c : Band) (v w : Level) : Bool :=
  let z := Nat.add c.l (Nat.mul 3 (stride v w))
  Nat.ble (Nat.mul 12 (sz v)) z && Nat.ble (Nat.mul 12 (sz w)) z

lemma swapS (v w : Level) : stride v w = stride w v := by
  have t : meet v w = meet w v := by
    change Level.mk (min v.a w.a) (min v.b w.b) = Level.mk (min w.a v.a) (min w.b v.b)
    rw [min_comm v.a,min_comm v.b]
  unfold stride;rw [t]

lemma swapL (c : Band) (v w : Level) (h : link c v w) : link c w v := by
  simp only [link,Bool.and_eq_true] at h ⊢
  rw [swapS w v]
  exact ⟨h.2,h.1⟩

lemma common (A : At n p r v k) (B : At n p r w l) :
    6*k ≡ 6*l [MOD stride v w*sz r] := by
  let f := meet v w
  have f1 : f.a ≤ v.a := min_le_left _ _
  have f2 : f.b ≤ v.b := min_le_left _ _
  have g1 : f.a ≤ w.a := min_le_right _ _
  have g2 : f.b ≤ w.b := min_le_right _ _
  have ua : 2^(f.a+r.a)*3^(f.b+r.b) ∣ 2^(v.a+r.a)*3^(v.b+r.b) :=
    Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have ub : 2^(f.a+r.a)*3^(f.b+r.b) ∣ 2^(w.a+r.a)*3^(w.b+r.b) :=
    Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have h := sameParity ((A.2.2.of_dvd ua).trans (B.2.2.of_dvd ub).symm)
    (A.2.1.trans B.2.1.symm)
  change 6*k ≡ 6*l [MOD 12*sz f*sz r]
  rw [show 12*sz f*sz r=6*(2*(2^(f.a+r.a)*3^(f.b+r.b))) by rw [scaled];ring]
  exact h.mul_left' 6

lemma smallJump {x y d : ℕ} (h : x ≡ y [MOD d]) (hx : x < 3*d) (hy : y < 3*d) :
    ∃ j ≤ 4, x+j*d = y+2*d := by
  have le : x ≤ y+2*d := by
    by_contra! e
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (show y ≤ x by omega)).mp h.symm
    have low : 3 ≤ u := by
      by_contra! e'
      have := Nat.mul_le_mul_left d (show u≤2 by omega)
      omega
    have := Nat.mul_le_mul_left d low
    omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' le).mp (h.trans (by
      apply (Nat.modEq_iff_dvd' (by omega)).mpr
      exact ⟨2,by omega⟩))
  exact ⟨q,by
    by_contra! h5
    have := Nat.mul_le_mul_left d (show 5≤q by omega)
    omega, by rw [mul_comm q d]; omega⟩

lemma step (R : Region n c r)
    (a : OK c v) (b : OK c w) (g : link c v w)
    (A : At n p r v k) (B : At n p r w l) :
    ∃ j ≤ 4, excess n k + j * (stride v w * sz r) =
      excess n l + 2 * (stride v w * sz r) := by
  obtain ⟨ak,lk⟩ := bound R a A
  obtain ⟨bl,ll⟩ := bound R b B
  have h := common A B
  rw [ak,bl] at h
  have eq := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h
  simp only [link,Bool.and_eq_true,Nat.ble_eq] at g
  change 12*sz v ≤ c.l+3*stride v w ∧ 12*sz w ≤ c.l+3*stride v w at g
  have x := Nat.mul_le_mul_right (sz r) g.1
  have y := Nat.mul_le_mul_right (sz r) g.2
  rw [add_mul,mul_assoc 3] at x y
  have := R.lo
  exact smallJump eq (by omega) (by omega)

def rise (x t : ℕ) := Nat.shiftLeft (Nat.lor x (Nat.shiftLeft x 1)) t
def sink (x t : ℕ) := Nat.shiftRight (Nat.lor x (Nat.shiftRight x 1)) t
def hop (c : Band) (d x : ℕ) : ℕ → ℕ
  | 0 => sink x (dn c (Nat.mul 2 d))
  | 1 => sink x (dn c d)
  | 2 => x
  | 3 => rise x (dn c d)
  | _ => rise x (dn c (Nat.mul 2 d))
def cover (c : Band) (d x : ℕ) :=
  Nat.lor (Nat.lor (hop c d x 0) (hop c d x 1))
    (Nat.lor x (Nat.lor (hop c d x 3) (hop c d x 4)))

lemma hit_left {x i j : ℕ} (h : hit x i) (hij : i=j) : hit x j := hij ▸ h

lemma hit_or {x y i : ℕ} : hit (Nat.lor x y) i ↔ hit x i ∨ hit y i := by
  unfold hit
  change (x ||| y).testBit i = true ↔ _
  rw [Nat.testBit_lor,Bool.or_eq_true]

lemma hit_and {x y i : ℕ} : hit (Nat.land x y) i ↔ hit x i ∧ hit y i := by
  unfold hit
  change (x &&& y).testBit i = true ↔ _
  rw [Nat.testBit_land,Bool.and_eq_true]

lemma grow {x i j t : ℕ} (h : hit x i) (g : j=i+t ∨ j=i+t+1) : hit (rise x t) j := by
  change ((x ||| (x <<< 1)) <<< t).testBit j = true
  rw [Nat.testBit_shiftLeft,Nat.testBit_or,Nat.testBit_shiftLeft]
  unfold hit at h
  rcases g with g|g
  · have a : j-t=i := by omega
    simp [a,h,show j ≥ t by omega]
  · have a : j-t-1=i := by omega
    simp [a,h,show j ≥ t by omega,show j-t≥1 by omega]

lemma shrink {x i j t : ℕ} (h : hit x i) (g : i=j+t ∨ i=j+t+1) : hit (sink x t) j := by
  change ((x ||| (x >>> 1)) >>> t).testBit j = true
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftRight]
  unfold hit at h
  rcases g with g|g
  · simp [show t+j=i by omega,h]
  · simp [show 1+(t+j)=i by omega,h]

lemma cell (R : Region n c r) {x y d : ℕ} (h : y=x+d*sz r) :
    coord c r y=coord c r x+dn c d ∨ coord c r y=coord c r x+dn c d+1 := by
  unfold coord
  change y*c.g / (c.d*sz r) = _ + d*c.g / c.d ∨ _ = _ + d*c.g / c.d + 1
  rw [h,add_mul,mul_right_comm d (sz r) c.g, Nat.add_div (Nat.mul_pos R.d (szPos r)),
    Nat.mul_div_mul_right _ _ (szPos r)]
  split <;> omega

lemma hop_keeps (R : Region n c r) {x z y j d : ℕ} (hj : j ≤ 4)
    (ht : x+j*(d*sz r) = y+2*(d*sz r))
    (h : hit z (coord c r x)) : hit (hop c d z j) (coord c r y) := by
  interval_cases j
  · exact shrink h (cell R (d:=2*d) (by rw [mul_assoc];omega))
  · exact shrink h (cell R (by omega))
  · exact hit_left h (by rw [show x=y by omega])
  · exact grow h (cell R (by omega))
  · exact grow h (cell R (d:=2*d) (by rw [mul_assoc];omega))

lemma cover_step (R : Region n c r)
    (a : OK c v) (b : OK c w) (g : link c v w)
    (A : At n p r v k) (B : At n p r w l) {z : ℕ}
    (h : hit z (coord c r (excess n k))) :
    hit (cover c (stride v w) z) (coord c r (excess n l)) := by
  obtain ⟨j,hj,e⟩ := step R a b g A B
  have t := hop_keeps R hj e h
  simp only [cover,hit_or]
  interval_cases j
  · exact Or.inl (Or.inl t)
  · exact Or.inl (Or.inr t)
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (Or.inl t))
  · exact Or.inr (Or.inr (Or.inr t))

def pathOK (c : Band) : Level → List Level → Bool
  | v, [] => OK c v
  | v, w::u => OK c v && link c v w && pathOK c w u

def back (c : Band) : Level → List Level → ℕ
  | v, [] => screen c v
  | v, w::u => Nat.land (screen c v) (cover c (stride v w) (back c w u))

lemma pathOK.start {u : List Level} (g : pathOK c v u) : OK c v := by
  cases u with
  | nil => exact g
  | cons w u =>
    simp only [pathOK,Bool.and_eq_true] at g
    exact g.1.1

lemma inBack (R : Region n c r) {u : List Level} (o : pathOK c v u)
    (K : At n p r v k) :
    hit (back c v u) (coord c r (excess n k)) := by
  induction u generalizing v k with
  | nil => exact inScreen R o K
  | cons w u ih =>
    rw [back]
    simp only [pathOK,Bool.and_eq_true] at o
    have hp : p≤1 := by have := K.2.1;omega
    obtain ⟨f,hf⟩ := roots n p hp
    have A : At n p r w (f (w.a+r.a) (w.b+r.b)) := hf _ _
    apply hit_and.mpr
    refine ⟨inScreen R o.1.1 K, ?_⟩
    rw [swapS]
    exact cover_step R (pathOK.start o.2) o.1.1 (swapL _ _ _ o.1.2) A K (ih o.2 A)

def narrow (c : Band) (v : Level) (l h : List Level) (z : ℕ) : Bool :=
  pathOK c v l && pathOK c v h &&
  Nat.ble (Nat.land (back c v l) (back c v h)) (ones (dn c z))

lemma below {i m z : ℕ} (ht : hit m i) (h : m≤ones z) : i<z := by
  have hm : m < 2^z := by
    change m ≤ (1 <<< z)-1 at h
    rw [Nat.shiftLeft_eq,one_mul] at h
    have : 0 < 2^z := by positivity
    omega
  by_contra! hh
  have lw := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have nh : m.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm lw)
  unfold hit at ht
  simp [nh] at ht

lemma narrow_lemma (R : Region n c r) (K : At n p r v k)
    {l h : List Level} {z : ℕ} (g : narrow c v l h z) :
    excess n k < z*sz r := by
  simp only [narrow,Bool.and_eq_true,Nat.ble_eq] at g
  exact ls_dn R _ _ (below (hit_and.mpr ⟨inBack R g.1.1 K,inBack R g.1.2 K⟩) g.2)

end Pen

namespace Pen

def pivot : Level := ⟨64,54⟩
def cenBand (i : ℕ) : Band :=
  ⟨(8+i)*(sz pivot/2), (9+i)*(sz pivot/2), 12288, 6*sz pivot⟩

def cenL0 : List Level := [⟨65,53⟩,⟨67,52⟩,⟨68,51⟩,⟨70,50⟩,⟨72,49⟩,⟨73,48⟩,⟨75,47⟩,⟨76,46⟩,⟨78,45⟩,⟨79,44⟩,⟨81,43⟩,⟨83,42⟩,⟨84,41⟩,⟨86,40⟩,⟨87,39⟩,⟨89,38⟩,⟨91,37⟩,⟨92,36⟩,⟨94,35⟩,⟨95,34⟩,⟨97,33⟩,⟨98,32⟩,⟨100,31⟩,⟨102,30⟩,⟨103,29⟩,⟨105,28⟩,⟨106,27⟩,⟨108,26⟩,⟨110,25⟩,⟨111,24⟩,⟨113,23⟩,⟨114,22⟩,⟨116,21⟩,⟨117,20⟩,⟨119,19⟩,⟨121,18⟩,⟨122,17⟩,⟨124,16⟩,⟨125,15⟩,⟨127,14⟩,⟨129,13⟩,⟨130,12⟩,⟨132,11⟩,⟨133,10⟩,⟨135,9⟩,⟨136,8⟩,⟨138,7⟩,⟨140,6⟩,⟨141,5⟩,⟨143,4⟩,⟨144,3⟩,⟨146,2⟩,⟨148,1⟩]
def cenR0 : List Level := [⟨62,55⟩,⟨60,56⟩,⟨59,57⟩,⟨57,58⟩,⟨56,59⟩,⟨54,60⟩,⟨52,61⟩,⟨51,62⟩,⟨49,63⟩,⟨48,64⟩,⟨46,65⟩,⟨45,66⟩,⟨43,67⟩,⟨41,68⟩,⟨40,69⟩,⟨38,70⟩,⟨37,71⟩,⟨35,72⟩,⟨33,73⟩,⟨32,74⟩,⟨30,75⟩,⟨29,76⟩,⟨27,77⟩,⟨26,78⟩,⟨24,79⟩,⟨22,80⟩,⟨21,81⟩,⟨19,82⟩,⟨18,83⟩,⟨16,84⟩,⟨14,85⟩,⟨13,86⟩,⟨11,87⟩,⟨10,88⟩,⟨8,89⟩,⟨7,90⟩,⟨5,91⟩,⟨3,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen0 : narrow (cenBand 0) pivot cenL0 cenR0 (sz pivot) = true := by decide +kernel

def cenL1 : List Level := [⟨65,53⟩,⟨67,52⟩,⟨68,51⟩,⟨70,50⟩,⟨72,49⟩,⟨73,48⟩,⟨75,47⟩,⟨76,46⟩,⟨78,45⟩,⟨80,44⟩,⟨81,43⟩,⟨83,42⟩,⟨84,41⟩,⟨86,40⟩,⟨88,39⟩,⟨89,38⟩,⟨91,37⟩,⟨92,36⟩,⟨94,35⟩,⟨95,34⟩,⟨97,33⟩,⟨99,32⟩,⟨100,31⟩,⟨102,30⟩,⟨103,29⟩,⟨105,28⟩,⟨107,27⟩,⟨108,26⟩,⟨110,25⟩,⟨111,24⟩,⟨113,23⟩,⟨114,22⟩,⟨116,21⟩,⟨118,20⟩,⟨119,19⟩,⟨121,18⟩,⟨122,17⟩,⟨124,16⟩,⟨126,15⟩,⟨127,14⟩,⟨129,13⟩,⟨130,12⟩,⟨132,11⟩,⟨133,10⟩,⟨135,9⟩,⟨137,8⟩,⟨138,7⟩,⟨140,6⟩,⟨141,5⟩,⟨143,4⟩,⟨145,3⟩,⟨146,2⟩,⟨148,1⟩]
def cenR1 : List Level := [⟨62,55⟩,⟨61,56⟩,⟨59,57⟩,⟨57,58⟩,⟨56,59⟩,⟨54,60⟩,⟨53,61⟩,⟨51,62⟩,⟨49,63⟩,⟨48,64⟩,⟨46,65⟩,⟨45,66⟩,⟨43,67⟩,⟨42,68⟩,⟨40,69⟩,⟨38,70⟩,⟨37,71⟩,⟨35,72⟩,⟨34,73⟩,⟨32,74⟩,⟨30,75⟩,⟨29,76⟩,⟨27,77⟩,⟨26,78⟩,⟨24,79⟩,⟨23,80⟩,⟨21,81⟩,⟨19,82⟩,⟨18,83⟩,⟨16,84⟩,⟨15,85⟩,⟨13,86⟩,⟨11,87⟩,⟨10,88⟩,⟨8,89⟩,⟨7,90⟩,⟨5,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen1 : narrow (cenBand 1) pivot cenL1 cenR1 (sz pivot) = true := by decide +kernel

def cenL2 : List Level := [⟨65,53⟩,⟨67,52⟩,⟨69,51⟩,⟨70,50⟩,⟨72,49⟩,⟨73,48⟩,⟨75,47⟩,⟨77,46⟩,⟨78,45⟩,⟨80,44⟩,⟨81,43⟩,⟨83,42⟩,⟨84,41⟩,⟨86,40⟩,⟨88,39⟩,⟨89,38⟩,⟨91,37⟩,⟨92,36⟩,⟨94,35⟩,⟨96,34⟩,⟨97,33⟩,⟨99,32⟩,⟨100,31⟩,⟨102,30⟩,⟨103,29⟩,⟨105,28⟩,⟨107,27⟩,⟨108,26⟩,⟨110,25⟩,⟨111,24⟩,⟨113,23⟩,⟨115,22⟩,⟨116,21⟩,⟨118,20⟩,⟨119,19⟩,⟨121,18⟩,⟨123,17⟩,⟨124,16⟩,⟨126,15⟩,⟨127,14⟩,⟨129,13⟩,⟨130,12⟩,⟨132,11⟩,⟨134,10⟩,⟨135,9⟩,⟨137,8⟩,⟨138,7⟩,⟨140,6⟩,⟨142,5⟩,⟨143,4⟩,⟨145,3⟩,⟨146,2⟩,⟨148,1⟩]
def cenR2 : List Level := [⟨62,55⟩,⟨61,56⟩,⟨59,57⟩,⟨58,58⟩,⟨56,59⟩,⟨54,60⟩,⟨53,61⟩,⟨51,62⟩,⟨50,63⟩,⟨48,64⟩,⟨46,65⟩,⟨45,66⟩,⟨43,67⟩,⟨42,68⟩,⟨40,69⟩,⟨39,70⟩,⟨37,71⟩,⟨35,72⟩,⟨34,73⟩,⟨32,74⟩,⟨31,75⟩,⟨29,76⟩,⟨27,77⟩,⟨26,78⟩,⟨24,79⟩,⟨23,80⟩,⟨21,81⟩,⟨19,82⟩,⟨18,83⟩,⟨16,84⟩,⟨15,85⟩,⟨13,86⟩,⟨12,87⟩,⟨10,88⟩,⟨8,89⟩,⟨7,90⟩,⟨5,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen2 : narrow (cenBand 2) pivot cenL2 cenR2 (sz pivot) = true := by decide +kernel

def cenL3 : List Level := [⟨66,53⟩,⟨67,52⟩,⟨69,51⟩,⟨70,50⟩,⟨72,49⟩,⟨74,48⟩,⟨75,47⟩,⟨77,46⟩,⟨78,45⟩,⟨80,44⟩,⟨81,43⟩,⟨83,42⟩,⟨85,41⟩,⟨86,40⟩,⟨88,39⟩,⟨89,38⟩,⟨91,37⟩,⟨93,36⟩,⟨94,35⟩,⟨96,34⟩,⟨97,33⟩,⟨99,32⟩,⟨100,31⟩,⟨102,30⟩,⟨104,29⟩,⟨105,28⟩,⟨107,27⟩,⟨108,26⟩,⟨110,25⟩,⟨112,24⟩,⟨113,23⟩,⟨115,22⟩,⟨116,21⟩,⟨118,20⟩,⟨119,19⟩,⟨121,18⟩,⟨123,17⟩,⟨124,16⟩,⟨126,15⟩,⟨127,14⟩,⟨129,13⟩,⟨131,12⟩,⟨132,11⟩,⟨134,10⟩,⟨135,9⟩,⟨137,8⟩,⟨138,7⟩,⟨140,6⟩,⟨142,5⟩,⟨143,4⟩,⟨145,3⟩,⟨146,2⟩,⟨148,1⟩]
def cenR3 : List Level := [⟨62,55⟩,⟨61,56⟩,⟨59,57⟩,⟨58,58⟩,⟨56,59⟩,⟨54,60⟩,⟨53,61⟩,⟨51,62⟩,⟨50,63⟩,⟨48,64⟩,⟨47,65⟩,⟨45,66⟩,⟨43,67⟩,⟨42,68⟩,⟨40,69⟩,⟨39,70⟩,⟨37,71⟩,⟨35,72⟩,⟨34,73⟩,⟨32,74⟩,⟨31,75⟩,⟨29,76⟩,⟨28,77⟩,⟨26,78⟩,⟨24,79⟩,⟨23,80⟩,⟨21,81⟩,⟨20,82⟩,⟨18,83⟩,⟨16,84⟩,⟨15,85⟩,⟨13,86⟩,⟨12,87⟩,⟨10,88⟩,⟨9,89⟩,⟨7,90⟩,⟨5,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen3 : narrow (cenBand 3) pivot cenL3 cenR3 (sz pivot) = true := by decide +kernel

def cenL4 : List Level := [⟨66,53⟩,⟨67,52⟩,⟨69,51⟩,⟨70,50⟩,⟨72,49⟩,⟨74,48⟩,⟨75,47⟩,⟨77,46⟩,⟨78,45⟩,⟨80,44⟩,⟨82,43⟩,⟨83,42⟩,⟨85,41⟩,⟨86,40⟩,⟨88,39⟩,⟨89,38⟩,⟨91,37⟩,⟨93,36⟩,⟨94,35⟩,⟨96,34⟩,⟨97,33⟩,⟨99,32⟩,⟨101,31⟩,⟨102,30⟩,⟨104,29⟩,⟨105,28⟩,⟨107,27⟩,⟨108,26⟩,⟨110,25⟩,⟨112,24⟩,⟨113,23⟩,⟨115,22⟩,⟨116,21⟩,⟨118,20⟩,⟨120,19⟩,⟨121,18⟩,⟨123,17⟩,⟨124,16⟩,⟨126,15⟩,⟨128,14⟩,⟨129,13⟩,⟨131,12⟩,⟨132,11⟩,⟨134,10⟩,⟨135,9⟩,⟨137,8⟩,⟨139,7⟩,⟨140,6⟩,⟨142,5⟩,⟨143,4⟩,⟨145,3⟩,⟨147,2⟩,⟨148,1⟩]
def cenR4 : List Level := [⟨63,55⟩,⟨61,56⟩,⟨59,57⟩,⟨58,58⟩,⟨56,59⟩,⟨55,60⟩,⟨53,61⟩,⟨51,62⟩,⟨50,63⟩,⟨48,64⟩,⟨47,65⟩,⟨45,66⟩,⟨44,67⟩,⟨42,68⟩,⟨40,69⟩,⟨39,70⟩,⟨37,71⟩,⟨36,72⟩,⟨34,73⟩,⟨32,74⟩,⟨31,75⟩,⟨29,76⟩,⟨28,77⟩,⟨26,78⟩,⟨24,79⟩,⟨23,80⟩,⟨21,81⟩,⟨20,82⟩,⟨18,83⟩,⟨17,84⟩,⟨15,85⟩,⟨13,86⟩,⟨12,87⟩,⟨10,88⟩,⟨9,89⟩,⟨7,90⟩,⟨5,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen4 : narrow (cenBand 4) pivot cenL4 cenR4 (sz pivot) = true := by decide +kernel

def cenL5 : List Level := [⟨66,53⟩,⟨67,52⟩,⟨69,51⟩,⟨71,50⟩,⟨72,49⟩,⟨74,48⟩,⟨75,47⟩,⟨77,46⟩,⟨78,45⟩,⟨80,44⟩,⟨82,43⟩,⟨83,42⟩,⟨85,41⟩,⟨86,40⟩,⟨88,39⟩,⟨90,38⟩,⟨91,37⟩,⟨93,36⟩,⟨94,35⟩,⟨96,34⟩,⟨98,33⟩,⟨99,32⟩,⟨101,31⟩,⟨102,30⟩,⟨104,29⟩,⟨105,28⟩,⟨107,27⟩,⟨109,26⟩,⟨110,25⟩,⟨112,24⟩,⟨113,23⟩,⟨115,22⟩,⟨117,21⟩,⟨118,20⟩,⟨120,19⟩,⟨121,18⟩,⟨123,17⟩,⟨124,16⟩,⟨126,15⟩,⟨128,14⟩,⟨129,13⟩,⟨131,12⟩,⟨132,11⟩,⟨134,10⟩,⟨136,9⟩,⟨137,8⟩,⟨139,7⟩,⟨140,6⟩,⟨142,5⟩,⟨143,4⟩,⟨145,3⟩,⟨147,2⟩,⟨148,1⟩]
def cenR5 : List Level := [⟨63,55⟩,⟨61,56⟩,⟨59,57⟩,⟨58,58⟩,⟨56,59⟩,⟨55,60⟩,⟨53,61⟩,⟨52,62⟩,⟨50,63⟩,⟨48,64⟩,⟨47,65⟩,⟨45,66⟩,⟨44,67⟩,⟨42,68⟩,⟨40,69⟩,⟨39,70⟩,⟨37,71⟩,⟨36,72⟩,⟨34,73⟩,⟨33,74⟩,⟨31,75⟩,⟨29,76⟩,⟨28,77⟩,⟨26,78⟩,⟨25,79⟩,⟨23,80⟩,⟨21,81⟩,⟨20,82⟩,⟨18,83⟩,⟨17,84⟩,⟨15,85⟩,⟨14,86⟩,⟨12,87⟩,⟨10,88⟩,⟨9,89⟩,⟨7,90⟩,⟨6,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen5 : narrow (cenBand 5) pivot cenL5 cenR5 (sz pivot) = true := by decide +kernel

def cenL6 : List Level := [⟨66,53⟩,⟨67,52⟩,⟨69,51⟩,⟨71,50⟩,⟨72,49⟩,⟨74,48⟩,⟨75,47⟩,⟨77,46⟩,⟨79,45⟩,⟨80,44⟩,⟨82,43⟩,⟨83,42⟩,⟨85,41⟩,⟨87,40⟩,⟨88,39⟩,⟨90,38⟩,⟨91,37⟩,⟨93,36⟩,⟨94,35⟩,⟨96,34⟩,⟨98,33⟩,⟨99,32⟩,⟨101,31⟩,⟨102,30⟩,⟨104,29⟩,⟨106,28⟩,⟨107,27⟩,⟨109,26⟩,⟨110,25⟩,⟨112,24⟩,⟨113,23⟩,⟨115,22⟩,⟨117,21⟩,⟨118,20⟩,⟨120,19⟩,⟨121,18⟩,⟨123,17⟩,⟨125,16⟩,⟨126,15⟩,⟨128,14⟩,⟨129,13⟩,⟨131,12⟩,⟨132,11⟩,⟨134,10⟩,⟨136,9⟩,⟨137,8⟩,⟨139,7⟩,⟨140,6⟩,⟨142,5⟩,⟨144,4⟩,⟨145,3⟩,⟨147,2⟩,⟨148,1⟩]
def cenR6 : List Level := [⟨63,55⟩,⟨61,56⟩,⟨60,57⟩,⟨58,58⟩,⟨56,59⟩,⟨55,60⟩,⟨53,61⟩,⟨52,62⟩,⟨50,63⟩,⟨48,64⟩,⟨47,65⟩,⟨45,66⟩,⟨44,67⟩,⟨42,68⟩,⟨41,69⟩,⟨39,70⟩,⟨37,71⟩,⟨36,72⟩,⟨34,73⟩,⟨33,74⟩,⟨31,75⟩,⟨29,76⟩,⟨28,77⟩,⟨26,78⟩,⟨25,79⟩,⟨23,80⟩,⟨22,81⟩,⟨20,82⟩,⟨18,83⟩,⟨17,84⟩,⟨15,85⟩,⟨14,86⟩,⟨12,87⟩,⟨10,88⟩,⟨9,89⟩,⟨7,90⟩,⟨6,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen6 : narrow (cenBand 6) pivot cenL6 cenR6 (sz pivot) = true := by decide +kernel

def cenL7 : List Level := [⟨66,53⟩,⟨68,52⟩,⟨69,51⟩,⟨71,50⟩,⟨72,49⟩,⟨74,48⟩,⟨76,47⟩,⟨77,46⟩,⟨79,45⟩,⟨80,44⟩,⟨82,43⟩,⟨83,42⟩,⟨85,41⟩,⟨87,40⟩,⟨88,39⟩,⟨90,38⟩,⟨91,37⟩,⟨93,36⟩,⟨95,35⟩,⟨96,34⟩,⟨98,33⟩,⟨99,32⟩,⟨101,31⟩,⟨102,30⟩,⟨104,29⟩,⟨106,28⟩,⟨107,27⟩,⟨109,26⟩,⟨110,25⟩,⟨112,24⟩,⟨114,23⟩,⟨115,22⟩,⟨117,21⟩,⟨118,20⟩,⟨120,19⟩,⟨121,18⟩,⟨123,17⟩,⟨125,16⟩,⟨126,15⟩,⟨128,14⟩,⟨129,13⟩,⟨131,12⟩,⟨133,11⟩,⟨134,10⟩,⟨136,9⟩,⟨137,8⟩,⟨139,7⟩,⟨140,6⟩,⟨142,5⟩,⟨144,4⟩,⟨145,3⟩,⟨147,2⟩,⟨149,1⟩]
def cenR7 : List Level := [⟨63,55⟩,⟨61,56⟩,⟨60,57⟩,⟨58,58⟩,⟨56,59⟩,⟨55,60⟩,⟨53,61⟩,⟨52,62⟩,⟨50,63⟩,⟨49,64⟩,⟨47,65⟩,⟨45,66⟩,⟨44,67⟩,⟨42,68⟩,⟨41,69⟩,⟨39,70⟩,⟨37,71⟩,⟨36,72⟩,⟨34,73⟩,⟨33,74⟩,⟨31,75⟩,⟨30,76⟩,⟨28,77⟩,⟨26,78⟩,⟨25,79⟩,⟨23,80⟩,⟨22,81⟩,⟨20,82⟩,⟨18,83⟩,⟨17,84⟩,⟨15,85⟩,⟨14,86⟩,⟨12,87⟩,⟨11,88⟩,⟨9,89⟩,⟨7,90⟩,⟨6,91⟩,⟨4,92⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
theorem cen7 : narrow (cenBand 7) pivot cenL7 cenR7 (sz pivot) = true := by decide +kernel

lemma window {w t a b : ℕ} (ht : 0 < t) (hab : a<b)
    (lo : a*t ≤ w) (hi : w ≤ b*t) :
    ∃ i < b-a, (a+i)*t ≤ w ∧ w ≤ (a+1+i)*t := by
  by_cases eq : w=b*t
  · refine ⟨b-a-1, by omega, ?_, ?_⟩
    · rw [eq]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [show a+1+(b-a-1)=b by omega,eq]
  have low := (Nat.le_div_iff_mul_le ht).mpr lo
  have high := (Nat.div_lt_iff_lt_mul ht).mpr (show w < b*t by omega)
  refine ⟨w/t-a, by omega, ?_, ?_⟩
  · rw [Nat.add_sub_cancel' low,mul_comm]
    exact Nat.mul_div_le _ _
  rw [show a+1+(w/t-a)=w/t+1 by omega,add_mul,one_mul]
  exact (Nat.lt_div_mul_add ht).le

lemma pivotTables (i : ℕ) (h : i < 8) :
    ∃ u v, narrow (cenBand i) pivot u v (sz pivot) := by
  interval_cases i
  · exact ⟨_,_,cen0⟩
  · exact ⟨_,_,cen1⟩
  · exact ⟨_,_,cen2⟩
  · exact ⟨_,_,cen3⟩
  · exact ⟨_,_,cen4⟩
  · exact ⟨_,_,cen5⟩
  · exact ⟨_,_,cen6⟩
  · exact ⟨_,_,cen7⟩

open OMA.S_oeis_a373421
variable {n p k : ℕ}

lemma pivotSmall (hn : 0 < n) (bad : ¬ IsRepresentable n) {r : Level}
    (lo : 4*(sz pivot*sz r) ≤ radius n) (hi : radius n ≤ 8*(sz pivot*sz r))
    (K : At n p r pivot k) :
    6*k = radius n+1+excess n k ∧ excess n k < sz pivot*sz r := by
  have p0 : 0 < sz pivot/2 := by decide +kernel
  have p2 : sz pivot = 2*(sz pivot/2) := by decide +kernel
  have e : sz pivot * sz r = 2*(sz pivot/2*sz r) := by
    rw [← mul_assoc,← p2]
  rw [e] at lo hi
  obtain ⟨i,hi,hl,hh⟩ := window (Nat.mul_pos p0 (szPos r)) (show 8<16 by decide)
    (w:=radius n) (by omega) (by omega)
  have R : Region n (cenBand i) r := by
    refine ⟨hn,bad,show 0<12288 by decide,?_,?_,?_⟩
    · change 0<6*sz pivot
      exact Nat.mul_pos (by decide) (szPos _)
    · change (8+i)*(sz pivot/2)*sz r ≤ _
      rwa [mul_assoc]
    · change _ ≤ (9+i)*(sz pivot/2)*sz r
      rwa [mul_assoc]
  obtain ⟨u,v,ht⟩ := pivotTables i hi
  refine ⟨?_,narrow_lemma R K ht⟩
  simp only [narrow,Bool.and_eq_true] at ht
  exact (bound R (pathOK.start ht.1.1) K).1

lemma centralSmall (hn : 0 < n) (bad : ¬ IsRepresentable n)
    {a b : ℕ} (ha : 64 ≤ a) (hb : 54 ≤ b)
    (lo : 4*(2^a*3^b) ≤ radius n) (hi : radius n ≤ 8*(2^a*3^b))
    (K : rootAt n p a b k) :
    6*k = radius n+1+excess n k ∧ excess n k < 2^a*3^b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hb
  have eq : 2^(64+x)*3^(54+y) = sz pivot * sz ⟨x,y⟩ := scaled pivot ⟨x,y⟩
  rw [eq] at lo hi ⊢
  exact pivotSmall hn bad lo hi K

lemma canonical (b w : ℕ) (g : 4*(2^64*3^b) ≤ w) :
    ∃ a : ℕ, 64≤a ∧ 4*(2^a*3^b) ≤ w ∧ w ≤ 8*(2^a*3^b) := by
  have large : ∃ t : ℕ, w ≤ 8*(2^(64+t)*3^b) := by
    refine ⟨w, ?_⟩
    have e : w < 2^w := Nat.lt_two_pow_self
    have s := Nat.pow_le_pow_right (by decide : 0<2) (show w≤64+w by omega)
    have h := Nat.le_mul_of_pos_right (2^(64+w)) (by positivity : 0 < 3^b)
    omega
  let t := Nat.find large
  have ht : w ≤ 8*(2^(64+t)*3^b) := Nat.find_spec large
  refine ⟨64+t, by omega, ?_, ht⟩
  by_cases z : t=0
  · simpa [z] using g
  have h : ¬ w ≤ 8*(2^(64+(t-1))*3^b) := Nat.find_min large (show t-1<t by omega)
  rw [show 64+t=64+(t-1)+1 by omega, pow_succ]
  linarith

lemma equidistant {a b k' : ℕ} (p₁ : k%2=k'%2)
    (h : polygonal k ≡ polygonal k' [MOD 2^a*3^b])
    (l : 6*k=radius n+1+excess n k) (l' : 6*k'=radius n+1+excess n k')
    (e : excess n k<12*(2^a*3^b)) (e' : excess n k'<12*(2^a*3^b)) :
    k=k' := by
  have he := (sameParity h p₁).mul_left' 6
  rw [show 6*(2*(2^a*3^b))=12*(2^a*3^b:ℕ) by ring,l,l'] at he
  have t := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he
  unfold Nat.ModEq at t
  rw [Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt e'] at t
  omega

lemma adj (hn : 0 < n) (bad : ¬ IsRepresentable n)
    {a b a' k' : ℕ} (ha : 64 ≤ a) (ha' : 64 ≤ a') (hb : 54 ≤ b)
    (lo : 4*(2^a*3^b) ≤ radius n) (hi : radius n ≤ 8*(2^a*3^b))
    (lo' : 4*(2^a'*3^(b+1)) ≤ radius n) (hi' : radius n ≤ 8*(2^a'*3^(b+1)))
    (K : rootAt n p a b k) (K' : rootAt n p a' (b+1) k') : k=k' := by
  obtain ⟨l,e⟩ := centralSmall hn bad ha hb lo hi K
  obtain ⟨l',e'⟩ := centralSmall hn bad ha' (by omega) lo' hi' K'
  have three : 2^a'*3^(b+1)=3*(2^a'*3^b:ℕ) := by rw [pow_succ];ring
  rw [three] at lo' hi' e'
  have pl : a'≤a := by
    by_contra! h
    have m := Nat.mul_le_mul_right (3^b) (Nat.pow_le_pow_right (by decide : 0<2) h.le)
    omega
  have eq : polygonal k ≡ polygonal k' [MOD 2^a'*3^b] :=
    (K.2.2.of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow _ pl) _)).trans
      (K'.2.2.of_dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _)))).symm
  exact equidistant (K.2.1.trans K'.2.1.symm) eq l l' (by omega) (by omega)

lemma align {a b a' k' : ℕ}
    (K : rootAt n p a b k) (K' : rootAt n p a' b k')
    (l : 6*k=radius n+1+excess n k) (l' : 6*k'=radius n+1+excess n k')
    (e : excess n k < radius n) (e' : excess n k' < radius n) : k=k' := by
  have f : min a a' ≤ a := min_le_left _ _
  have g : min a a' ≤ a' := min_le_right _ _
  have h : polygonal k ≡ polygonal k' [MOD 2^(min a a')*3^b] :=
    (K.2.2.of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow _ f) _)).trans
      (K'.2.2.of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow _ g) _)).symm
  have q : radius n < 12*(2^(min a a')*3^b) := by
    rcases le_total a a' with t|t
    · rw [min_eq_left t];have := K.1;omega
    · rw [min_eq_right t];have := K'.1;omega
  exact equidistant (K.2.1.trans K'.2.1.symm) h l l' (e.trans q) (e'.trans q)

lemma stationary (hn : 0 < n) (bad : ¬ IsRepresentable n)
    {a b a' b' k' : ℕ} (b0 : 54 ≤ b) (bb : b ≤ b')
    (room : 4*(2^64*3^b') ≤ radius n)
    (K : rootAt n p a b k) (K' : rootAt n p a' b' k')
    (l : 6*k=radius n+1+excess n k) (l' : 6*k'=radius n+1+excess n k')
    (e : excess n k < radius n) (e' : excess n k' < radius n) : k=k' := by
  obtain ⟨f,hf⟩ := roots n p (by have := K.2.1;omega)
  induction b',bb using Nat.le_induction generalizing a' k' with
  | base => exact align K K' l l' e e'
  | succ t bt ih =>
    have prev : 4*(2^64*3^t) ≤ radius n := by
      exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_succ t)))) room
    obtain ⟨v,hv,lv,uv⟩ := canonical t _ prev
    obtain ⟨w,hw,lw,uw⟩ := canonical (t+1) _ room
    obtain ⟨xv,ev⟩ := centralSmall hn bad hv (by omega) lv uv (hf v t)
    obtain ⟨xw,ew⟩ := centralSmall hn bad hw (by omega) lw uw (hf w (t+1))
    have step₁ : k=f v t := ih prev (hf v t) xv (by omega)
    have step₂ := adj hn bad hv hw (by omega) lv uv lw uw (hf v t) (hf w (t+1))
    exact step₁.trans (step₂.trans (align (hf w (t+1)) K' xw l' (by omega) e'))

end Pen

namespace Pen

structure Gate where
  d : ℕ
  z : ℕ

structure Road where
  start : ℕ
  gates : List Gate

def route (c : Band) : Level → List Level → ℕ → Road
  | v, [], x => ⟨Nat.land (screen c v) x, []⟩
  | v, w::u, x =>
    let r := route c w u x
    let d := stride v w
    ⟨Nat.land (screen c v) (cover c d r.start), ⟨d,r.start⟩::r.gates⟩

def leftLevel (c : Band) (v : Level) : Level :=
  let w := Level.mk (Nat.sub v.a 2) (Nat.add v.b 1)
  if OK c w then w else Level.mk (Nat.sub v.a 1) (Nat.add v.b 1)

def spine (c : Band) : ℕ → Level → List Level
  | 0, _ => []
  | t+1, v =>
    if Nat.ble v.a 1 then []
    else
      let w := leftLevel c v
      w::spine c t w

def middle : Level → List Level → Level
  | v, [] => v
  | _, w::u => middle w u

structure Rail where
  d : ℕ
  l : ℕ
  h : ℕ

def smooth (c : Band) : ℕ → List Gate → List Rail
  | _, [] => []
  | b, g::gs =>
    let z := Nat.land g.z (cover c g.d b)
    ⟨g.d,b,z⟩::smooth c z gs

def padB (c : Band) := Nat.mul 8 c.d

def move (c : Band) (d t z : ℕ) :=
  if Nat.beq d t then z
  else if Nat.ble d t then sink z (dn c (Nat.sub t d))
  else rise z (dn c (Nat.sub d t))

def attempt (c : Band) (g : Rail) (j : ℕ) (u : List Rail) : List Rail :=
  let z := Nat.land g.h (hop c g.d g.l j)
  if Nat.beq z 0 then u else
  ⟨Nat.sub (Nat.add (padB c) (Nat.mul j g.d)) (Nat.mul 2 g.d),
    Nat.land g.l (hop c g.d g.h (Nat.sub 4 j)), z⟩::u

def leaf (c : Band) (g : Rail) : List Rail :=
  attempt c g 0 (attempt c g 1 (attempt c g 2 (attempt c g 3 (attempt c g 4 []))))

def joinOne (c : Band) (a b : Rail) (u : List Rail) : List Rail :=
  let z := Nat.land a.h b.l
  bif Nat.beq z 0 then u else
    let m := padB c
    let x := Nat.land a.l (move c m a.d z)
    let y := Nat.land b.h (move c b.d m z)
    ⟨Nat.sub (Nat.add a.d b.d) m,x,y⟩::u

noncomputable def joinRow (c : Band) (a : Rail) (u : List Rail) : List Rail → List Rail :=
  List.rec u fun b _ t => joinOne c a b t

noncomputable def joins (c : Band) (bs : List Rail) : List Rail → List Rail :=
  List.rec [] fun a _ t => joinRow c a t bs

structure Run where
  marks : List Rail
  tail : List Rail

noncomputable def reduce (c : Band) : ℕ → List Rail → Run
  | 0, [] => ⟨[],[]⟩
  | 0, g::gs => ⟨leaf c g,gs⟩
  | k+1, gs =>
    let a := reduce c k gs
    if a.tail.isEmpty then a else
    let b := reduce c k a.tail
    ⟨joins c b.marks a.marks,b.tail⟩

variable {n x y z k p : ℕ} {c : Band} {r : Level}

lemma hit_ne {m i : ℕ} (a : hit m i) : Nat.beq m 0 = false := by
  by_contra! h
  have b := Nat.beq_eq.mp (Bool.eq_true_of_not_eq_false h)
  simp [hit,b] at a

lemma move_keeps (R : Region n c r) {d t m : ℕ} (eq : x+d*sz r = y+t*sz r)
    (h : hit m (coord c r x)) : hit (move c d t m) (coord c r y) := by
  unfold move
  split
  · rename_i hdt
    have := Nat.beq_eq.mp hdt
    subst t
    rwa [show y=x by omega]
  split
  · rename_i hdt
    have t1 := Nat.mul_le_mul_right (sz r) (Nat.ble_eq.mp hdt)
    exact shrink h (cell R (d:=t-d) (by rw [Nat.sub_mul];omega))
  · rename_i hh
    have t1 := Nat.mul_le_mul_right (sz r) (show t ≤ d by
      by_contra! e
      exact hh (Nat.ble_eq.mpr e.le))
    exact grow h (cell R (d:=d-t) (by rw [Nat.sub_mul];omega))

structure Track (c : Band) (r : Level) (a : Rail) (x y : ℕ) : Prop where
  bound : x ≤ padB c * sz r
  src : hit a.l (coord c r x)
  dst : hit a.h (coord c r y)
  flight : x+a.d*sz r = y+padB c*sz r

def found (c : Band) (r : Level) (l : List Rail) (x y : ℕ) : Prop :=
  ∃ a ∈ l, Track c r a x y

structure Hurdle (c : Band) (r : Level) (a : Rail) (x y : ℕ) : Prop where
  bound : x ≤ padB c * sz r
  src : hit a.l (coord c r x)
  dst : hit a.h (coord c r y)
  jump : ∃ j ≤ 4, x+j*(a.d*sz r) = y+2*(a.d*sz r)

lemma try_step (R : Region n c r) {a : Rail} (H : Hurdle c r a x y) (j : ℕ) (hj : j≤4)
    (u : List Rail) (e : x+j*(a.d*sz r)=y+2*(a.d*sz r) ∨ found c r u x y) :
    found c r (attempt c a j u) x y := by
  rcases e with e|⟨b,hb,hb'⟩
  · have ez := hit_and.mpr ⟨H.dst,hop_keeps R hj e H.src⟩
    simp only [attempt,hit_ne ez,Bool.false_eq_true,if_false]
    refine ⟨_,List.mem_cons_self, H.bound, hit_and.mpr ⟨H.src,?_⟩,ez,?_⟩
    · exact hop_keeps R (show 4-j≤4 by omega) (by
        change y+(4-j)*(a.d*sz r)=x+2*(a.d*sz r)
        rw [Nat.sub_mul];have := Nat.mul_le_mul_right (a.d*sz r) hj;omega) H.dst
    · change x+(padB c+j*a.d-2*a.d)*sz r = y+padB c*sz r
      rw [Nat.sub_mul,add_mul,mul_assoc j,mul_assoc 2]
      have := H.bound
      omega
  · refine ⟨b,?_,hb'⟩
    simp only [attempt]
    split
    · exact hb
    · exact List.mem_cons_of_mem _ hb

lemma in_leaf (R : Region n c r) {a : Rail} (H : Hurdle c r a x y) :
    found c r (leaf c a) x y := by
  obtain ⟨j,hj,e⟩ := H.jump
  apply try_step R H 0 (by decide)
  by_cases h : j=0
  · exact Or.inl (h ▸ e)
  right
  apply try_step R H 1 (by decide)
  by_cases h : j=1
  · exact Or.inl (h ▸ e)
  right
  apply try_step R H 2 (by decide)
  by_cases h : j=2
  · exact Or.inl (h ▸ e)
  right
  apply try_step R H 3 (by decide)
  by_cases h : j=3
  · exact Or.inl (h ▸ e)
  right
  apply try_step R H 4 le_rfl
  exact Or.inl ((show j=4 by omega) ▸ e)

lemma join_step (R : Region n c r) {a b : Rail} (u : List Rail)
    (ha : Track c r a x y) (e : Track c r b y z ∨ found c r u x z) :
    found c r (joinOne c a b u) x z := by
  rcases e with hb|⟨v,hv,hv'⟩
  · have mid := hit_and.mpr ⟨ha.dst,hb.src⟩
    simp only [joinOne,hit_ne mid,cond_false]
    refine ⟨_,List.mem_cons_self,ha.bound,
      hit_and.mpr ⟨ha.src,move_keeps R ha.flight.symm mid⟩,
      hit_and.mpr ⟨hb.dst,move_keeps R hb.flight mid⟩,?_⟩
    change x+(a.d+b.d-padB c)*sz r=z+padB c*sz r
    rw [Nat.sub_mul,add_mul]
    have := ha.bound
    have := ha.flight
    have := hb.flight
    omega
  · refine ⟨v,?_,hv'⟩
    simp only [joinOne]
    cases Nat.beq (Nat.land a.h b.l) 0
    · exact List.mem_cons_of_mem _ hv
    · exact hv

lemma join_row_ok (R : Region n c r) {a : Rail} {u bs : List Rail}
    (ha : Track c r a x y) (e : found c r bs y z ∨ found c r u x z) :
    found c r (joinRow c a u bs) x z := by
  induction bs with
  | nil =>
    rcases e with ⟨_,he,_⟩|h
    · simp at he
    · exact h
  | cons b bs ih =>
    apply join_step R _ ha
    rcases e with ⟨v,hv,hv'⟩|h
    · rcases List.mem_cons.mp hv with rfl|t
      · exact Or.inl hv'
      · exact Or.inr (ih (Or.inl ⟨_,t,hv'⟩))
    · exact Or.inr (ih (Or.inr h))

lemma joins_ok (R : Region n c r) {as bs : List Rail}
    (h : found c r as x y) (k : found c r bs y z) : found c r (joins c bs as) x z := by
  obtain ⟨v,hv,hv'⟩ := h
  induction as with
  | nil => simp at hv
  | cons a as ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · exact join_row_ok R hv' (Or.inl k)
    · obtain ⟨w,hw,hw'⟩ := ih hv
      refine ⟨w,?_,hw'⟩
      change w ∈ joinRow c a (joins c bs as) bs
      generalize joins c bs as = u at *
      clear k
      induction bs with
      | nil => exact hw
      | cons b bs hb =>
        change w ∈ joinOne c a b (joinRow c a u bs)
        simp only [joinOne]
        cases Nat.beq (Nat.land a.h b.l) 0
        · exact List.mem_cons_of_mem _ hb
        · exact hb

inductive Across (c : Band) (r : Level) : List Rail → ℕ → ℕ → Prop
  | nil (x : ℕ) : Across c r [] x x
  | cons {x y z : ℕ} {a : Rail} {u : List Rail} :
      Hurdle c r a x y → Across c r u y z → Across c r (a::u) x z

lemma reduce_sound (R : Region n c r) (d : ℕ) {gs : List Rail}
    (hne : gs ≠ []) (h : Across c r gs x y) :
    ∃ z, found c r (reduce c d gs).marks x z ∧ Across c r (reduce c d gs).tail z y := by
  induction d generalizing gs x with
  | zero =>
    cases h with
    | nil => contradiction
    | cons h t => exact ⟨_,in_leaf R h,t⟩
  | succ d ih =>
    obtain ⟨w,hw,ht⟩ := ih hne h
    simp only [reduce]
    split
    · exact ⟨w,hw,ht⟩
    · rename_i hne'
      have hn : (reduce c d gs).tail ≠ [] := by
        intro e
        rw [e] at hne'
        contradiction
      obtain ⟨z,hz,hz'⟩ := ih hn ht
      exact ⟨z,joins_ok R hw hz,hz'⟩

lemma picks (R : Region n c r) {d : ℕ} {gs : List Rail}
    (hne : gs ≠ []) (h : Across c r gs x y) (t : (reduce c d gs).tail.isEmpty) :
    found c r (reduce c d gs).marks x y := by
  obtain ⟨z,hz,ht⟩ := reduce_sound R d hne h
  have e := List.isEmpty_iff.mp t
  rw [e] at ht
  cases ht
  exact hz

def roomy (c : Band) : Level → List Level → Bool
  | _, [] => true
  | v, w::u => Nat.ble (Nat.mul 12 (sz v)) (padB c) && roomy c w u

variable {v : Level} {u : List Level} {f : Level → ℕ}

lemma route_start (R : Region n c r)
    (F : ∀ a, At n p r a (f a)) (o : pathOK c v u)
    (h : hit z (coord c r (excess n (f (middle v u))))) :
    hit (route c v u z).start (coord c r (excess n (f v))) := by
  induction u generalizing v with
  | nil => exact hit_and.mpr ⟨inScreen R o (F v),h⟩
  | cons w u ih =>
    simp only [pathOK,Bool.and_eq_true] at o
    rw [route]
    apply hit_and.mpr
    refine ⟨inScreen R o.1.1 (F v),?_⟩
    rw [swapS]
    exact cover_step R (pathOK.start o.2) o.1.1 (swapL _ _ _ o.1.2) (F w) (F v) (ih o.2 h)

lemma smooth_across (R : Region n c r)
    (F : ∀ a, At n p r a (f a)) (o : pathOK c v u) (space : roomy c v u)
    (h : hit z (coord c r (excess n (f (middle v u)))))
    (hx : hit x (coord c r (excess n (f v)))) :
    Across c r (smooth c x (route c v u z).gates)
      (excess n (f v)) (excess n (f (middle v u))) := by
  induction u generalizing v x with
  | nil => exact Across.nil _
  | cons w u ih =>
    simp only [pathOK,Bool.and_eq_true] at o
    simp only [roomy,Bool.and_eq_true,Nat.ble_eq] at space
    have ws := pathOK.start o.2
    have hy := hit_and.mpr ⟨route_start R F o.2 h,cover_step R o.1.1 ws o.1.2 (F v) (F w) hx⟩
    simp only [route,middle,smooth]
    apply Across.cons _ (ih o.2 space.2 h hy)
    refine ⟨?_,hx,hy,step R o.1.1 ws o.1.2 (F v) (F w)⟩
    obtain ⟨a,b⟩ := bound R o.1.1 (F v)
    have := Nat.mul_le_mul_right (sz r) (show 12*sz v≤padB c from space.1)
    omega

lemma lift_marks (R : Region n c r) {d : ℕ}
    (F : ∀ a, At n p r a (f a)) (o : pathOK c v u) (space : roomy c v u)
    (ne : u≠[]) (h : hit z (coord c r (excess n (f (middle v u)))))
    (hx : hit x (coord c r (excess n (f v))))
    (t : (reduce c d (smooth c x (route c v u z).gates)).tail.isEmpty) :
    found c r (reduce c d (smooth c x (route c v u z).gates)).marks
      (excess n (f v)) (excess n (f (middle v u))) := by
  refine picks R ?_ (smooth_across R F o space h hx) t
  cases u with
  | nil => contradiction
  | cons w u => simp only [route,smooth,ne_eq,List.cons_ne_nil,not_false_eq_true]

end Pen

namespace Pen

def win (l h : ℕ) := Nat.sub (Nat.shiftLeft 1 h) (Nat.shiftLeft 1 l)
def wish (l h i j : ℕ) := win (Nat.sub l j) (Nat.sub h i)
def dmin (c : Band) (S : ℕ) := dn c (Nat.sub S (Nat.mul 2 c.h))
def dmax (c : Band) (S : ℕ) := Nat.add 1 (up c (Nat.sub S (Nat.mul 2 c.l)))

noncomputable def echoMask (m w l h : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r =>
    let a := Nat.mul i w
    let b := Nat.add a w
    bif Nat.beq (Nat.land m (win a b)) 0 then r
    else Nat.lor r (wish l h a b))

noncomputable def mirrors (c : Band) (S m : ℕ) :=
   echoMask m (Nat.div c.g 32) (dmin c S) (dmax c S) 64

variable {i j l h m n x y S w : ℕ} {c : Band} {r : Level}

lemma hit_win (a : l ≤ i) (b : i < h) : hit (win l h) i := by
  change Nat.testBit ((1 <<< h) - (1 <<< l)) i = true
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]
  have e : 2^h-2^l = ((2^(h-l)-1 : ℕ) <<< l) := by
    rw [Nat.shiftLeft_eq,Nat.sub_mul,← pow_add,Nat.sub_add_cancel (a.trans b.le),one_mul]
  rw [e,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  simp [a,show i-l<h-l by omega]

lemma hit_wish (a : i ≤ x) (b : x < j) (e : l ≤ x+y+1) (f : x+y < h) :
    hit (wish l h i j) y := by
  exact hit_win (l:=l-j) (h:=h-i) (by omega) (by omega)

lemma echo_sound (e : l ≤ x+y+1) (f : x+y < h) (q : x < i*w) (z : hit m x) :
    hit (echoMask m w l h i) y := by
  induction i with
  | zero => simp at q
  | succ i ih =>
    let a := i*w
    let b := a+w
    let g := echoMask m w l h i
    change hit (bif Nat.beq (Nat.land m (win a b)) 0 then g else Nat.lor g (wish l h a b)) y
    by_cases q' : x < i*w
    · cases Nat.beq (Nat.land m (win a b)) 0
      · exact hit_or.mpr (Or.inl (ih q'))
      · exact ih q'
    have lt : x<b := by rwa [Nat.succ_mul] at q
    have le : a≤x := Nat.le_of_not_gt q'
    rw [hit_ne (hit_and.mpr ⟨z,hit_win le lt⟩)]
    exact hit_or.mpr (Or.inr (hit_wish le lt e f))

lemma up_dn (c : Band) (hd : 0<c.d) (w : ℕ) : dn c w ≤ up c w := by
  exact Nat.div_le_div_right (show w*c.g ≤ w*c.g+c.d-1 by omega)

lemma coord_le (R : Region n c r) (e : x ≤ w*sz r) : coord c r x ≤ up c w := by
  rcases e.eq_or_lt with he | he
  · rw [he,coord,mul_right_comm w (sz r) c.g,Nat.mul_div_mul_right _ _ (szPos r)]
    exact up_dn c R.d w
  exact (lt_of_not_ge (fun q => (not_le_of_gt he) (up_le R _ _ q))).le

lemma csum (R : Region n c r) (e : x+y+2*radius n = S*sz r) :
    dmin c S ≤ coord c r x+coord c r y+1 ∧ coord c r x+coord c r y < dmax c S := by
  have a : (S-2*c.h)*sz r ≤ x+y := by
    rw [Nat.sub_mul,mul_assoc]
    have := R.hi
    omega
  have b : x+y ≤ (S-2*c.l)*sz r := by
    rw [Nat.sub_mul,mul_assoc]
    have := R.lo
    omega
  have u : dn c (S-2*c.h) ≤ coord c r (x+y) :=
    Nat.le_of_not_gt (fun z => (not_lt_of_ge a) (ls_dn R _ _ z))
  have v := coord_le R b
  change dn c (S-2*c.h) ≤ _ ∧ _ < 1+up c (S-2*c.l)
  have f : coord c r (x+y) = coord c r x+coord c r y ∨
      coord c r (x+y) = coord c r x+coord c r y+1 := by
    unfold coord
    rw [add_mul,Nat.add_div (Nat.mul_pos R.d (szPos r))]
    split <;> omega
  omega

lemma echo_start (R : Region n c r) (e : x+y+2*radius n = S*sz r)
    (q : coord c r x < 64*(c.g/32)) (z : hit m (coord c r x)) :
    hit (mirrors c S m) (coord c r y) := by
  obtain ⟨u,v⟩ := csum R e
  exact echo_sound u v q z

noncomputable def loPack (f : ℕ) : List Rail → List Rail :=
  List.rec [] fun a _ t =>
    let z := Nat.land a.h f
    bif Nat.beq z 0 then t else ⟨a.d,a.l,z⟩ :: t

noncomputable def hiPack (f d : ℕ) : List Rail → List Rail :=
  List.rec [] fun a _ t =>
    let z := Nat.land f (sink a.h d)
    bif Nat.beq z 0 then t else ⟨a.d,a.l,z⟩ :: t

noncomputable def keepL (m : ℕ) : List Rail → List Rail :=
  List.rec [] fun a _ t =>
      bif Nat.beq (Nat.land a.l m) 0 then t else a::t

noncomputable def checkRow (trial : ℕ → ℕ → ℕ → Bool) (a : Rail) (t : Bool) : List Rail → Bool :=
  List.rec t fun b _ s =>
    let p := Nat.land a.h b.h
    bif Nat.beq p 0 then s else trial a.d b.d p && s

noncomputable def checkGroup (trial : ℕ → ℕ → ℕ → Bool) (x y : List Rail) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ t => checkRow trial a t y) x

noncomputable def descend (trial : ℕ → ℕ → ℕ → Bool) (l h : ℕ) :
    ℕ → ℕ → ℕ → List Rail → List Rail → Bool
  | 0, _, _, x, y => checkGroup trial x y
  | t+1, i, j, x, y =>
    bif x.isEmpty || y.isEmpty then true else
    let m := Nat.div (Nat.add i j) 2
    let recu := fun a b => descend trial l h t a b (keepL (win a b) x) (keepL (wish l h a b) y)
    recu i m && recu m j


noncomputable def dualTest (c : Band) (f d S : ℕ) (u : List Rail)
    (trial : ℕ → ℕ → ℕ → Bool) : Bool :=
  let dd := dn c d
  let a := loPack (sink f dd) u
  let b := hiPack f dd u
  descend trial (dmin c S) (dmax c S) 5 0 (Nat.mul 2 c.g) a b

variable {a b : Rail} {u v : List Rail} {trial : ℕ → ℕ → ℕ → Bool} {z : ℕ}

lemma lo_pack (ha : a ∈ u) (g : hit (Nat.land a.h m) i) :
    ⟨a.d,a.l,Nat.land a.h m⟩ ∈ loPack m u := by
  induction u with
  | nil => simp at ha
  | cons w u ih =>
    change _ ∈ (bif Nat.beq (Nat.land w.h m) 0 then loPack m u
      else (⟨w.d,w.l,Nat.land w.h m⟩::loPack m u))
    rcases List.mem_cons.mp ha with rfl|e
    · rw [hit_ne g]
      exact List.mem_cons_self
    · cases Nat.beq (Nat.land w.h m) 0
      · exact List.mem_cons_of_mem _ (ih e)
      · exact ih e

lemma hi_pack (ha : a ∈ u) (g : hit (Nat.land m (sink a.h j)) i) :
    ⟨a.d,a.l,Nat.land m (sink a.h j)⟩ ∈ hiPack m j u := by
  induction u with
  | nil => simp at ha
  | cons w u ih =>
    change _ ∈ (bif Nat.beq (Nat.land m (sink w.h j)) 0 then hiPack m j u
      else (⟨w.d,w.l,Nat.land m (sink w.h j)⟩::hiPack m j u))
    rcases List.mem_cons.mp ha with rfl|e
    · rw [hit_ne g]
      exact List.mem_cons_self
    · cases Nat.beq (Nat.land m (sink w.h j)) 0
      · exact List.mem_cons_of_mem _ (ih e)
      · exact ih e

lemma keep_ok (ha : a ∈ u) (p : hit a.l i) (q : hit m i) : a ∈ keepL m u := by
  induction u with
  | nil => simp at ha
  | cons b u ih =>
    change _ ∈ (bif Nat.beq (Nat.land b.l m) 0 then keepL m u else b::keepL m u)
    rcases List.mem_cons.mp ha with rfl|e
    · rw [hit_ne (hit_and.mpr ⟨p,q⟩)]
      exact List.mem_cons_self
    · cases Nat.beq (Nat.land b.l m) 0
      · exact List.mem_cons_of_mem _ (ih e)
      · exact ih e

lemma row_ok {t : Bool} (k : checkRow trial a t v) :
    t = true ∧ ∀ b∈v, hit (Nat.land a.h b.h) z → trial a.d b.d (Nat.land a.h b.h) := by
  induction v with
  | nil => exact ⟨k,by simp⟩
  | cons b v ih =>
    change (bif Nat.beq (Nat.land a.h b.h) 0 then checkRow trial a t v
      else trial a.d b.d (Nat.land a.h b.h) && checkRow trial a t v) = true at k
    have e : checkRow trial a t v := by
      cases h : Nat.beq (Nat.land a.h b.h) 0 <;> rw [h] at k <;> first | exact k | exact (Bool.and_eq_true_iff.mp k).2
    obtain ⟨ht,hv⟩ := ih e
    refine ⟨ht,?_⟩
    intro w hw h
    rcases List.mem_cons.mp hw with rfl|hw
    · rw [hit_ne h] at k
      exact (Bool.and_eq_true_iff.mp k).1
    exact hv w hw h

lemma group_ok (g : checkGroup trial u v) (ha : a∈u) (hb : b∈v)
    (e : hit (Nat.land a.h b.h) z) : trial a.d b.d (Nat.land a.h b.h) := by
  induction u with
  | nil => simp at ha
  | cons w u ih =>
    obtain ⟨g',h⟩ := row_ok (z:=z)
      (show checkRow trial w (checkGroup trial u v) v from g)
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h b hb e
    exact ih g' ha

lemma descend_ok {t : ℕ} (g : descend trial l h t i j u v)
    (ha : a∈u) (hb : b∈v) (pa : hit a.l x) (pb : hit b.l y)
    (e : hit (Nat.land a.h b.h) z)
    (hx : i ≤ x) (hy : x < j) (hs : l ≤ x+y+1) (ht : x+y < h) :
    trial a.d b.d (Nat.land a.h b.h) := by
  induction t generalizing i j u v with
  | zero => exact group_ok g ha hb e
  | succ t ih =>
    have u1 : u.isEmpty = false := by cases u <;> simp_all only [List.not_mem_nil,List.isEmpty_cons]
    have v1 : v.isEmpty = false := by cases v <;> simp_all only [List.not_mem_nil,List.isEmpty_cons]
    simp only [descend,u1,v1,Bool.or_self,cond_false,Bool.and_eq_true] at g
    by_cases q : x < Nat.div (Nat.add i j) 2
    · exact ih g.1 (keep_ok ha pa (hit_win hx q)) (keep_ok hb pb (hit_wish hx q hs ht)) hx q
    · have hq := Nat.le_of_not_gt q
      exact ih g.2 (keep_ok ha pa (hit_win hq hy)) (keep_ok hb pb (hit_wish hq hy hs ht)) hq hy

lemma dual_ok (R : Region n c r) {d f x' y' : ℕ}
    (T : dualTest c f d S u trial) (ha : a ∈ u) (hb : b ∈ u)
    (ta : Track c r a x x') (tb : Track c r b y y')
    (p : hit f (coord c r x')) (q : hit f (coord c r y'))
    (e : x+y+2*radius n=S*sz r) (g : y'=x'+d*sz r) (hx : coord c r x < 2*c.g) :
    ∃ z, hit z (coord c r x') ∧ trial a.d b.d z := by
  obtain ⟨l,h⟩ := csum R e
  have hr := cell R g
  have u1 := hit_and.mpr ⟨ta.dst,shrink q hr⟩
  have v1 := hit_and.mpr ⟨p,shrink tb.dst hr⟩
  have w := hit_and.mpr ⟨u1,v1⟩
  exact ⟨_,w,descend_ok T (lo_pack ha u1) (hi_pack hb v1) ta.src tb.src w
    (Nat.zero_le _) hx l h⟩

end Pen

namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal

structure Gift where
  n : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  p : ℕ

def sq (k : ℕ) := Nat.mul k k

def divisorSum (a b : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.sub (Nat.mul 2 (Nat.pow 2 a)) 1)
    (Nat.sub (Nat.mul 3 (Nat.pow 3 b)) 1)) 2

def redeems (z : Gift) : Bool :=
  let m := Nat.mul (Nat.mul (Nat.pow 2 z.a) (Nat.pow 3 z.b)) z.p
  let h := divisorSum z.a z.b
  let q := Nat.sub z.n (polygonal z.k)
  Nat.ble 1 z.a && Nat.ble 1 z.p && Nat.ble z.p (Nat.add h 1) &&
   Nat.ble 1 q && Nat.beq (Nat.mod q m) 0 &&
   Nat.ble q (Nat.mul m (Nat.add (Nat.mul z.p h) 1))

def readGift (n z : ℕ) : Gift :=
  ⟨n,Nat.div z 16777216,Nat.mod (Nat.div z 65536) 256,Nat.mod (Nat.div z 256) 256,Nat.mod z 256⟩

def granted (n : ℕ) : List ℕ → Bool
  | [] => false
  | z::u => redeems (readGift n z) || granted n u

lemma divisorSum_eq (a b : ℕ) : divisorSum a b = sig (2^a*3^b) := by
  change (2*2^a-1)*(3*3^b-1)/2=_
  rw [← sigSmooth]
  omega

lemma extend {a b p : ℕ} (e : 1≤a) (f : 1≤p) (g : p ≤ divisorSum a b + 1) :
    IsPractical (2^a*3^b*p) ∧ p*divisorSum a b ≤ sig (2^a*3^b*p) := by
  rw [divisorSum_eq] at g ⊢
  have s := practical_smooth a b e
  refine ⟨practical_mul s f g,?_⟩
  rw [mul_comm _ p]
  exact sigma_mul_lower _ _ f s.1

lemma redeems_ok {z : Gift} (h : redeems z) : IsRepresentable z.n := by
  simp only [redeems,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,p⟩,u⟩,q⟩,t⟩ := h
  change z.p ≤ divisorSum z.a z.b + 1 at p
  let m := 2^z.a*3^z.b*z.p
  change 1 ≤ z.n-polygonal z.k at u
  change (z.n-polygonal z.k)%m=0 at q
  change z.n-polygonal z.k ≤ m*(z.p*divisorSum z.a z.b+1) at t
  obtain ⟨e,f⟩ := extend a b p
  have F : z.n-polygonal z.k ≤ m*(sig m+1) :=
    t.trans (Nat.mul_le_mul_left m (Nat.add_le_add_right f 1))
  have g : polygonal z.k < z.n := by omega
  exact fit (m:=m) e ((Nat.modEq_iff_dvd' g.le).mpr (Nat.dvd_of_mod_eq_zero q)) g (by omega)

lemma granted_ok {n : ℕ} {u : List ℕ} (h : granted n u) : IsRepresentable n := by
  induction u with
  | nil => simp [granted] at h
  | cons z u ih =>
    rw [granted,Bool.or_eq_true] at h
    rcases h with e|e
    · exact redeems_ok e
    exact ih e

def startN (c : Band) := Nat.div (sq (Nat.sub c.l 1)) 24

def keys (Q R I : ℕ) : Bool :=
  let M := Nat.mul Q R
  let J := Nat.sub (Nat.add M 1) I
  Nat.beq (Nat.mod I Q) (Nat.mod 1 Q) && Nat.beq (Nat.mod I R) 0 &&
   Nat.beq (Nat.mod J Q) 0 && Nat.beq (Nat.mod J R) (Nat.mod 1 R)

def fitsBand (c : Band) (M : ℕ) : Bool :=
  Nat.ble (sq c.h) (Nat.mul 24 (Nat.add (startN c) M)) &&
  Nat.ble (startN c) (Nat.mul 10 M)

def reconstruction (c : Band) (M I k t : ℕ) : ℕ :=
  let J := Nat.sub (Nat.add M 1) I
  let z := Nat.add (Nat.mul 10 M) (Nat.add (Nat.mul (polygonal k) I) (Nat.mul (polygonal t) J))
  Nat.add (startN c) (Nat.mod (Nat.sub z (startN c)) M)

def unitL : Level := ⟨0,0⟩
lemma sz_unit : sz unitL = 1 := rfl

variable {n Q R I t k M : ℕ} {c : Band}

lemma recover (g : Region n c unitL) (p : fitsBand c M) {z : ℕ}
    (h : z ≡ n [MOD M]) (hz : 10*M ≤ z) : startN c + (z-startN c)%M = n := by
  simp only [fitsBand,Bool.and_eq_true,Nat.ble_eq] at p
  change c.h*c.h ≤ 24*(startN c+M) ∧ startN c ≤ 10*M at p
  have a : c.l ≤ radius n := by simpa [sz_unit] using g.lo
  have b : radius n ≤ c.h := by simpa [sz_unit] using g.hi
  have l : startN c ≤ n := by
    change (c.l-1)*(c.l-1)/24≤n
    rw [← pow_two]
    have := (Nat.pow_le_pow_left (Nat.sub_le_sub_right a 1) 2).trans (le_rad n)
    omega
  have u : n < startN c+M := by
    have e := (rad_le n).trans (Nat.pow_le_pow_left b 2)
    rw [pow_two] at e
    omega
  have hz' : z-startN c ≡ n-startN c [MOD M] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (startN c))
    rwa [Nat.add_sub_of_le (p.2.trans hz),Nat.add_sub_of_le l]
  unfold Nat.ModEq at hz'
  rw [hz',Nat.mod_eq_of_lt (by omega)]
  omega

lemma crt (g : Region n c unitL) (co : Nat.Coprime Q R) (p : fitsBand c (Q*R))
    (h : keys Q R I) (q : polygonal k ≡ n [MOD Q]) (r : polygonal t ≡ n [MOD R]) :
    reconstruction c (Q*R) I k t = n := by
  let J := Q*R+1-I
  simp only [keys,Bool.and_eq_true,Nat.beq_eq] at h
  have iQ : I ≡ 1 [MOD Q] := h.1.1.1
  have iR : I ≡ 0 [MOD R] := by unfold Nat.ModEq;rw [Nat.zero_mod];exact h.1.1.2
  have jQ : J ≡ 0 [MOD Q] := by unfold Nat.ModEq;rw [Nat.zero_mod];exact h.1.2
  have jR : J ≡ 1 [MOD R] := h.2
  let z := polygonal k*I + polygonal t*J
  have hz : z ≡ n [MOD Q*R] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    constructor
    · simpa only [mul_one,mul_zero,add_zero] using
        (q.mul iQ).add (jQ.mul_left (polygonal t))
    · simpa only [mul_one,mul_zero,zero_add] using
        (iR.mul_left (polygonal k)).add (r.mul jR)
  have f : 10*(Q*R)+z ≡ n [MOD Q*R] :=
    ((Nat.modEq_mul_modulus_add_iff (b:=10)).mpr hz.symm).symm
  exact recover g p f (Nat.le_add_right _ _)

def newton (r h : ℕ) := Nat.div (Nat.add h (Nat.div r h)) 2
def estimate (c : Band) (n : ℕ) :=
  newton (Nat.mul 24 n) (newton (Nat.mul 24 n) c.h)

lemma newton_upper {h : ℕ} (e : radius n-1 ≤ h) :
    radius n-1 ≤ newton (24*n) h := by
  let w := radius n-1
  change w≤(h+24*n/h)/2
  have hw : w^2≤24*n := le_rad n
  by_cases z : h=0
  · have : w=0 := by unfold w;omega
    rw [this]; exact Nat.zero_le _
  suffices 2*w-h≤24*n/h by omega
  apply (Nat.le_div_iff_mul_le (by omega : 0<h)).mpr
  rw [Nat.sub_mul]
  have h1 : 2*w*h ≤ 24*n+h*h := by
    zify at hw ⊢
    nlinarith [sq_nonneg ((w:ℤ)-h)]
  omega

lemma estimate_ok (g : Region n c unitL) :
    24*n/(estimate c n+1)+1 ≤ radius n ∧ radius n ≤ estimate c n+1 := by
  have h : radius n ≤ c.h := by simpa [sz_unit] using g.hi
  have w : radius n-1 ≤ estimate c n :=
    newton_upper (newton_upper (by omega))
  refine ⟨?_,by omega⟩
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (by omega : 0<estimate c n+1)]
  have l := rad_le n
  have b := Nat.mul_le_mul_left (radius n) (show radius n≤estimate c n+1 by omega)
  rw [pow_two] at l
  omega

def accept (c : Band) (gifts : List ℕ) (N a q : ℕ) : Bool :=
    let r := Nat.mul 24 N
    bif Nat.ble (sq c.h) r then true else
    let i := Nat.mod N 5
    bif Nat.beq i 0 || Nat.beq i 2 || Nat.ble N 98000 then true else
    let w := Nat.add (estimate c N) 1
    let v := Nat.div r w
    let g1 := dn c (Nat.sub a w)
    let g2 := up c (Nat.sub a v)
    let f := Nat.land q (win g1 g2)
    Nat.beq f 0 || granted N gifts

def trial (c : Band) (M I d S : ℕ) (gifts : List ℕ) (x y z : ℕ) : Bool :=
  let a := Nat.div (Nat.sub (Nat.add (Nat.add S x) y) (Nat.add d (Nat.mul 2 (padB c)))) 2
  let lo := dn c (Nat.sub a c.h)
  let hi := up c (Nat.add 1 (Nat.sub a c.l))
  let q := Nat.land z (win lo hi)
  bif Nat.beq q 0 then true else
    let m := Nat.sub (Nat.add a (padB c)) x
    let k := Nat.div (Nat.add m 1) 6
    let t := Nat.div (Nat.add a 1) 6
    let N := reconstruction c M I k t
    accept c gifts N a q

variable {S d x y z e a : ℕ} {gifts : List ℕ}

def relevant (n : ℕ) : Prop :=
  98000 < n ∧ (n%5=1 ∨ n%5=3 ∨ n%5=4)

lemma hit_aux (g : Region n c unitL) {l h : ℕ}
    (low : l ≤ e) (high : e < h) :
    hit (win (dn c l) (up c h)) (coord c unitL e) := by
  apply hit_win
  · by_contra! p
    have := ls_dn g _ _ p
    rw [sz_unit,mul_one] at this
    omega
  · by_contra! p
    have := up_le g _ _ p
    rw [sz_unit,mul_one] at this
    omega

lemma no_accept (g : Region n c unitL) (rel : relevant n)
    (ha : a=radius n+e) (hz : hit z (coord c unitL e)) :
    ¬ accept c gifts n a z := by
  have hh : radius n ≤ c.h := by simpa [sz_unit] using g.hi
  have rad := (rad_le n).trans (Nat.pow_le_pow_left hh 2)
  rw [pow_two] at rad
  have s : Nat.ble (sq c.h) (Nat.mul 24 n) = false := by
    exact Bool.eq_false_iff.mpr (fun k => by
      have k' : c.h*c.h≤24*n := Nat.ble_eq.mp k
      omega)
  have f : (Nat.beq (Nat.mod n 5) 0 || Nat.beq (Nat.mod n 5) 2 || Nat.ble n 98000) = false := by
    simp only [Bool.eq_false_iff,ne_eq,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq]
    change ¬ ((n%5=0 ∨ n%5=2) ∨ n≤98000)
    unfold relevant at rel
    omega
  obtain ⟨hl,hu⟩ := estimate_ok g
  have z' := hit_and.mpr ⟨hz,hit_aux g
    (l:=a-(estimate c n+1)) (h:=a-24*n/(estimate c n+1)) (by omega) (by omega)⟩
  simp only [accept,s,f,cond_false,Bool.or_eq_true]
  rintro (d'|w)
  · have := hit_ne z'
    exact Bool.false_ne_true (this.symm.trans d')
  · exact g.bad (granted_ok w)

lemma no_trial (g : Region n c unitL) (rel : relevant n)
    (co : Nat.Coprime Q R) (p : fitsBand c (Q*R))
    (h : keys Q R I) (q : polygonal k ≡ n [MOD Q]) (r : polygonal t ≡ n [MOD R])
    (hk : 0<k) (jump : 6*k+x=6*t+padB c) (link : 6*t=radius n+e+1)
    (sum : S+x+y=2*(radius n+e)+(d+2*padB c))
    (hz : hit z (coord c unitL e)) :
    ¬ trial c (Q*R) I d S gifts x y z := by
  let a := radius n+e
  have eq : Nat.div (Nat.sub (Nat.add (Nat.add S x) y) (Nat.add d (Nat.mul 2 (padB c)))) 2 = a := by
    change (S+x+y-(d+2*padB c))/2=a
    unfold a
    omega
  have jt : Nat.div (Nat.add a 1) 6 = t := by
    change (a+1)/6=t
    unfold a
    omega
  have jk : Nat.div (Nat.add (Nat.sub (Nat.add a (padB c)) x) 1) 6 = k := by
    change (a+padB c-x+1)/6=k
    unfold a
    omega
  have hl : c.l ≤ radius n := by simpa [sz_unit] using g.lo
  have hu : radius n ≤ c.h := by simpa [sz_unit] using g.hi
  have z' := hit_and.mpr ⟨hz,hit_aux g
    (l:=a-c.h) (h:=1+(a-c.l)) (by unfold a;omega) (by unfold a;omega)⟩
  simp only [trial,eq,jk,jt,crt g co p h q r]
  change ¬ (bif Nat.beq (Nat.land z (win (dn c (a-c.h)) (up c (1+(a-c.l))))) 0 then true
    else accept c gifts n a (Nat.land z (win (dn c (a-c.h)) (up c (1+(a-c.l))))))
  rw [hit_ne z']
  exact no_accept g rel rfl z'

end Pen

namespace Pen
open OMA.S_oeis_a373421

def s₁ (Q : ℕ) := Nat.mul (if Nat.beq (Nat.mod Q 3) 1 then 16 else 20) Q
def s₂ (Q l : ℕ) := if Nat.beq (Nat.mod Q 3) 2 && Nat.ble l (Nat.mul 4 Q) then Nat.mul 8 Q else 0
def choiceS (Q l S : ℕ) : Prop := S=s₁ Q ∨ (S=s₂ Q l ∧ s₂ Q l≠0)

variable {n k t p q A B x y l : ℕ}

lemma tipSum (K : rootAt n p A 0 k) (T : rootAt n q A 0 t) (pq : p≠q)
    (ek : 6*k=x+1+radius n) (et : 6*t=y+1+radius n)
    (hl : 3*2^A≤l) (hh : l≤radius n) :
    choiceS (2^A) l (x+y+2*radius n) := by
  let Q := 2^A
  have P : 0<Q := by unfold Q; positivity
  have rk : polygonal k ≡ n [MOD 2^A] := by simpa using K.2.2
  have rt : polygonal t ≡ n [MOD 2^A] := by simpa using T.2.2
  have kn : k<2*Q := by simpa [Q] using K.1
  have tn : t<2*Q := by simpa [Q] using T.1
  have kn' := K.2.1
  have tn' := T.2.1
  obtain ⟨j,hj⟩ := binarySum (rk.trans rt.symm) (by omega)
  have f : 3*((t:ℤ)+k)-1=2*(Q:ℤ)*j := by simpa [Q] using hj
  have hp : (0:ℤ)<2*Q := by omega
  have ja : 2≤j := by
    by_contra! e
    have := mul_le_mul_of_nonneg_left (show j≤1 by omega) hp.le
    omega
  have jb : j<6 := by
    by_contra! e
    have := mul_le_mul_of_nonneg_left e hp.le
    omega
  clear hj
  change choiceS Q l _
  unfold choiceS s₁ s₂
  simp only [Nat.beq_eq,Bool.and_eq_true,Nat.ble_eq]
  change x+y+2*radius n=(if Q%3=1 then 16 else 20)*Q ∨
    (x+y+2*radius n=(if Q%3=2 ∧ l ≤ 4*Q then 8*Q else 0) ∧
     (if Q%3=2 ∧ l ≤ 4*Q then 8*Q else 0)≠0)
  interval_cases j <;> split_ifs <;> omega

lemma tipGap (K : rootAt n p 1 B k) (T : rootAt n q 1 B t) (pq : p≠q)
    (ek : 6*k=x+1+radius n) (et : 6*t=y+1+radius n) (ord : k≤t) :
    y=x+6*3^B ∨ y=x+18*3^B := by
  have rk := K.2.2.of_dvd (dvd_mul_left (3^B) (2^1))
  have rt := T.2.2.of_dvd (dvd_mul_left (3^B) (2^1))
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' ord).mp (sameThree (rk.trans rt.symm))
  have ht := T.1
  have han := T.2.1
  have hbn := K.2.1
  have tj : j < 4 := by
    by_contra! lo
    have := Nat.mul_le_mul_left (3^B) lo
    omega
  interval_cases j <;> omega

def endMask (c : Band) (R f : ℕ) :=
  let d := dn c (Nat.mul 6 R)
  let d' := dn c (Nat.mul 18 R)
  Nat.lor (Nat.lor (sink f d) (rise f d)) (Nat.lor (sink f d') (rise f d'))

noncomputable def startMask (c : Band) (Q m : ℕ) :=
  let x := mirrors c (s₁ Q) m
  let u := s₂ Q c.l
  let y := bif Nat.beq u 0 then 0 else mirrors c u m
  Nat.land m (Nat.lor x y)

section
variable {c : Band} {r : Level} {m R S Q : ℕ}

lemma end_hit (g : Region n c r)
    (hx : hit m (coord c r x)) (hy : hit m (coord c r y))
    (e : y=x+6*R*sz r ∨ y=x+18*R*sz r) :
    hit (endMask c R m) (coord c r x) ∧ hit (endMask c R m) (coord c r y) := by
  simp only [endMask,hit_or]
  rcases e with e|e
  · have a := cell g e
    exact ⟨.inl (.inl (shrink hy a)),.inl (.inr (grow hx a))⟩
  · have a := cell g e
    exact ⟨.inr (.inl (shrink hy a)),.inr (.inr (grow hx a))⟩

lemma start_hit (g : Region n c r)
    (hx : hit m (coord c r x)) (hy : hit m (coord c r y))
    (e : x+y+2*radius n=S*sz r) (s : choiceS Q c.l S)
    (qy : coord c r y<64*(c.g/32)) :
    hit (startMask c Q m) (coord c r x) := by
  have t := echo_start g (x:=y) (y:=x) (by rw [add_comm y x];exact e) qy hy
  unfold startMask
  apply hit_and.mpr
  refine ⟨hx, hit_or.mpr ?_⟩
  rcases s with rfl|⟨rfl,z⟩
  · exact Or.inl t
  · have h : Nat.beq (s₂ Q c.l) 0 = false :=
      Bool.eq_false_iff.mpr (fun k => z (Nat.beq_eq.mp k))
    exact Or.inr (by rw [h];exact t)

end

structure Tile where
  A : ℕ
  c : Band
  u : List Level
  I : ℕ
  gifts : List ℕ

def Tile.Q (a : Tile) := Nat.pow 2 a.A
def Tile.v (a : Tile) : Level := ⟨a.A,0⟩
def Tile.w (a : Tile) := middle a.v a.u
def Tile.R (a : Tile) := Nat.pow 3 a.w.b
def Tile.M (a : Tile) := Nat.mul a.Q a.R
def Tile.rev (a : Tile) := (a.v::a.u).reverse.drop 1
def Tile.f (a : Tile) := back a.c a.w a.rev
def Tile.last (a : Tile) := endMask a.c a.R a.f
def Tile.road (a : Tile) := route a.c a.v a.u a.last
noncomputable def Tile.first (a : Tile) := startMask a.c a.Q a.road.start
noncomputable def Tile.run (a : Tile) := reduce a.c 7 (smooth a.c a.first a.road.gates)

def Tile.shape (a : Tile) : Bool :=
  !a.u.isEmpty && Nat.beq a.w.a 1 && pathOK a.c a.v a.u && pathOK a.c a.w a.rev &&
  roomy a.c a.v a.u && Nat.ble (Nat.mul 3 a.Q) a.c.l &&
  Nat.ble (up a.c (Nat.mul 12 a.Q)) (Nat.mul 2 a.c.g) &&
  Nat.ble (Nat.mul 2 a.c.g) (Nat.mul 64 (Nat.div a.c.g 32)) &&
  keys a.Q a.R a.I && fitsBand a.c a.M

noncomputable def Tile.pair (a : Tile) (d S : ℕ) :=
  dualTest a.c a.f d S a.run.marks (trial a.c a.M a.I d S a.gifts)

noncomputable def Tile.gap (a : Tile) (d : ℕ) :=
  a.pair d (s₁ a.Q) && (Nat.beq (s₂ a.Q a.c.l) 0 || a.pair d (s₂ a.Q a.c.l))

noncomputable def Tile.good (a : Tile) :=
  a.shape && a.run.tail.isEmpty && a.gap (Nat.mul 6 a.R) && a.gap (Nat.mul 18 a.R)

end Pen

namespace Pen
open OMA.S_oeis_a373421

structure Law (a : Tile) : Prop where
  ne : a.u≠[]
  last : a.w.a = 1
  prow : pathOK a.c a.v a.u
  bur : pathOK a.c a.w a.rev
  space : roomy a.c a.v a.u
  lo : 3*a.Q ≤ a.c.l
  cap : up a.c (12*a.Q) ≤ 2*a.c.g
  grid : 2*a.c.g ≤ 64*(a.c.g/32)
  ks : keys a.Q a.R a.I
  fit : fitsBand a.c a.M
  left : a.run.tail.isEmpty
  dp : ∀ d S, (d=6*a.R ∨ d=18*a.R) → choiceS a.Q a.c.l S → a.pair d S

variable {a : Tile} {n p q k t d S : ℕ}

lemma decode (h : a.good) : Law a := by
  simp only [Tile.good,Tile.shape,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ne,w⟩,s⟩,b⟩,r⟩,l⟩,f⟩,g⟩,k⟩,h⟩,tail⟩,u⟩,v⟩ := h
  refine ⟨?_,w,s,b,r,l,f,g,k,h,tail,?_⟩
  · intro e;rw [e] at ne;contradiction
  intro d S hd hS
  have t : a.gap d := by rcases hd with rfl|rfl;exact u;exact v
  simp only [Tile.gap,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at t
  rcases hS with rfl|⟨rfl,z⟩
  · exact t.1
  · exact t.2.resolve_left z

lemma at_first (K : At n p unitL a.v k) : rootAt n p a.A 0 k := K
lemma at_last (g : Law a) (K : At n p unitL a.w k) : rootAt n p 1 a.w.b k := by
  change rootAt n p a.w.a a.w.b k at K
  rwa [g.last] at K

lemma first_lim (h : Law a) (r : Region n a.c unitL) (K : At n p unitL a.v k) :
    6*k=excess n k+1+radius n ∧ coord a.c unitL (excess n k) < 2*a.c.g := by
  obtain ⟨e,lt⟩ := bound r (pathOK.start h.prow) K
  have s : sz a.v=a.Q := by
    change 2^a.A*3^0=2^a.A
    simp
  rw [sz_unit,mul_one,s] at lt
  refine ⟨by omega,lt_of_lt_of_le ?_ h.cap⟩
  by_contra! p
  have := up_le r _ _ p
  rw [sz_unit,mul_one] at this
  omega

lemma last_eq (h : Law a) (r : Region n a.c unitL) (K : At n p unitL a.w k) :
    6*k=excess n k+1+radius n := by
  have := (bound r (pathOK.start h.bur) K).1
  omega

lemma clash (h : Law a) (r : Region n a.c unitL) (rel : relevant n)
    {f f' : Level → ℕ} (F : ∀ w, At n p unitL w (f w)) (F' : ∀ w, At n q unitL w (f' w))
    (pq : p≠q) (ord : f a.w≤f' a.w) : False := by
  obtain ⟨ux,qx⟩ := first_lim h r (F a.v)
  obtain ⟨uy,qy⟩ := first_lim h r (F' a.v)
  have ex := last_eq h r (F a.w)
  have ey := last_eq h r (F' a.w)
  let x := excess n (f a.v)
  let y := excess n (f' a.v)
  let x' := excess n (f a.w)
  let y' := excess n (f' a.w)
  let S := x+y+2*radius n
  let d := y'-x'
  have cu : choiceS a.Q a.c.l S :=
    tipSum (at_first (a:=a) (F a.v)) (at_first (a:=a) (F' a.v)) pq ux uy h.lo
      (by simpa [sz_unit] using r.lo)
  have e : y'=x'+6*a.R ∨ y'=x'+18*a.R :=
    tipGap (at_last h (F a.w)) (at_last h (F' a.w)) pq ex ey ord
  have cd : d=6*a.R ∨ d=18*a.R := by unfold d;omega
  have d0 : y'=x'+d*sz unitL := by rw [sz_unit,mul_one];unfold d;omega
  have s0 : x+y+2*radius n=S*sz unitL := by rw [sz_unit,mul_one]
  have s1 : y+x+2*radius n=S*sz unitL := by rwa [add_comm y x]
  have mx := inBack r h.bur (F a.w)
  have my := inBack r h.bur (F' a.w)
  obtain ⟨Lx,Ly⟩ := end_hit (R:=a.R) r mx my (by simpa only [sz_unit,mul_one] using e)
  have sx := route_start r F h.prow Lx
  have sy := route_start r F' h.prow Ly
  have ix := start_hit r sx sy s0 cu (qy.trans_le h.grid)
  have iy := start_hit r sy sx s1 cu (qx.trans_le h.grid)
  obtain ⟨b,hb,bt⟩ := lift_marks r F h.prow h.space h.ne Lx ix h.left
  obtain ⟨c,hc,ct⟩ := lift_marks r F' h.prow h.space h.ne Ly iy h.left
  obtain ⟨z,hz,hz'⟩ := dual_ok r (h.dp d S cd cu) hb hc bt ct mx my s0 d0 qx
  have pk : polygonal (f a.v) ≡ n [MOD a.Q] := by
    change _ ≡ _ [MOD 2^a.A]
    simpa using (at_first (a:=a) (F a.v)).2.2
  have pt : polygonal (f a.w) ≡ n [MOD a.R] :=
    (at_last h (F a.w)).2.2.of_dvd (dvd_mul_left _ _)
  have bx : x+b.d=x'+padB a.c := by
    have H := bt.flight
    rw [sz_unit,mul_one,mul_one] at H
    exact H
  have cy : y+c.d=y'+padB a.c := by
    have H := ct.flight
    rw [sz_unit,mul_one,mul_one] at H
    exact H
  change 6*f a.v=x+1+radius n at ux
  change 6*f a.w=x'+1+radius n at ex
  have co : Nat.Coprime a.Q a.R := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  apply no_trial r rel co h.fit h.ks pk pt (by omega) (x:=b.d) (y:=c.d) (d:=d) (S:=S)
    (by omega) (e:=x') (by omega) (by unfold S;rw [sz_unit,mul_one] at d0;omega) hz hz'

lemma finiteTile (h : Tile.good a) (r : Region n a.c unitL) (rel : relevant n) : False := by
  obtain ⟨f,hf⟩ := roots n 0 (by decide)
  obtain ⟨g,hg⟩ := roots n 1 (by decide)
  let F : Level → ℕ := fun w => f w.a w.b
  let G : Level → ℕ := fun w => g w.a w.b
  have u : ∀ w, At n 0 unitL w (F w) := fun w => hf _ _
  have v : ∀ w, At n 1 unitL w (G w) := fun w => hg _ _
  rcases le_total (F a.w) (G a.w) with q|q
  · exact clash (decode h) r rel u v (by decide) q
  exact clash (decode h) r rel v u (by decide) q

end Pen

namespace Pen
open OMA.S_oeis_a373421

def edge (A : ℕ) := Nat.div (Nat.mul 69 (Nat.pow 2 A)) 20

def readUpper (A w : ℕ) :=
  if Nat.ble w 32 then
    Nat.add (edge A) (Nat.div (Nat.mul (Nat.sub (edge (A+1)) (edge A)) w) 32)
  else w

def invStep (Q R : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
      let y := invStep Q R t
      Nat.mod (Nat.mul y (Nat.sub (Nat.add 2 Q) (Nat.mod (Nat.mul R y) Q))) Q

def pack (A l h : ℕ) (gifts : List ℕ) : Tile :=
  let Q := Nat.pow 2 A
  let c := Band.mk l h (if Nat.ble A 64 then 4096 else 8192) (Nat.mul 6 Q)
  let v := Level.mk A 0
  let u := spine c A v
  let R := Nat.pow 3 (middle v u).b
  ⟨A,c,u,Nat.mul R (invStep Q R 8),gifts⟩

noncomputable def spans (A : ℕ) : ℕ → List (List ℕ) → Bool
  | l, [] => Nat.ble (edge (A+1)) l
  | _, []::_ => false
  | l, (h::ws)::ts =>
    let u := readUpper A h
    (pack A l u ws).good && spans A u ts

def Done (a b : ℕ) : Prop := ∀ n : ℕ, relevant n → ¬ IsRepresentable n →
  edge a ≤ radius n → radius n < edge b → False

lemma rows {A n l : ℕ} (u : List (List ℕ)) (h : spans A l u)
    (r : relevant n) (bad : ¬ IsRepresentable n) (hl : l ≤ radius n)
    (hu : radius n < edge (A+1)) : False := by
  induction u generalizing l with
  | nil =>
    have := Nat.ble_eq.mp h
    omega
  | cons w u ih =>
    cases w with
    | nil => simp [spans] at h
    | cons j ws =>
      simp only [spans,Bool.and_eq_true] at h
      by_cases q : readUpper A j ≤ radius n
      · exact ih h.2 q
      apply finiteTile h.1 _ r
      have hh := r.1
      refine ⟨by omega,bad,?_,?_,?_,?_⟩
      · change 0<(if Nat.ble A 64 then 4096 else 8192)
        split <;> decide
      · change 0<6*2^A
        positivity
      · simpa only [pack,sz_unit,mul_one] using hl
      · simpa only [pack,sz_unit,mul_one] using (Nat.lt_of_not_ge q).le

lemma sheet (A : ℕ) (u : List (List ℕ)) (h : spans A (edge A) u) : Done A (A+1) :=
  fun _ r b e f => rows u h r b e f

lemma Done.glue {a b d : ℕ} (x : Done a b) (y : Done b d) : Done a d := by
  intro n r bad e f
  rcases lt_or_ge (radius n) (edge b) with h|h
  · exact x n r bad e h
  exact y n r bad h f


end Pen

namespace Pen
open OMA.S_oeis_a373421 PracticalPentagonal

/- Uniform certificates.  A pulse records the sum and (signed) difference of
the two central roots, and their two normalized square excesses. -/
structure Tone where
  S : ℕ
  dp : ℕ
  dm : ℕ
  e : ℕ
  f : ℕ

def Tone.flip (z : Tone) : Tone := ⟨z.S,z.dm,z.dp,z.f,z.e⟩

structure Pulse (z : Tone) (n V U k t : ℕ) : Prop where
  pk : 0 < k
  pt : 0 < t
  total : 6*k+6*t = z.S*V+2
  diff : 6*t+z.dm*U = 6*k+z.dp*U
  one : 24*polygonal k = 24*n+z.e*V*U
  two : 24*polygonal t = 24*n+z.f*V*U

structure Wing where
  x : ℕ
  y : ℕ

structure Sector where
  low : Wing
  high : Wing

def Within (g : Sector) (V U : ℕ) :=
  g.low.x*U ≥ g.low.y*V ∧ g.high.x*U ≤ g.high.y*V

def checkLine (w : Wing) (a b c d : ℕ) :=
  Nat.blt (a*w.x+b*w.y) (c*w.x+d*w.y)

def line (g : Sector) (a b c d : ℕ) :=
  checkLine g.low a b c d && checkLine g.high a b c d

variable {z : Tone} {n V U k t a b c d p e f : ℕ} {g : Sector}

lemma Pulse.flip (h : Pulse z n V U k t) : Pulse z.flip n V U t k :=
  ⟨h.pt,h.pk,by rw [add_comm];exact h.total,h.diff.symm,h.two,h.one⟩

lemma line_ok (hv : 0<V) (s : Within g V U) (l : line g a b c d) :
    a*V+b*U < c*V+d*U := by
  obtain ⟨hl,hh⟩ := s
  simp only [line,checkLine,Bool.and_eq_true,Nat.blt_eq] at l
  obtain ⟨l,r⟩ := l
  zify at *
  rcases le_total (b:ℤ) d with p|p
  · have u := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr p)
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg g.low.x),
      mul_lt_mul_of_pos_right l hv,u]
  · have u := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr p)
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg g.high.x),
      mul_lt_mul_of_pos_right r hv,u]

structure Leap where
  a : ℕ
  b : ℕ
  p : ℕ
  j : ℕ

def Leap.m (l : Leap) := 2^l.a*3^l.b
def Leap.w (l : Leap) := l.m*l.j
def Leap.h (l : Leap) := divisorSum l.a l.b

def powerCheck (l : Leap) (z : Tone) : Bool :=
  Nat.ble 1 l.a && Nat.ble 1 l.p && Nat.ble l.p l.h &&
  Nat.beq (Nat.gcd l.p 24) 1 &&
  Nat.beq (z.e%(24*l.m)) 0 && Nat.beq (z.f%l.p) 0 &&
  Nat.beq (z.S%l.p) ((12*l.w)%l.p)

def swing (l : Leap) (z : Tone) (g : Sector) : Bool :=
  let w := 12*l.w
  powerCheck l z &&
  line g (24*l.w) z.dp z.S z.dm &&
  line g (w*w) (z.e+w*z.dp) (w*z.S) (w*z.dm) &&
  line g (w*z.S) (w*z.dm) (w*w+24*l.m*l.p*l.p*l.h) (z.e+w*z.dp)

lemma square_neg {x y : ℕ} (h : x+y ≡ 0 [MOD p]) :
    x^2 ≡ y^2 [MOD p] := by
  have g : (x+y)*x ≡ (x+y)*y [MOD p] := by
    refine (h.mul_right x).trans ?_
    simpa only [zero_mul] using (h.mul_right y).symm
  rw [add_mul,add_mul,mul_comm y x,add_comm (x*y),← pow_two,← pow_two] at g
  exact Nat.ModEq.add_right_cancel' _ g

lemma score_mod (h : 24*polygonal k = 24*n+e*V*U)
    (q : p ∣ e) (cp : Nat.Coprime p 24) : polygonal k ≡ n [MOD p] := by
  apply Nat.ModEq.cancel_left_of_coprime cp
  rw [h]
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left q V) U)).add_left (24*n)

lemma first_mod (h : 24*polygonal k = 24*n+e*V*U)
    (q : 24*f ∣ e) : polygonal k ≡ n [MOD f*V] := by
  obtain ⟨j,rfl⟩ := q
  apply Nat.ModEq.mul_left_cancel' (by decide : 24≠0)
  rw [h,show 24*f*j*V*U=24*(f*V)*(j*U) by ring]
  exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ (j*U))).add_left (24*n)).trans
    (by rw [add_zero])

lemma turn_mod (h : Pulse z n V U k t) (cp : Nat.Coprime p 24)
    (q : p∣z.f) (m : z.S ≡ 12*f [MOD p])
    {u : ℕ} (e1 : 0<u) (e2 : k=u+2*f*V) : polygonal u ≡ n [MOD p] := by
  have ht := h.total
  have pt := h.pt
  rw [e2] at ht
  have hs : (6*u-1)+(6*t-1) ≡ 0 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (12*f*V)
    rw [zero_add,show 6*u-1+(6*t-1)+12*f*V=z.S*V by
      rw [mul_add] at ht
      rw [show 12*f*V=6*(2*f*V) by ring];omega]
    exact m.mul_right _
  have g := square_neg hs
  rw [← squareP u e1,← squareP t pt] at g
  exact (Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' _ g)).trans
    (score_mod h.two q cp)

variable {l : Leap}

lemma scaled_practice (hv : ∃ v, V=2^v) (ha : 1≤l.a) (hp : 1≤l.p) (hi : l.p≤l.h) :
    IsPractical (l.m*V*l.p) ∧ l.p*l.h*V ≤ sig (l.m*V*l.p) := by
  obtain ⟨v,rfl⟩ := hv
  have E : l.m*2^v=2^(l.a+v)*3^l.b := by unfold Leap.m;rw [pow_add];ring
  have D : l.h*2^v ≤ divisorSum (l.a+v) l.b := by
    rw [divisorSum_eq,← E,mul_comm l.m,mul_comm l.h,Leap.h,divisorSum_eq]
    exact sigma_mul_lower _ _ (by positivity) (by positivity)
  have he : l.p≤divisorSum (l.a+v) l.b + 1 := by
    have H := Nat.le_mul_of_pos_right l.h (by positivity : 0<2^v)
    omega
  rw [E,mul_assoc l.p]
  obtain ⟨x,y⟩ := extend (by omega : 1≤l.a+v) hp he
  exact ⟨x,le_trans (Nat.mul_le_mul_left _ D) y⟩

lemma leap_mod (h : Pulse z n V U k t) (hv : ∃ v, V=2^v)
    (cp : Nat.Coprime l.p 24) (q : 24*l.m ∣ z.e) (r : l.p∣z.f)
    (m : z.S ≡ 12*l.w [MOD l.p])
    {u : ℕ} (e1 : 0<u) (e2 : k=u+2*l.w*V) : polygonal u ≡ n [MOD l.m*V*l.p] := by
  have cp1 : Nat.Coprime l.p 2 := cp.of_dvd_right (by decide)
  have cp2 : Nat.Coprime l.p 3 := cp.of_dvd_right (by decide)
  have co : Nat.Coprime (l.m*V) l.p := by
    obtain ⟨v,rfl⟩ := hv
    exact ((cp1.pow_right _ |>.mul_right (cp2.pow_right _)).mul_right (cp1.pow_right _)).symm
  have r1 : u ≡ k [MOD 2*(l.m*V)] := by
    apply (Nat.modEq_iff_dvd' (show u≤k by omega)).mpr
    rw [e2,Nat.add_sub_cancel_left]
    exact ⟨l.j,by unfold Leap.w;ring⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    ⟨(shiftP r1).trans (first_mod h.one q),turn_mod h cp r m e1 e2⟩

lemma jump_equation (h : Pulse z n V U k t)
    {w u : ℕ} (hu : k=u+2*w*V) :
    24*polygonal u + (12*w*z.S*V + 12*w*z.dm*U)*V =
      24*n + (12*w*(12*w)*V+(z.e+12*w*z.dp)*U)*V := by
  have av : 12*k+z.dp*U = z.S*V+z.dm*U+2 := by linarith only [h.total,h.diff]
  have eq := h.one
  subst k
  linarith only [twiceP (u+2*w*V), twiceP u, eq,
    congrArg (fun x : ℕ => x*(12*w*V)) av]

lemma swing_ok (h : Pulse z n V U k t) (hv : ∃ v, V=2^v)
    (s : Within g V U) (tst : swing l z g) : IsRepresentable n := by
  have pv : 0<V := by obtain ⟨v,rfl⟩ := hv;positivity
  simp only [swing,powerCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at tst
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hp⟩,hs⟩,cop⟩,q⟩,r⟩,m⟩,lo⟩,mi⟩,hi⟩ := tst
  have low := line_ok pv s lo
  have cut : 2*l.w*V < k := by linarith only [h.total,h.diff,low]
  let u := k-2*l.w*V
  have pos : 0<u := by unfold u;omega
  have eq : k=u+2*l.w*V := by unfold u;omega
  have P := leap_mod h hv cop (Nat.dvd_of_mod_eq_zero q) (Nat.dvd_of_mod_eq_zero r) m pos eq
  have M := jump_equation h eq
  obtain ⟨x,y⟩ := scaled_practice hv ha hp hs
  apply fit x P
  · linarith only [M,Nat.mul_lt_mul_of_pos_right (line_ok pv s mi) pv]
  · linarith only [M,Nat.mul_lt_mul_of_pos_right (line_ok pv s hi) pv,
      Nat.mul_le_mul_left (l.m*V*l.p) (y.trans (Nat.le_succ _))]

end Pen

namespace Pen
open OMA.S_oeis_a373421

def unpack (j : ℕ) : Leap :=
  ⟨j/2%512,j/1024%512,j/524288%2^96,j/524288/2^96⟩

def takeOff (z : Tone) (g : Sector) (j : ℕ) : Bool :=
  if Nat.beq (j%2) 0 then swing (unpack j) z g else swing (unpack j) z.flip g

variable {z : Tone} {n V U k t i j x y a b : ℕ} {g : Sector}

lemma takeOff_ok (h : Pulse z n V U k t) (hv : ∃ v, V=2^v)
    (s : Within g V U) (tst : takeOff z g j) : IsRepresentable n := by
  unfold takeOff at tst
  split at tst
  · exact swing_ok h hv s tst
  · exact swing_ok h.flip hv s tst

def binary := 2^180
def ternary := 3^112

def wing (i : ℕ) : Wing := ⟨10000000000*ternary,i*binary⟩
def arc (a b : ℕ) : Sector := ⟨wing a,wing b⟩

def Tone.zoom (z : Tone) (x y : ℕ) : Tone :=
  ⟨z.S*x,z.dp*y,z.dm*y,z.e*x*y,z.f*x*y⟩

def Sector.zoom (g : Sector) (x y : ℕ) : Sector :=
  ⟨⟨g.low.x*y,g.low.y*x⟩,⟨g.high.x*y,g.high.y*x⟩⟩

lemma Pulse.zoom (h : Pulse z n (x*V) (y*U) k t) : Pulse (z.zoom x y) n V U k t := by
  refine ⟨h.pk,h.pt,?_,?_,?_,?_⟩
  · simpa only [Tone.zoom,mul_assoc] using h.total
  · simpa only [Tone.zoom,mul_assoc] using h.diff
  · dsimp only [Tone.zoom];rw [h.one];ring
  · dsimp only [Tone.zoom];rw [h.two];ring

lemma Within.zoom (h : Within g (x*V) (y*U)) : Within (g.zoom x y) V U := by
  simpa only [Within,Sector.zoom,mul_assoc] using h

/-- Linear interpolation between successive rational slopes. -/
def fan (z : Tone) (x y b : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => false
  | a, (m,j)::w => takeOff z ((arc a m).zoom x y) j && (Nat.beq m b || fan z x y b m w)

lemma fan_ok (h : Pulse z n V U k t) (hv : ∃ v, V=2^v)
    (s : Within ((arc a b).zoom x y) V U)
    {w : List (ℕ × ℕ)} (tst : fan z x y b a w) : IsRepresentable n := by
  induction w generalizing a with
  | nil => simp only [fan,Bool.false_eq_true] at tst
  | cons v w ih =>
    obtain ⟨m,j⟩ := v
    rw [fan,Bool.and_eq_true,Bool.or_eq_true] at tst
    by_cases q : (wing m).x*y*U ≤ (wing m).y*x*V
    · exact takeOff_ok h hv (g:= (arc a m).zoom x y) ⟨s.1,q⟩ tst.1
    rcases tst.2 with e|e
    · have eq := Nat.beq_eq.mp e
      subst m;exact (q s.2).elim
    exact ih ⟨(not_le.mp q).le,s.2⟩ e

def largeGift (n z : ℕ) : Gift :=
  ⟨n,z/134217728,z/262144%512,z/512%512,z%512⟩

noncomputable def purchase (n : ℕ) : List ℕ → Bool :=
  List.rec false (fun j _ r => redeems (largeGift n j) || r)

lemma purchase_ok {w : List ℕ} (h : purchase n w) : IsRepresentable n := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    change (redeems (largeGift n j) || purchase n w) = true at h
    rcases Bool.or_eq_true_iff.mp h with e|e
    · exact redeems_ok e
    · exact ih e

noncomputable def point (z : Tone) (g : Sector) (w : List ℕ) (V U : ℕ) : Bool :=
  bif Nat.blt (g.low.x*U) (g.low.y*V) || Nat.blt (g.high.y*V) (g.high.x*U) then true else
  let c := (z.S*V+z.dm*U-z.dp*U)/2
  let q := c*c-1-z.e*V*U
  !(Nat.beq (q%24) 0) || purchase (q/24) w

lemma point_ok (h : Pulse z n V U k t) (s : Within g V U)
    {w : List ℕ} (q : point z g w V U) : IsRepresentable n := by
  have lf : Nat.blt (g.low.x*U) (g.low.y*V) = false :=
    Bool.eq_false_iff.mpr (fun x => (Nat.not_lt.mpr s.1) (Nat.blt_eq.mp x))
  have hf : Nat.blt (g.high.y*V) (g.high.x*U) = false :=
    Bool.eq_false_iff.mpr (fun x => (Nat.not_lt.mpr s.2) (Nat.blt_eq.mp x))
  have e : (z.S*V+z.dm*U-z.dp*U)/2=6*k-1 := by
    have := h.total;have := h.diff; omega
  have r : (6*k-1)*(6*k-1)-1-z.e*V*U = 24*n := by
    rw [← pow_two,← squareP k h.pk,h.one]
    omega
  simp only [point,lf,hf,Bool.or_self,Bool.cond_false,e,r,Nat.mul_mod_right,Nat.beq_refl,
    Bool.not_true,Bool.false_or,Nat.mul_div_cancel_left _ (by decide : 0<24)] at q
  exact purchase_ok q

noncomputable def allTo (f : ℕ → Bool) : ℕ → Bool :=
  Nat.rec true (fun i r => f i && r)

lemma allTo_ok {f : ℕ → Bool} (h : allTo f j) (p : i<j) : f i := by
  induction j with
  | zero => omega
  | succ j ih =>
    change (f j && allTo f j) = true at h
    rcases (Nat.le_of_lt_succ p).eq_or_lt with e|e
    · rw [e];exact (Bool.and_eq_true_iff.mp h).1
    exact ih (Bool.and_eq_true_iff.mp h).2 e

noncomputable def grid (z : Tone) (g : Sector) (w : List ℕ) : Bool :=
  allTo (fun i => allTo (fun j => point z g w (2^i) (3^j)) 184) 286

def border (g : Sector) (A B C D : ℕ) : Bool :=
  Nat.blt (g.low.x*3^B) (g.low.y*2^C) &&
  Nat.blt (g.high.y*2^A) (g.high.x*3^D)

lemma border_ok {A B C D : ℕ} (ac : A≤C) (bd : B≤D) (s : Within g (2^x) (3^y)) (q : border g A B C D) :
    (x<C ∧ y<D) ∨ (A≤x ∧ B≤y) := by
  simp only [border,Bool.and_eq_true,Nat.blt_eq] at q
  have m : C ≤ x → B ≤ y := by
    intro h
    by_contra! p
    have u := Nat.mul_le_mul_left g.low.y (Nat.pow_le_pow_right (by decide : 0<2) h)
    have v := Nat.mul_le_mul_left g.low.x (Nat.pow_le_pow_right (by decide : 0<3) p.le)
    exact (not_lt.mpr (u.trans (s.1.trans v))) q.1
  have r : D ≤ y → A ≤ x := by
    intro h
    by_contra! p
    have u := Nat.mul_le_mul_left g.high.x (Nat.pow_le_pow_right (by decide : 0<3) h)
    have v := Nat.mul_le_mul_left g.high.y (Nat.pow_le_pow_right (by decide : 0<2) p.le)
    exact (not_lt.mpr (u.trans (s.2.trans v))) q.2
  omega

lemma handle (h : Pulse z n (2^x) (3^y) k t)
    (s : Within (arc a b) (2^x) (3^y))
    (w : List ℕ) (u : List (ℕ × ℕ)) (q : border (arc a b) 280 175 286 184)
    (d₀ : grid z (arc a b) w) (d₁ : fan (z.zoom (2^280) (3^175)) (2^280) (3^175) b a u) :
    IsRepresentable n := by
  rcases border_ok (by decide : 280≤286) (by decide : 175≤184) s q with ⟨l,r⟩|⟨l,r⟩
  · unfold grid at d₀
    have H := allTo_ok d₀ l
    have J := allTo_ok H r
    exact point_ok h s J
  have ex : 2^x = (2^280 : ℕ)*2^(x-280) := by rw [← pow_add,Nat.add_sub_of_le l]
  have ey : 3^y = (3^175 : ℕ)*3^(y-175) := by rw [← pow_add,Nat.add_sub_of_le r]
  rw [ex,ey] at h s
  exact fan_ok h.zoom ⟨_,rfl⟩ s.zoom d₁

end Pen

namespace Pen
open OMA.S_oeis_a373421

def model1 : Tone := ⟨10*binary,0,10*ternary/81,24*binary*ternary/18,24*binary*ternary/243⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
lemma model1_ok {n x y k t : ℕ} (h : Pulse model1 n (2^x) (3^y) k t)
    (s : Within (arc 9000000000 10500000000) (2^x) (3^y)) :
    IsRepresentable n := by
  apply handle h s
    [126331120167831172748366243800629297805238482954801264472942081,
     4112302688239364316032424749768610785795173569426738106742865921,
     1056333711229300671590584812522427238454295354045994795183993782273,
     271292396273426659751956742615085452225947224262052878656957162717185,
     9630950677701010549678814706741003916336763531035961902873576592637959,
     2096926740776087738099643149384206995468525271982805613691627105254375429,
     14969238348234520472383163069430716905426192291275132200230212712585041409,
     1128299099926787436036728432616128267515722733318835103248039576992533970945,
     289856860033095915087200246678978989861450934619949089802950165043570972819457,
     74449342748269268807540120756626408675245936581056501708818086351195381363376129,
     333834099008422468842314832425935505589307537485176721291181437369561987927062872069,
     111526312420004806270830801480496630383836946597105892583714308018304445216595015368715,
     2337820551656859425397431829285358135935833875346487257989679682218069935607150449086465,
     79532354728357488860241559361818784228748551532872221722396504273324000436529727956320257,
     20429756686172049756434107006143711071488776735723665347636926615151355310115197919965216769,
     5246899863458190161442712471285688895370909697369193839563984643125586880591842451119201320961,
     158589152085838978777785908404974185984109904721583902548196376465573181235828887603598990245893,
     47725562483405382213721973786959538934139266414912849067087033784769319843563824191898635969495047,
     259672151685954135517185051698886737812465487581971436288751197128820203114165247047979217495621633,
     21821330204221676823563964409764768787644447663344675786446149439366924909602846676328180629206466561,
     5605882006795778454972363660399815644726573609943281673957454504521676235589138537034741720086020882433,
     1439873812046871377190942368536861269976774431120351963981527733432178776782406243939312657747626599645185,
     13503324924218738186719042620499903650704387183827623400523118880159143044163336240965104592120860096777420807,
     2853090358992724454154212061300220802462999967585828829901488500735965647485793767029639298513212843304284323845,
     43169691569318015960779130306458011457354142492255451521606415349212008526191910240895761695380155112024928008705,
     1538163396612188851779414869308719614449172860597047319215574791197859215536127746456677681015635372145563214282753,
     395116458733142233889048959962929990455567197229917948847856666521712888668173364803488737374862058070142089966649345,
     101477044331386930619141590831545235461673886105707936841317999983498305365347074185363874769435521746569713581445349377,
     3522441713299462929703775980861950367175705203122566022661174058022764116367640291408645698635058962899154585579513709075,
     454081203381425393936276514088699053645883440101233880924497231417126248213144833167361778990040597061576187627006283743237,
     4443714891154658955044292660929257741363446936838722399357859698275050021455507918683308421864399336519123047979186981038593,
     108418698522044863487281746226312089992861078929299572691609609637010556082203522967825941856288137940849337267901659588742873089,
     27847606491839009876347772016071341540959978928981696808945144914626485003036836626995023341051093124429142528704196881441028833281,
     215772751146350464188225445989209821870164460377151845726515223822642888866589133801177463356899667369951809594192512507862654774411269,
     66818128280247049173194150406494743123532449135251068454614359581019041238492160079516988141103189739288381304846131977678497402215989255,
     795281139763818780536649743914160171683028714430616834239488778641921458654493747588309974098449703443952821799041050840243966814775288833,
     29748218837851598024162368995324816672349532011842221092593018673776877563380190862003622465722879949815544047890324079603251037602443952129,
     7641646067105058060756473203169748749463738360732361720954703965738135176578316647427125817233662306087625019642580340064708407124245666856961,
     1962604190020351762430387477920538430428885754612767609028370773245017453649825093922614436451908574819599520670486309348330454607834235436531713,
     34365704795083371327819799861934592555283330586234610699730612367884371897481001156701571789657689012620719832655733597455825503184296637592764421]
    [(9041290131,41538374868278621028243970634410504),
     (9083581240,41538374868278621028243970634518712),
     (9126104889,41538374868278621028243970634314546),
     (9164142753,41538374868278621028243970634422754),
     (9207005684,41538374868278621028243970634530962),
     (9250105087,41538374868278621028243970634326796),
     (9288657587,41538374868278621028243970634435004),
     (9332099996,41538374868278621028243970634543212),
     (9385499412,41538374868278621028243970634339046),
     (9439238324,41538374868278621028243970634501358),
     (9493247744,41538374868278621028243970634297192),
     (9542763340,41538374868278621028243970634459504),
     (9587388080,41538374868278621028243970634567712),
     (9642240890,41538374868278621028243970634363546),
     (9697444210,41538374868278621028243970634525858),
     (9752923461,41538374868278621028243970634321692),
     (9793655075,41538374868278621028243970634484004),
     (9829171936,41538374868278621028243970634538108),
     (9885400883,41538374868278621028243970634333942),
     (9926685166,41538374868278621028243970634496254),
     (9962680806,41538374868278621028243970634550358),
     (10019669476,41538374868278621028243970634346192),
     (10077025017,41538374868278621028243970634508504),
     (10134664266,41538374868278621028243970634304338),
     (10176988376,41538374868278621028243970634466650),
     (10213884592,41538374868278621028243970634520754),
     (10272302416,41538374868278621028243970634316588),
     (10315200672,41538374868278621028243970634478900),
     (10352594013,41538374868278621028243970634533004),
     (10411800816,41538374868278621028243970634328838),
     (10455280958,41538374868278621028243970634491150),
     (10500000000,41538374868278621028243970634545254)]
  · decide +kernel
  · decide +kernel
  · decide +kernel

def model2 : Tone := ⟨10*binary,10*ternary/27,0,24*binary*ternary/81,24*binary*ternary/6⟩

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 10000 in
lemma model2_ok {n x y k t : ℕ} (h : Pulse model2 n (2^x) (3^y) k t)
    (s : Within (arc 3300000000 4000000000) (2^x) (3^y)) :
    IsRepresentable n := by
  apply handle h s
    [4112302688239364316032424749768610785795173569426738106742865921,
     109515640284907857776293538422776913603211134901198903399274571777,
     18576274377218210408462877402943603472283367253732476511161051774981,
     9630950677701010549678814706741003916336763531035961902873576592637959,
     17085947102504243423808877416042361934815522976605592694640069476352001,
     4391145685930604029949962081990564165845143861017065758709837703841841153,
     1128299099926787436036728432616128267515722733318835103248039576992533970945,
     29604985835797397942817219989838931973034491707271535493957317948890284365825,
     289856860033095915087200246678978989861450934619949089802950165043570972819457,
     8816107731117334712674201634079729332769580075430327176999930136721957536923653,
     2728994097463914391992590654458726294319575880635481695144234782196862184788590599,
     4686590969647677220121733976599246369421771601025929345881679912840324709743329281,
     333834099008422468842314832425935505589307537485176721291181437369561987927062872069,
     1204609042079944100744667306284204747421446980579711804424960618108234726601932931073,
     309556460958049401762256158619532250814312475552655177659447804418038209036026587643905,
     79532354728357488860241559361818784228748551532872221722396504273324000436529727956320257,
     2115671818589760933061493050018166722959786666261789531306456222981114405638161049863934465,
     466336798893930518437131431848060504642535941209856148216943815180169738024886137869687062539,
     158589152085838978777785908404974185984109904721583902548196376465573181235828887603598990245893,
     330436962870698112970830103390592920451486454028407052335152268246876351551192130857339282784257,
     84924153888741613297100928820614775918017068127342328052327258000939096166131075656716506239336449,
     21821330204221676823563964409764768787644447663344675786446149439366924909602846676328180629206466561,
     571889975992188602549192342766979511746912935723578745160022480657565790928462197344768815957737308673,
     5605882006795778454972363660399815644726573609943281673957454504521676235589138537034741720086020882433,
     199769254206348953465247424981494626010648862305132837392283030604947877532312976525371175032213818310663,
     25266112624746016132128533604869697583485113272721517719792731055559105610433090605713161965440123121696773,
     90636794461242437754210361704728777539090992376841323013477739561621354990372077934290781675642988186566657,
     13503324924218738186719042620499903650704387183827623400523118880159143044163336240965104592120860096777420807,
     23296868286417738706046586550843317165160939194897781422241539989720602484597494511575496904639662483735052289,
     5986803565077482046503328507943047472263536204475447907676105232221239388573083537139812008936792577007795568641,
     1538163396612188851779414869308719614449172860597047319215574791197859215536127746456677681015635372145563214282753,
     40871315667247212993973561547147617668594482388149375487338200645825957814492991005228441367474267309279405002832897,
     11994610316912074357444687186523643000971365657007768078652883131513562194470672171406765112220821516940403704983191557,
     3522441713299462929703775980861950367175705203122566022661174058022764116367640291408645698635058962899154585579513709075,
     6390546927197447795810859443853030661412043171308309562558374287780404002331183829485141731084179630871715386606808727553,
     1642420899082659312156777376152390862366556291445998972146481142957380623463061498645383812900500428458271482240480439435265,
     422024885395148164284429966416833708935791207830806165833462742641489558931049404159434825830065067323409798867970860035342337,
     11047351149586347645588401746952540299237276998780636548285923886784792990052578066352861272277890940040092394287817576219536385,
     108418698522044863487281746226312089992861078929299572691609609637010556082203522967825941856288137940849337267901659588742873089,
     1912429311344111707341979059112236714477205576486112778244763076407135524224361650622873196318552152383805142673680451024437379077,
     990007043525435051441373730582797728118356363794386357992634192395537380442165029120281718363897058945833272348045391087361331298311,
     1752878687971718705447283761243832819927951036912702702560309774133293954763896987142014864984921232917100271904038766371725656195073,
     215772751146350464188225445989209821870164460377151845726515223822642888866589133801177463356899667369951809594192512507862654774411269,
     450556040489218503697495187061793195415922668868055336887934891232484990240632626738115038387374730307943680606226889793787505376231425,
     115784386782775356116585470124378452450467433660894203386207760295726059792123176966188943434318010366356922907900774428647663654959579137,
     29748218837851598024162368995324816672349532011842221092593018673776877563380190862003622465722879949815544047890324079603251037602443952129,
     789563546110928233717355988343825062305806031186752506978512874712601921120918043804208427696927139253526282646237523811555994218540010186241,
     280795986603314024196443514299352863200632917603913326508657011349739556247383487842877644810860983932379494714415956065730809112468759841865735,
     34365704795083371327819799861934592555283330586234610699730612367884371897481001156701571789657689012620719832655733597455825503184296637592764421,
     123591122488067247467869950440574394732922300506764503288227587090425534039011822246368300184551685553909522621600115997733023098869305825557741569]
    [(3308895055,41538374868278621028243970634496255),
     (3320893602,41538374868278621028243970634550359),
     (3339889825,41538374868278621028243970634346193),
     (3359008339,41538374868278621028243970634508505),
     (3378221422,41538374868278621028243970634304339),
     (3392329458,41538374868278621028243970634466651),
     (3404628197,41538374868278621028243970634520755),
     (3424100805,41538374868278621028243970634316589),
     (3438400224,41538374868278621028243970634478901),
     (3450864671,41538374868278621028243970634533005),
     (3470600272,41538374868278621028243970634328839),
     (3485093652,41538374868278621028243970634491151),
     (3497726010,41538374868278621028243970634545255),
     (3517728117,41538374868278621028243970634341089),
     (3537860341,41538374868278621028243970634503401),
     (3558090664,41538374868278621028243970634299235),
     (3576642149,41538374868278621028243970634461547),
     (3597076545,41538374868278621028243970634569755),
     (3617677600,41538374868278621028243970634419693),
     (3638344763,41538374868278621028243970634527901),
     (3662966523,41538374868278621028243970634377839),
     (3687738545,41538374868278621028243970634540151),
     (3712693034,41538374868278621028243970634390089),
     (3737799390,41538374868278621028243970634552401),
     (3763091057,41538374868278621028243970634402339),
     (3788536207,41538374868278621028243970634564651),
     (3810230360,41538374868278621028243970634414589),
     (3831989221,41538374868278621028243970634522797),
     (3857915174,41538374868278621028243970634372735),
     (3883997613,41538374868278621028243970634535047),
     (3910273730,41538374868278621028243970634384985),
     (3936707973,41538374868278621028243970634547297),
     (3963338931,41538374868278621028243970634397235),
     (3990129664,41538374868278621028243970634559547),
     (4000000000,41538374868278621028243970634409485)]
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Pen

namespace Pen
open OMA.S_oeis_a373421

variable {X Y S H D E B U V p d m : ℕ}

/-- The binary-end congruence after factoring out both scales. -/
lemma dyadic (hv : 0<V) (cu : Nat.Coprime p U)
    (pin : (X+H*V)^2 ≡ B [MOD p*V])
    (score : X^2=B+E*V*U) (total : 2*X+d*U=S*V+m*U)
    (even : p∣H*(S+H)) :
    E+H*m ≡ H*d [MOD p] := by
  have F : (X+H*V)^2+H*d*U*V =
      B+((E+H*m)*U*V+H*(S+H)*V*V) := by
    linarith only [score,congrArg (fun a : ℕ => a*(H*V)) total]
  have z := pin.add_right (H*d*U*V)
  rw [F] at z
  have c := Nat.ModEq.add_left_cancel' B z
  have l : H*(S+H)*V*V ≡ 0 [MOD p*V] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left even V) V)
  have f : (E+H*m)*U*V ≡ H*d*U*V [MOD p*V] := by
    have q := (l.add_left ((E+H*m)*U*V)).symm.trans c
    rwa [add_zero] at q
  exact Nat.ModEq.cancel_right_of_coprime cu (Nat.ModEq.mul_right_cancel' hv.ne' f)

/-- The ternary-end congruence, in the opposite direction. -/
lemma triadic (hu : 0<U) (cv : Nat.Coprime p V)
    (pin : X ≡ Y+m*U [MOD p*U]) (tip : Y^2 ≡ B [MOD p*U])
    (score : X^2=B+E*V*U) (total : 2*X+d*U=S*V+m*U)
    (odd : p∣m*d) :
    E ≡ m*S [MOD p] := by
  have z : X^2+(m*U)^2 ≡ B+2*X*(m*U) [MOD p*U] := by
    calc
      _ ≡ (Y+m*U)^2+(m*U)^2 [MOD p*U] := (pin.pow 2).add_right _
      _ = Y^2+2*(Y+m*U)*(m*U) := by ring
      _ ≡ B+2*X*(m*U) [MOD p*U] := tip.add ((pin.symm.mul_left 2).mul_right _)
  have h : m*d*U*U ≡ 0 [MOD p*U] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left odd U) U)
  have F : B+2*X*(m*U)+m*d*U*U = B+m*S*V*U+(m*U)^2 := by
    linarith only [congrArg (fun a : ℕ => a*(m*U)) total]
  have k := z.add h.symm
  rw [F,add_zero,score] at k
  exact Nat.ModEq.cancel_right_of_coprime cv
    (Nat.ModEq.mul_right_cancel' hu.ne' (Nat.ModEq.add_left_cancel' B
      (Nat.ModEq.add_right_cancel' _ k)))

def dyMod := 8*binary
def trMod := 3*ternary
def area := dyMod*trMod
def projectL : ℕ := 647812617682839208072449611964668874998112435648231227268662503589378558514903202434192275651452352143032321
def projectR : ℕ := area+1-projectL

lemma coprime_proj : Nat.Coprime dyMod trMod := by decide +kernel
lemma validProj : keys dyMod trMod projectL := by decide +kernel
lemma dual_area : area = 24*binary*ternary := by rfl

structure Crest where
  S : ℕ
  H : ℕ
  k : ℕ
  h : ℕ

structure Dip where
  K : ℕ
  T : ℕ
  d : ℕ
  m : ℕ
  r : ℕ
  s : ℕ
  t : ℕ

def Crest.proj (a : Crest) := (a.H*projectL)%area
def Crest.pr (a : Crest) := (a.S*projectR)%area
def Dip.adjust (b : Dip) := 3*dyMod+b.d-b.m
def commonE (a : Crest) (b : Dip) := (a.proj*b.adjust+a.pr*b.m)%area
def commonF (a : Crest) (b : Dip) (e : ℕ) := e+a.S*b.d-a.S*b.m
def sound (a : Crest) (b : Dip) (e f : ℕ) : Tone := ⟨a.S,b.d,b.m,e,f⟩

variable {a : Crest} {b : Dip} {e f k t n : ℕ}

lemma blended (lo : e+a.H*b.m ≡ a.H*b.d [MOD dyMod])
    (hi : e ≡ b.m*a.S [MOD trMod])
    (ok : b.m≤3*dyMod) (hh : e<area) : commonE a b=e := by
  have tag := validProj
  simp only [keys,Bool.and_eq_true,Nat.beq_eq] at tag
  have iq : projectL ≡ 1 [MOD dyMod] := tag.1.1.1
  have ir : projectL ≡ 0 [MOD trMod] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero tag.1.1.2)
  have jq : projectR ≡ 0 [MOD dyMod] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero tag.1.2)
  have jr : projectR ≡ 1 [MOD trMod] := tag.2
  have aux1 : a.proj ≡ a.H*projectL [MOD area] := Nat.mod_mod _ _
  have aux2 : a.pr ≡ a.S*projectR [MOD area] := Nat.mod_mod _ _
  have D : e ≡ a.H*b.adjust [MOD dyMod] := by
    apply Nat.ModEq.add_right_cancel' (a.H*b.m)
    rw [← mul_add,Dip.adjust,Nat.sub_add_cancel (ok.trans (Nat.le_add_right _ _))]
    apply lo.trans
    exact (Nat.modEq_mul_modulus_add_iff (b:=3)).mpr (Nat.ModEq.refl b.d) |>.mul_left a.H
  have R : a.H*projectL*b.adjust+a.S*projectR*b.m ≡ e [MOD area] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul coprime_proj).mp
    constructor
    · apply Nat.ModEq.trans _ D.symm
      simpa only [mul_one,mul_zero,zero_mul,add_zero] using
        ((iq.mul_left a.H).mul_right b.adjust).add ((jq.mul_left a.S).mul_right b.m)
    · apply Nat.ModEq.trans _ hi.symm
      rw [mul_comm b.m a.S]
      simpa only [mul_one,mul_zero,zero_mul,zero_add] using
        ((ir.mul_left a.H).mul_right b.adjust).add ((jr.mul_left a.S).mul_right b.m)
  have G := ((aux1.mul_right b.adjust).add (aux2.mul_right b.m)).trans R
  exact Eq.trans G (Nat.mod_eq_of_lt hh)

def height (n k : ℕ) := radius n+excess n k
def lifted (n k : ℕ) := 6*k=radius n+1+excess n k

lemma lift_pos (e : lifted n k) : 0<k := by unfold lifted at e;omega

lemma height_eq (e : lifted n k) : height n k = 6*k-1 := by
  unfold height
  unfold lifted at e
  omega

lemma height_sq (l : lifted n k) : (height n k)^2 = 24*polygonal k+1 := by
  rw [height_eq l,← squareP k (lift_pos l)]

lemma overscore (l : lifted n k) {M : ℕ} (h : excess n k < M) (t : ℕ) :
    24*polygonal k ≤ 24*n+M*(height n k + height n t) := by
  have g : radius n-1+(excess n k+1)=height n k := by
    unfold height radius;omega
  have r : (height n k)^2=(radius n-1)^2+(excess n k+1)*(height n k+(radius n-1)) := by
    rw [← g];ring
  have Z := Nat.mul_le_mul (Nat.succ_le_of_lt h)
    (show height n k+(radius n-1)≤height n k+height n t by unfold height;omega)
  change (excess n k+1)*(height n k+(radius n-1)) ≤ M*(height n k+height n t) at Z
  rw [height_sq l] at r
  have z := le_rad n
  omega

lemma hasScore (l : lifted n k) (v : polygonal k ≡ n [MOD V])
    (u : polygonal k ≡ n [MOD U]) (co : Nat.Coprime V U) :
    ∃ e, 24*polygonal k = 24*n+e*V*U := by
  have x := (rad_le n).trans (Nat.pow_le_pow_left (Nat.le_add_right (radius n)
    (excess n k)) 2)
  change 24*n+1≤(height n k)^2 at x
  rw [height_sq l] at x
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show n ≤ polygonal k by omega)).mp
    ((Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨v,u⟩).symm
  have q : polygonal k=n+V*U*j := by omega
  exact ⟨24*j,by rw [q];ring⟩

lemma Pulse.balance (h : Pulse (sound a b e f) n V U k t) (l : lifted n k) :
    2*height n k+b.d*U=a.S*V+b.m*U := by
  have r := h.total
  have q := h.diff
  simp only [sound] at r q
  rw [height_eq l];have := h.pk;omega

lemma scoreDiff (h : Pulse (sound a b e f) n V U k t) (l : lifted n k)
    (r : lifted n t) (hv : 0<V) (hu : 0<U) : f+a.S*b.m=e+a.S*b.d := by
  have d : height n t+b.m*U=height n k+b.d*U := by
    have q := h.diff
    simp only [sound] at q
    rw [height_eq r,height_eq l]
    have := h.pk;have := h.pt;omega
  have g : height n k+height n t=a.S*V := by
    have q := h.total
    simp only [sound] at q
    rw [height_eq r,height_eq l]
    have := h.pk;have := h.pt;omega
  have u := h.one;have v := h.two
  simp only [sound] at u v
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hv hu)
  have p := congrArg (fun x : ℕ => x*(height n k+height n t)) d
  have q := congrArg (fun x : ℕ => x*(b.d*U)) g
  have w := congrArg (fun x : ℕ => x*(b.m*U)) g
  linarith only [p,q,w,height_sq l,height_sq r,u,v]

end Pen

namespace Pen
open OMA.S_oeis_a373421

def crestOK (a : Crest) :=
  Nat.ble a.S (15*binary) && Nat.beq (a.H*(a.S+a.H)%dyMod) 0

def dipOK (b : Dip) :=
  Nat.ble b.s ternary && Nat.ble b.m (3*dyMod) && Nat.beq (b.m*b.d%trMod) 0

structure East (a : Crest) (n V k t : ℕ) : Prop where
  ok : crestOK a
  total : height n k + height n t = a.S*V
  first : excess n k < a.k*V
  second : excess n t < a.h*V
  ck : polygonal k ≡ n [MOD V]
  ct : polygonal t ≡ n [MOD V]
  sq : (height n k+a.H*V)^2 ≡ 24*n+1 [MOD dyMod*V]

structure West (b : Dip) (n U k t : ℕ) : Prop where
  ok : dipOK b
  low : b.K*U ≤ radius n
  high : radius n ≤ b.T*U
  diff : height n t + b.m*U = height n k + b.d*U
  left : b.r*U ≤ excess n k
  first : excess n k < b.s*U
  second : excess n t < b.t*U
  ck : polygonal k ≡ n [MOD U]
  ct : polygonal t ≡ n [MOD U]
  sq : ∃ Y, height n k ≡ Y+b.m*U [MOD trMod*U] ∧ Y^2 ≡ 24*n+1 [MOD trMod*U]

variable {n V U k t e f x y : ℕ} {a : Crest} {b : Dip} {z : Tone}

lemma scoreCap {M S : ℕ} (u : 0<U) (v : 0<V)
    (l : lifted n k) (p : 24*polygonal k=24*n+e*V*U)
    (h : excess n k < M*U) (w : height n k+height n t ≤ S*V) : e ≤ M*S := by
  have g := overscore l h t
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos v u)
  linarith only [p,g,Nat.mul_le_mul_left (M*U) w]

def feasible (a : Crest) (b : Dip) (e f : ℕ) :=
  Nat.ble e (a.S*b.s) && Nat.ble (a.S*b.m) (e+a.S*b.d) &&
  Nat.ble f (a.S*b.t) && Nat.ble e (a.k*(2*b.T+b.s+b.t)) &&
  Nat.ble f (a.h*(2*b.T+b.s+b.t))

lemma signs (l : lifted n k) (r : lifted n t)
    (g : East a n V k t) (w : West b n U k t)
    (h : Pulse (sound a b e f) n V U k t) (v : 0<V) (u : 0<U) :
    feasible a b e f ∧ e < area := by
  have z : height n k + height n t ≤ (2*b.T+b.s+b.t)*U := by
    unfold height
    linarith only [w.high,w.first,w.second]
  have x := h.one;have y := h.two
  simp only [sound] at x y
  have q := scoreCap u v l x w.first g.total.le
  have p := scoreCap u v r y w.second (by rw [add_comm];exact g.total.le)
  have x' := scoreCap v u l (e:=e) (by rwa [mul_right_comm e]) g.first z
  have y' := scoreCap v u r (e:=f) (by rwa [mul_right_comm f]) g.second
    (by rw [add_comm];exact z)
  have R := scoreDiff h l r v u
  constructor
  · simp only [feasible,Bool.and_eq_true,Nat.ble_eq]
    rw [mul_comm b.s] at q
    rw [mul_comm b.t] at p
    exact ⟨⟨⟨⟨q,by omega⟩,p⟩,x'⟩,y'⟩
  have g0 := g.ok;have w0 := w.ok
  simp only [crestOK,dipOK,Bool.and_eq_true,Nat.ble_eq] at g0 w0
  exact lt_of_le_of_lt (q.trans (Nat.mul_le_mul w0.1.1 g0.1)) (by decide +kernel)

lemma exactE (l : lifted n k) (g : East a n (2^x) k t) (w : West b n (3^y) k t)
    (h : Pulse (sound a b e f) n (2^x) (3^y) k t) (e0 : e<area) :
    commonE a b=e := by
  have g0 := g.ok;have w0 := w.ok
  simp only [crestOK,dipOK,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at g0 w0
  have score : height n k^2=24*n+1+e*2^x*3^y := by
    rw [height_sq l,h.one];dsimp only [sound];omega
  obtain ⟨Y,p,t⟩ := w.sq
  have c1 : Nat.Coprime dyMod (3^y) :=
    Nat.Coprime.pow_right _ (by decide +kernel : Nat.Coprime dyMod 3)
  have c2 : Nat.Coprime trMod (2^x) :=
    Nat.Coprime.pow_right _ (by decide +kernel : Nat.Coprime trMod 2)
  exact blended (dyadic (by positivity) c1 g.sq score (h.balance l)
    (Nat.dvd_of_mod_eq_zero g0.2)) (triadic (by positivity) c2 p t score (h.balance l)
    (Nat.dvd_of_mod_eq_zero w0.2)) w0.1.2 e0

lemma decodePulse (l : lifted n k) (r : lifted n t)
    (g : East a n (2^x) k t) (w : West b n (3^y) k t) :
    let e := commonE a b
    let f := commonF a b e
    Pulse (sound a b e f) n (2^x) (3^y) k t ∧ feasible a b e f := by
  have co : Nat.Coprime (2^x) (3^y) := Nat.Coprime.pow x y (by decide)
  obtain ⟨e,he⟩ := hasScore l g.ck w.ck co
  obtain ⟨f,hf⟩ := hasScore r g.ct w.ct co
  have u := lift_pos l;have v := lift_pos r
  have y1 := g.total;have y2 := w.diff
  rw [height_eq l,height_eq r] at y1 y2
  have h : Pulse (sound a b e f) n (2^x) (3^y) k t :=
    ⟨u,v,by dsimp only [sound];omega,by dsimp only [sound];omega,he,hf⟩
  obtain ⟨a1,a2⟩ := signs l r g w h (by positivity) (by positivity)
  have ae := exactE l g w h a2
  have af : commonF a b e=f := by
    unfold commonF
    rw [← scoreDiff h l r (by positivity) (by positivity),Nat.add_sub_cancel]
  dsimp only
  rw [ae,af]
  exact ⟨h,a1⟩

def atlas : List (List ℕ) :=
  [[41538374868278621028243970636390732,207691874341393105141219853175627082,207691874341393105141219853175627083],
   [41538374868278621028243970636389709,41538374868278621028243970637439306,1453843120389751735988538972240879936,2533840866964995882722882208760640712,9346134345362689731354893392989921597,20561495559797917408980765464211234109,187098646142711770493822515985726839046885874939],
   [41538374868278621028243970636389710,83076749736557242056487941271234780,124615124604835863084731911960554754,290768624077950347197707794455732548,456922123551064831310683677003359553,539998873287622073367171618318067005,3946145612486468997683177210308468034,5607680607217613838812936036306918718,280479471049435167182530967593322251842755851],
   [41538374868278621028243970636389708,41538374868278621028243970637439307,41538374868278621028243970637468908,207691874341393105141219853177724232,456922123551064831310683676981338436,391044711774092166798529405949906143157536],
   [41538374868278621028243970637438285,207691874341393105141219853177736482,373845373814507589254195735763118340],
   [41538374868278621028243970636390730,207691874341393105141219853177724232,207691874341393105141219853177726275],
   [41538374868278621028243970636389711,41538374868278621028243970637439302,290768624077950347197707794455732549,539998873287622073367171618258296135,1121536121443522767762587207170819310,3946145612486468997683177210308477220,5607680607217613838812936036306918719],
   [124615124604835863084731911908107589,623075623024179315423659559644306752],
   [41538374868278621028243970637438283,41538374868278621028243970637439307,83076749736557242056487941271199050,124615124604835863084731911908107589,207691874341393105141219853175627082,290768624077950347197707794448395578,16241504573496940822043392518960750804,6673015307464355632324309150565998796076,64454581414951443936018524152712720908034316],
   [41538374868278621028243970636389709,41538374868278621028243970645827908,456922123551064831310683676981338437,789229122497293799536635442114339136,5441527107744499354699960153264365882,391044711774092166798529405949906143157537],
   [41538374868278621028243970636390731,41538374868278621028243970637438282,166153499473114484112975882541895918,623075623024179315423659559522671943,104095167419906224296779390414187171036,1297534215760419285059256910735118704942],
   [41538374868278621028243970650021192,83076749736557242056487941271228654,456922123551064831310683676992872770,1536919870126308978045026913522031938,1536919870126308978045026913732795710,2824609491042946229920590003196960984,68496780157791446075574307578515561782,1248526368784951934119093081118757634973974,25037381504570506901280722420276641317428624962998064652461],
   [373845373814507589254195735763118340,789229122497293799536635442066103622,789229122497293799536635442343978296,1453843120389751735988538972282821954],
   [41538374868278621028243970636389708,124615124604835863084731911908107586,1578458244994587599073270884142193886,81456753116694375836386426417863728438],
   [41538374868278621028243970637468906,290768624077950347197707794468314441,373845373814507589254195735726400833,1038459371706965525706099265954653498,4278452611432697965909128975381699904,3591885873190978856194145704511674060905752],
   [41538374868278621028243970636390732,1619996619862866220101514854789553476],
   [41538374868278621028243970637438283,41538374868278621028243970637438285,41538374868278621028243970639535434,41538374868278621028243970640584011,124615124604835863084731911908107586,789229122497293799536635442079735108,1786150119335980704214490737324606754,1786150119335980704214490737378075965],
   [124615124604835863084731911904959819,539998873287622073367171618282414400,789229122497293799536635442084977986,789229122497293799536635442100715816,872305872233851041593123383381859650,104884396542403518096316025854970306869],
   [41538374868278621028243970636390731,41538374868278621028243970637450532,83076749736557242056487941271199050,124615124604835863084731911903911244,124615124604835863084731911904961861,373845373814507589254195735720108357,623075623024179315423659559528963396,3946145612486468997683177210308477220],
   [124615124604835863084731911904989422,207691874341393105141219853228057914,415383748682786210282439706410495284],
   [207691874341393105141219853210230090,2866147865911224850948833973890456898],
   [41538374868278621028243970636389710,124615124604835863084731911907056968,4195375861696140723852641034147734843,10619576303699507416217768800958008536350],
   [124615124604835863084731911907056969,207691874341393105141219853174578507,207691874341393105141219853180872000,290768624077950347197707794442103105,1619996619862866220101514854789554498,3530761863803682787400737504030630205],
   [41538374868278621028243970636390731,373845373814507589254195735720119584,373845373814507589254195735726398793,373845373814507589254195735805041990,706152372760736557480147500864644413,3364608364330568303287761621665455427],
   [41538374868278621028243970637438284,124615124604835863084731911904960840,124615124604835863084731911907056970,207691874341393105141219853175627083,207691874341393105141219853180872000,1370766370653194493932051030987024596,64454581414951443936018524152712720908034317],
   [41538374868278621028243970636389709,41538374868278621028243970637438285,5109220108798270386474008388574911804],
   [41538374868278621028243970636389708,41538374868278621028243970636389710,207691874341393105141219853180870982,456922123551064831310683677009648966,1453843120389751735988538972248219969,18484576816383986357568566933753176374],
   [124615124604835863084731911908107588,373845373814507589254195735715915073,5441527107744499354699960153264365883,8681520347470231794902989863358309686,1390330945216153724436353941246839365930,84368512984358836524449123233655140769078539],
   [41538374868278621028243970636389708,41538374868278621028243970636389710,41538374868278621028243970639535435,290768624077950347197707794445245770,290768624077950347197707794446294346,1703073369599423462158002796085395748,4278452611432697965909128975381699906,9346134345362689731354893392989921596,20561495559797917408980765464211234108,187098646142711770493822515985726839046885874938,822032976116503020243493140743294652194123108850912],
   [41538374868278621028243970637438284,4859989859588598660304544564460921148,7478017313735362797976889894799315459458869831627303611287676],
   [41538374868278621028243970637438283,124615124604835863084731911908107588,1297534215760419285059256910735118704943,5928149169326383400045838269121786551597],
   [41538374868278621028243970636389710,41538374868278621028243970636390730,41538374868278621028243970636390731,623075623024179315423659559522671942,1619996619862866220101514854775959756,4943066609325155902361032505555426625,470505172132991940386919455532840918320,14394251504729722266296354900389117068502,61887817024373976076875550628950891306279],
   [1370766370653194493932051030960775491,1578458244994587599073270884142193886,3544934300386615901830743036079920818691353],
   [41538374868278621028243970637438282,41538374868278621028243970637438284,83076749736557242056487941289024844,207691874341393105141219853185065287,456922123551064831310683676992872771,789229122497293799536635442057717057,1204612871180080009819075148451945796,1786150119335980704214490737378075964,8515366847997117310790013980204605757,68496780157791446075574307578515561783,1248526368784951934119093081118757634973975],
   [41538374868278621028243970656312652,124615124604835863084731911907056968,623075623024179315423659559527914823,789229122497293799536635442100715818,1287689620916637251875563089719467330,3611637079672221262542728514857830197538],
   [41538374868278621028243970637438284,41538374868278621028243970639536454,124615124604835863084731911903911244,124615124604835863084731911904959821,124615124604835863084731911907056968,124615124604835863084731911910204738,207691874341393105141219853174578506,290768624077950347197707794448407828,706152372760736557480147500833185094,3530761863803682787400737504030630204],
   [41538374868278621028243970636389707,41538374868278621028243970636389708,41538374868278621028243970637438284,789229122497293799536635442066103623,3364608364330568303287761621637147955],
   [41538374868278621028243970637439304,41538374868278621028243970639535434,2533840866964995882722882208737533250,16490734822706612548212856342380551483,36927615257899694094108889894750790964,68912163906474232285856747284186278191,3539028000402470232985358054537778699564,87573812843605917389524416222813274058737558425199805210792],
   [41538374868278621028243970636389709,41538374868278621028243970636390730,41538374868278621028243970637468908,872305872233851041593123383381886190,1619996619862866220101514854775959756,22713058762850145142380718411882763394343,61887817024373976076875550628950891306278],
   [41538374868278621028243970636389709,124615124604835863084731911908107587,789229122497293799536635442100715818,1287689620916637251875563089719467330,9511584819845748936739487723516621684527869174],
   [41538374868278621028243970636390731,16490734822706612548212856342380551482],
   [124615124604835863084731911908107589,124615124604835863084731911910202700,34435312765802976832414251657117311286,2017013469945270277359759009362467521830171],
   [1453843120389751735988538972240879934,3613838613540240029457225445247822137,3591885873190978856194145704511674060905753],
   [41538374868278621028243970637438282,124615124604835863084731911913348424,5026143359061713144417520446942487866,7850752850104659374338110450080162106,744487349697548399533314324653156479802654],
   [124615124604835863084731911907057989,955382621970408283649611324648334650,6438448104583186259377815448458895677,20976879308480703619263205173219565876,41662989992883456891328702549126028599],
   [41538374868278621028243970636390730,41538374868278621028243970637439302,124615124604835863084731911904989422,28869170533453641614629559593448513844],
   [41538374868278621028243970637438283,5026143359061713144417520446942487867,1783117817970596364879428927450573708590,59201114937893714868768730611772046188832,744487349697548399533314324653156479802655],
   [41538374868278621028243970637438282,83076749736557242056487941299510603,207691874341393105141219853177725254,2866147865911224850948833973830689086,207816489465997941004304585089194929448],
   [41538374868278621028243970637438282,41538374868278621028243970637438286,41538374868278621028243970637439306,41538374868278621028243970639535435,124615124604835863084731911908107587,166153499473114484112975882541878564,456922123551064831310683677030620484,789229122497293799536635442079735109,789229122497293799536635442100707648],
   [41538374868278621028243970636389710,41538374868278621028243970636390730,2533840866964995882722882208731244857,9512287844835804215467869275477778746,111696690020801211944948037037353084209,12156838159266106932149721246980391329864980],
   [41538374868278621028243970645827908,1079997746575244146734343236537045276,2533840866964995882722882208760602942],
   [41538374868278621028243970636415228,41538374868278621028243970639535434,539998873287622073367171618282414401,789229122497293799536635442084977987,872305872233851041593123383336770886,1536919870126308978045026913566072130],
   [41538374868278621028243970636389710,41538374868278621028243970636390730,41538374868278621028243970637438282,41538374868278621028243970637439304,41538374868278621028243970639535432,41538374868278621028243970639536454,124615124604835863084731911910203718,2492302492096717261694638238126850340,18484576816383986357568566933753176376,22472260803738733976279988114594210102,28869170533453641614629559593448513845],
   [41538374868278621028243970636389710,83076749736557242056487941276441934,124615124604835863084731911911251274,207691874341393105141219853177736482,207691874341393105141219853177741586,1121536121443522767762587207165549893,7580778789769054915519894916648736684231633548370488335539],
   [41538374868278621028243970636389708,41538374868278621028243970636390731,124615124604835863084731911903911244,124615124604835863084731911908107588,415383748682786210282439706484940102,1370766370653194493932051030986988866],
   [5109220108798270386474008388255129816,1783117817970596364879428927450573708591],
   [456922123551064831310683677003359552,539998873287622073367171618318067004,169019647339025708963924716514755225902,4575683983564529442359516108515394740308208,10078246665496230300668715330267135695396119,280479471049435167182530967593322251842755850],
   [207691874341393105141219853177726274,1703073369599423462158002796043446584],
   [41538374868278621028243970637438282,41538374868278621028243970637438283,41538374868278621028243970637439304,124615124604835863084731911903912264,124615124604835863084731911908107588,207691874341393105141219853177725255,50552202214695081791372912263231448370],
   [41538374868278621028243970637438282,41538374868278621028243970648972619,83076749736557242056487941271211300,207691874341393105141219853177724232,290768624077950347197707794446294346,706152372760736557480147500833185092,1786150119335980704214490737356054849,25037381504570506901280722420276641317428624962998064652460],
   [41538374868278621028243970642681164,207691874341393105141219853210230091,290768624077950347197707794468314440,373845373814507589254195735726400832,2866147865911224850948833973890456899],
   [41538374868278621028243970637439307,83076749736557242056487941271228654,373845373814507589254195735720107334,456922123551064831310683677030620484,789229122497293799536635442100707649,789229122497293799536635442100715816,1786150119335980704214490737352933620,104884396542403518096316025854970306868],
   [41538374868278621028243970636390730,41538374868278621028243970637438283,41538374868278621028243970637438285,1619996619862866220101514854775959758,2284610617755324156553418385033535806,3696915363276797271513713386578257209,78299836626705200638239884646368681274],
   [41538374868278621028243970636389711,41538374868278621028243970636390730,124615124604835863084731911907056969,373845373814507589254195735726398792,706152372760736557480147500864644412,3364608364330568303287761621665455426,4901528234456877281332788534884974884,1852154597001675433028370406689290592556],
   [41538374868278621028243970636389711,41538374868278621028243970690915653,539998873287622073367171618298142022,1453843120389751735988538972248219968,1578458244994587599073270884142193888,12156838159266106932149721246980391329864981],
   [41538374868278621028243970636389711,207691874341393105141219853175627083],
   [41538374868278621028243970636389708,41538374868278621028243970636390730,41538374868278621028243970637468908,41538374868278621028243970643729740,124615124604835863084731911910202696,207691874341393105141219853215472964,3544934300386615901830743036079920818691352],
   [41538374868278621028243970636389710,124615124604835863084731911904959820,706152372760736557480147500833185094,38422996753157724451125672837958345014],
   [41538374868278621028243970636389708,41538374868278621028243970642681166,124615124604835863084731911903918390,166153499473114484112975882541866314,22713058762850145142380718411882763394342,484332491023244433586670046907644112389815685094627],
   [41538374868278621028243970639536456,124615124604835863084731911908107588,456922123551064831310683677072563520,2017013469945270277359759009362467521830170],
   [41538374868278621028243970639535435,41538374868278621028243970639537476,872305872233851041593123383336770887,1536919870126308978045026913566072131,6438448104583186259377815448458895676,41662989992883456891328702549126028598],
   [41538374868278621028243970637439302,83076749736557242056487941271211300,83076749736557242056487941299510602,539998873287622073367171618311813318,9263057595626132489298405451759109406,13832278831136780802405242222288576824,34352236016066419590357763716422311223],
   [41538374868278621028243970636402980,41538374868278621028243970637467886,41538374868278621028243970642681161,124615124604835863084731911907056971,872305872233851041593123383336770885,3696915363276797271513713386505936092],
   [41538374868278621028243970636390731,207691874341393105141219853174580547,207691874341393105141219853174582589,373845373814507589254195735738981704,872305872233851041593123383340966212,1121536121443522767762587207165549892,1619996619862866220101514854817866044,721147726088185139671343574188899704114,7580778789769054915519894916648736684231633548370488335538],
   [456922123551064831310683677030648046,8016906349577773858451086332673927476,10078246665496230300668715330267135695396118],
   [41538374868278621028243970636390730,41538374868278621028243970637439307,41538374868278621028243970648972618,706152372760736557480147500833185092,1786150119335980704214490737356054848,5109220108798270386474008388574911805,194607286257885339517323002428676120882],
   [41538374868278621028243970636389711,41538374868278621028243970636420334,41538374868278621028243970637438282,41538374868278621028243970637438284,41538374868278621028243970645826892,83076749736557242056487941326810320,1453843120389751735988538972282822976,3696915363276797271513713386578257208],
   [41538374868278621028243970636389710,207691874341393105141219853175627082,207691874341393105141219853178773828,456922123551064831310683676993920327,1003940982191425991631628526293748292913,10789717487159976647949456104673892642078],
   [41538374868278621028243970639538496,41538374868278621028243970640584015,41538374868278621028243970642681167,41538374868278621028243970642716890,207691874341393105141219853180870983,456922123551064831310683677009648967,3967039415045213144060383927600287327524,484332491023244433586670046907644112389815685094626],
   [41538374868278621028243970636389710,124615124604835863084731911908107589,373845373814507589254195735776730436,679522467104267909850918287808932752191398152],
   [41538374868278621028243970636389708,41538374868278621028243970637438286,456922123551064831310683677030648046,623075623024179315423659559531060549,34081447350300111259874641270821058256167],
   [41538374868278621028243970636390730,124615124604835863084731911908107589,456922123551064831310683676993920326,8681520347470231794902989863358309687],
   [623075623024179315423659559531060548,9927671593518590425750308982641664310,10924592590357277330428164277598168372,34081447350300111259874641270821058256166,377162369273567516739194703993016921986964748]]

def sameTone (z z' : Tone) :=
  Nat.beq z.S z'.S && Nat.beq (z.dp+z'.dm) (z'.dp+z.dm) &&
  Nat.beq z.e z'.e && Nat.beq z.f z'.f

lemma Pulse.transport {z' : Tone} (h : Pulse z n V U k t) (eq : sameTone z z') :
    Pulse z' n V U k t := by
  simp only [sameTone,Bool.and_eq_true,Nat.beq_eq] at eq
  refine ⟨h.pk,h.pt,?_,?_,?_,?_⟩
  · rw [← eq.1.1.1];exact h.total
  · linarith only [h.diff,congrArg (fun x : ℕ => x*U) eq.1.1.2]
  · rw [← eq.1.2];exact h.one
  · rw [← eq.2];exact h.two

def squeeze (a : Crest) (b : Dip) (i j : ℕ) :=
  Nat.ble 1 a.S &&
  Nat.ble ((wing i).y*(2*(b.T+b.s)+b.d)) ((wing i).x*a.S+(wing i).y*b.m) &&
  Nat.ble ((wing j).x*a.S+(wing j).y*b.m) ((wing j).y*(2*(b.K+b.r)+b.d))

lemma squeezed {i j : ℕ} (g : East a n V k t) (w : West b n U k t)
    (z : squeeze a b i j) : Within (arc i j) V U := by
  simp only [squeeze,Bool.and_eq_true,Nat.ble_eq] at z
  have bal : a.S*V+b.m*U = 2*height n k+b.d*U := by linarith only [g.total,w.diff]
  have hi : a.S*V+b.m*U ≤ (2*(b.T+b.s)+b.d)*U := by
    unfold height at bal
    linarith only [bal,w.high,w.first]
  have lo : (2*(b.K+b.r)+b.d)*U ≤ a.S*V+b.m*U := by
    unfold height at bal
    linarith only [bal,w.low,w.left]
  dsimp only [Within,arc]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ z.1.1
    linarith only [Nat.mul_le_mul_right U z.1.2,Nat.mul_le_mul_left (wing i).y hi]
  · apply Nat.le_of_mul_le_mul_left _ z.1.1
    linarith only [Nat.mul_le_mul_right U z.2,Nat.mul_le_mul_left (wing j).y lo]

def wide := arc 2390000000 14380000000

noncomputable def seek (z : Tone) : List ℕ → Bool :=
  List.rec false (fun j _ r => takeOff z wide j || r)

lemma seek_ok {u : List ℕ} (h : Pulse z n (2^x) U k t) (s : Within wide (2^x) U)
    (r : seek z u) : IsRepresentable n := by
  induction u with
  | nil => contradiction
  | cons j u ih =>
    change (takeOff z wide j || seek z u)=true at r
    rcases Bool.or_eq_true_iff.mp r with q|q
    · exact takeOff_ok h ⟨_,rfl⟩ s q
    · exact ih q

def answers (z : Tone) := atlas.getD ((z.e+z.f)%83) []

noncomputable def resolve (a : Crest) (b : Dip) (z : Tone) :=
  (sameTone z model1 && squeeze a b 9000000000 10500000000) ||
  (sameTone z model2 && squeeze a b 3300000000 4000000000) ||
  seek z (answers z)

noncomputable def bridge (a : Crest) (b : Dip) :=
  let e := commonE a b
  let f := commonF a b e
  bif feasible a b e f then resolve a b (sound a b e f) else true

lemma bridge_ok (g : East a n (2^x) k t) (w : West b n (3^y) k t) (l : lifted n k)
    (r : lifted n t) (s : Within wide (2^x) (3^y)) (q : bridge a b) :
    IsRepresentable n := by
  obtain ⟨h,u⟩ := decodePulse l r g w
  simp only [bridge,u,Bool.cond_true,resolve,Bool.or_eq_true,Bool.and_eq_true] at q
  rcases q with (⟨q1,q2⟩|⟨q1,q2⟩)|q
  · exact model1_ok (h.transport q1) (squeezed g w q2)
  · exact model2_ok (h.transport q1) (squeezed g w q2)
  · exact seek_ok h s q

end Pen

namespace Pen
open OMA.S_oeis_a373421

/- Endpoint ranges. The binary search merely guesses bounds on a mask;
the two comparisons in encloses check all its occupied cells. -/
def width : ℕ → ℕ → ℕ
  | 0, m => bif Nat.beq m 0 then 0 else 1
  | t+1,m =>
    let w := Nat.shiftLeft 1 t
    let u := Nat.shiftRight m w
    bif Nat.beq u 0 then width t m else Nat.add w (width t u)

structure Stripe where
  d : ℕ
  mask : ℕ
  lo : ℕ
  hi : ℕ

def crop (c : Band) (d m : ℕ) : Stripe :=
  let first := Nat.sub (width 16 (Nat.xor m (Nat.sub m 1))) 1
  let lim := width 16 m
  ⟨d,m,first*c.d/c.g,(lim*c.d+c.g-1)/c.g⟩

def encloses (c : Band) (m l h : ℕ) :=
  Nat.beq (Nat.land m (ones (up c l))) 0 && Nat.ble m (ones (dn c h))

def stripeOK (c : Band) (a : Stripe) :=
  Nat.ble a.hi c.l && Nat.ble a.d (Nat.mul 2 (padB c)) && encloses c a.mask a.lo a.hi

noncomputable def mark (c : Band) : List Rail → List Stripe :=
  List.rec [] fun a _ t =>
    bif Nat.beq a.l 0 || Nat.beq a.h 0 then t else crop c a.d a.h :: t

noncomputable def confirm {α : Type} (f : α → Bool) : List α → Bool :=
  List.rec true fun a _ r => f a && r

structure Frame where
  c : Band
  v : Level
  u : List Level
  extra : List Level

def Frame.w (a : Frame) : Level := middle a.v a.u
def Frame.z (a : Frame) := back a.c a.w a.extra
def Frame.path (a : Frame) := route a.c a.v a.u a.z
def Frame.seed (a : Frame) := a.path.start
noncomputable def Frame.walk (a : Frame) (m : ℕ) :=
  reduce a.c 7 (smooth a.c m a.path.gates)
noncomputable def Frame.lines (a : Frame) (m : ℕ) :=
  mark a.c (a.walk m).marks
noncomputable def Frame.checked (a : Frame) (m : ℕ) :=
  !a.u.isEmpty && pathOK a.c a.v a.u && pathOK a.c a.w a.extra &&
  roomy a.c a.v a.u && (a.walk m).tail.isEmpty && confirm (stripeOK a.c) (a.lines m)

def uplink (c : Band) (v : Level) : Level :=
  let w := Level.mk (Nat.add v.a 1) (Nat.sub v.b 1)
  if OK c w then w else Level.mk (Nat.add v.a 2) (Nat.sub v.b 1)

def climb (c : Band) : ℕ → Level → List Level
  | 0, _ => []
  | t+1, v =>
    let w := uplink c v
    w::climb c t w

def pEdge (i : ℕ) := (69*binary/20)*(32+i)/32
def uEdge (i : ℕ) := (24*ternary/5)*(20+2*i)/20

def front (i : ℕ) : Frame :=
  let c : Band := ⟨pEdge i,pEdge (i+1),16384,6*binary⟩
  let v : Level := ⟨180,0⟩
  let u := spine c 54 v
  ⟨c,v,u,spine c 56 (middle v u)⟩

def rear (i : ℕ) : Frame :=
  let c : Band := ⟨uEdge i,uEdge (i+1),16384,6*ternary⟩
  let v : Level := ⟨1,112⟩
  let u := climb c 41 v
  ⟨c,v,u,climb c 56 (middle v u)⟩

noncomputable def masksP (a : Frame) :=
  let x := a.seed
  Nat.land x (Nat.lor (mirrors a.c (8*binary) x)
    (Nat.lor (mirrors a.c (16*binary) x) (mirrors a.c (20*binary) x)))

def masksU (a : Frame) := Nat.land a.seed (endMask a.c ternary a.seed)

def crestAt (c : Band) (a b : Stripe) (S : ℕ) : List Crest :=
  let t := S+a.d+b.d-96*binary
  bif Nat.ble (2*c.l+a.lo+b.lo) t && Nat.ble t (2*c.h+a.hi+b.hi) then
    [⟨t,96*binary-a.d,a.hi,b.hi⟩] else []

def steeps (c : Band) (a b : Stripe) :=
  crestAt c a b (8*binary) ++ crestAt c a b (16*binary) ++ crestAt c a b (20*binary)

structure Basin where
  data : Dip
  mask : ℕ

def dipAt (c : Band) (a b : Stripe) (d : ℕ) : List Basin :=
  let p := d+b.d
  let m := Nat.land a.mask (move c a.d p b.mask)
  bif Nat.beq m 0 then [] else
    let q := crop c 0 m
    [⟨⟨c.l,c.h,p,a.d,q.lo,q.hi,b.hi⟩,m⟩]

def pools (c : Band) (a b : Stripe) :=
  dipAt c a b (6*ternary) ++ dipAt c a b (18*ternary)

noncomputable def ridges (a : Frame) :=
  let u := a.lines (masksP a)
  u.flatMap (fun x => u.flatMap (steeps a.c x))

noncomputable def lakes (a : Frame) :=
  let u := a.lines (masksU a)
  u.flatMap (fun x => u.flatMap (pools a.c x))

def basinOK (c : Band) (x : Basin) := dipOK x.data && encloses c x.mask x.data.r x.data.s

noncomputable def eastOK (i : ℕ) :=
  let a := front i
  a.checked (masksP a) && Nat.beq a.w.b 54 &&
  Nat.ble (3*binary) a.c.l && confirm crestOK (ridges a)

noncomputable def westOK (i : ℕ) :=
  let a := rear i
  a.checked (masksU a) && Nat.ble 54 a.w.b &&
  Nat.ble (4*(2^64*3^a.w.b)) a.c.l &&
  confirm (basinOK a.c) (lakes a)

end Pen

namespace Pen
open OMA.S_oeis_a373421

lemma confirm_ok {α : Type} {f : α → Bool} {u : List α} {x : α}
    (h : confirm f u) (p : x∈u) : f x := by
  induction u with
  | nil => contradiction
  | cons y u ih =>
    change (f y && confirm f u)=true at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp p with rfl|e
    · exact h.1
    exact ih h.2 e

variable {c : Band} {r : Level} {n p x y i j k t m s : ℕ}

lemma enclosed {l h : ℕ} (R : Region n c r)
    (q : encloses c m l h) (e : hit m (coord c r x)) :
    l*sz r ≤ x ∧ x < h*sz r := by
  simp only [encloses,Bool.and_eq_true,Nat.ble_eq] at q
  refine ⟨up_le R _ _ ?_,ls_dn R _ _ (below e q.2)⟩
  by_contra! h
  have g := hit_ne (hit_and.mpr ⟨e,hit_ones h⟩)
  rw [g] at q
  exact Bool.false_ne_true q.1

lemma mark_mem {a : Rail} {u : List Rail} (ha : a∈u) (e : Track c r a x y) :
    crop c a.d a.h ∈ mark c u := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    change _ ∈ (bif Nat.beq b.l 0 || Nat.beq b.h 0 then mark c u
      else crop c b.d b.h :: mark c u)
    rcases List.mem_cons.mp ha with rfl|t
    · rw [hit_ne e.src,hit_ne e.dst]
      exact List.mem_cons_self
    · cases (Nat.beq b.l 0 || Nat.beq b.h 0)
      · exact List.mem_cons_of_mem _ (ih t)
      · exact ih t

structure Rule (a : Frame) (m : ℕ) : Prop where
  ne : a.u ≠ []
  path : pathOK a.c a.v a.u
  extra : pathOK a.c a.w a.extra
  space : roomy a.c a.v a.u
  done : (a.walk m).tail.isEmpty
  bounds : confirm (stripeOK a.c) (a.lines m)

variable {a : Frame} {f : Level → ℕ}

lemma rule (h : a.checked m) : Rule a m := by
  simp only [Frame.checked,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨l,p⟩,q⟩,s⟩,d⟩,b⟩ := h
  refine ⟨?_,p,q,s,d,b⟩
  intro u;rw [u] at l;contradiction

structure Land (a : Frame) (r : Level) (n m k t : ℕ) (u : Stripe) : Prop where
  entry : u∈a.lines m
  left : lifted n k
  right : lifted n t
  small : excess n t < radius n
  lo : u.lo*sz r ≤ excess n t
  hi : excess n t < u.hi*sz r
  dist : u.d ≤ 2*padB a.c
  eq : height n k+u.d*sz r = height n t+padB a.c*sz r
  alive : hit u.mask (coord a.c r (excess n t))

lemma seed_hit (R : Region n a.c r) (q : Rule a m)
    (F : ∀ v, At n p r v (f v)) :
    hit a.seed (coord a.c r (excess n (f a.v))) :=
  route_start R F q.path (inBack R q.extra (F a.w))

lemma land (R : Region n a.c r) (q : Rule a m) (F : ∀ v, At n p r v (f v))
    (h : hit m (coord a.c r (excess n (f a.v)))) :
    ∃ u, Land a r n m (f a.v) (f a.w) u := by
  obtain ⟨b,hb,e⟩ := lift_marks R F q.path q.space q.ne
    (inBack R q.extra (F a.w)) h q.done
  let u := crop a.c b.d b.h
  have hi : u∈a.lines m := mark_mem hb e
  have g := confirm_ok q.bounds hi
  simp only [stripeOK,Bool.and_eq_true,Nat.ble_eq] at g
  have live : hit u.mask (coord a.c r (excess n (f a.w))) := e.dst
  obtain ⟨l₁,l₂⟩ := enclosed R g.2 live
  have sm := l₂.trans_le ((Nat.mul_le_mul_right (sz r) g.1.1).trans R.lo)
  refine ⟨u,hi,(bound R (pathOK.start q.path) (F a.v)).1,
    (bound R (pathOK.start q.extra) (F a.w)).1,sm,l₁,l₂,g.1.2,?_,live⟩
  unfold height
  rw [add_assoc,add_assoc]
  exact congrArg (radius n+·) e.flight

def red (x : ℕ) : Level := ⟨x,0⟩
def blue (y : ℕ) : Level := ⟨0,y⟩

lemma sz_red (x : ℕ) : sz (red x) = 2^x := by
  change 2^x*3^0=2^x
  simp

lemma sz_blue (y : ℕ) : sz (blue y) = 3^y := by
  change 2^0*3^y=3^y
  simp

lemma endRoot {v : Level} (K : At n p r v k) :
    polygonal k ≡ n [MOD sz r] := by
  have hh := K.2.2
  rw [scaled] at hh
  exact hh.of_dvd (dvd_mul_left _ _)

lemma choices {Q l : ℕ} (u : choiceS Q l s) :
    s=8*Q ∨ s=16*Q ∨ s=20*Q := by
  rcases u with h|⟨h,z⟩
  · rw [h];unfold s₁
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rw [h];unfold s₂ at *
    split
    · exact Or.inl rfl
    · rename_i e;rw [if_neg e] at z;contradiction

def validS (s : ℕ) := s=8*binary ∨ s=16*binary ∨ s=20*binary

lemma frontRoots {q : ℕ} (r1 : At n p (red x) (front i).v k)
    (r2 : At n q (red x) (front i).v t) (pq : p≠q)
    (l : lifted n k) (h : lifted n t) (lo : 3*binary*sz (red x) ≤ radius n) :
    ∃ S, validS S ∧ height n k + height n t = S*sz (red x) := by
  change rootAt n p (180+x) 0 k at r1
  change rootAt n q (180+x) 0 t at r2
  have e : 2^(180+x) = binary * sz (red x) := by rw [pow_add,sz_red];rfl
  have u := tipSum r1 r2 pq (x:=excess n k) (y:=excess n t)
    (by unfold lifted at l;omega) (by unfold lifted at h;omega)
    (l:=radius n) (by rw [e,← mul_assoc];exact lo) le_rfl
  have w := choices u
  rw [e,← mul_assoc,← mul_assoc,← mul_assoc] at w
  unfold height
  rcases w with w|w|w
  · exact ⟨8*binary,Or.inl rfl,by omega⟩
  · exact ⟨16*binary,Or.inr (Or.inl rfl),by omega⟩
  · exact ⟨20*binary,Or.inr (Or.inr rfl),by omega⟩

lemma frontBound (R : Region n a.c r) (h : Rule a m)
    (K : At n p r a.v k)
    (w : up a.c (12*sz a.v) ≤ 64*(a.c.g/32)) :
    coord a.c r (excess n k) < 64*(a.c.g/32) := by
  obtain ⟨e,g⟩ := bound R (pathOK.start h.path) K
  refine lt_of_lt_of_le ?_ w
  by_contra! p
  have := up_le R _ _ p
  omega

lemma front_hit (R : Region n (front i).c r)
    (qx : hit (front i).seed (coord (front i).c r (excess n k)))
    (qy : hit (front i).seed (coord (front i).c r (excess n t)))
    (l : coord (front i).c r (excess n t)<64*((front i).c.g/32))
    (v : validS s) (h : height n k+height n t=s*sz r) :
    hit (masksP (front i)) (coord (front i).c r (excess n k)) := by
  have y := echo_start R (x:=excess n t) (y:=excess n k) (S:=s)
    (by unfold height at h;omega) l qy
  unfold masksP
  simp only [hit_and,hit_or]
  refine ⟨qx,?_⟩
  rcases v with rfl|rfl|rfl
  · exact Or.inl y
  · exact Or.inr (Or.inl y)
  · exact Or.inr (Or.inr y)

def alignFront (i : ℕ) := Nat.ble (up (front i).c (12*sz (front i).v)) (64*((front i).c.g/32))
lemma alignedFront : allTo alignFront 32 := by decide +kernel

end Pen

namespace Pen
open OMA.S_oeis_a373421

variable {i j n k t p q x y s k₀ t₀ : ℕ} {m d : ℕ} {r : Level}
  {a b : Stripe} {f g : Level → ℕ}

lemma squareTip (l : lifted n k) (h : polygonal k ≡ n [MOD m]) (e : d∣24) :
    height n k^2 ≡ 24*n+1 [MOD d*m] := by
  rw [height_sq l]
  exact ((h.mul_left' 24).add_right 1).of_dvd (Nat.mul_dvd_mul_right e m)

lemma zeroShift (k : ℕ) (e : d∣m) (v : ℕ) :
    k+m*v ≡ k [MOD d*v] := by
  simpa only [add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_right e v)).add_left k

lemma shifted {B V z : ℕ} (l : lifted n k₀)
    (h : polygonal k₀ ≡ n [MOD B*V]) (d' : z≤2*(48*B))
    (f : height n k₀+z*V=height n k+48*B*V) :
    (height n k + (96*B-z)*V)^2 ≡ 24*n+1 [MOD 8*B*V] := by
  have e := squareTip l h (by decide : 8∣24)
  rw [← mul_assoc] at e
  have d0 : z≤96*B := by omega
  have Y := congrArg (fun x : ℕ => x*V) (Nat.sub_add_cancel d0)
  have g : height n k+(96*B-z)*V=height n k₀+48*B*V := by
    linarith only [Y,f]
  rw [g]
  have dv : 8*B ∣ 48*B := Nat.mul_dvd_mul_right (by decide : 8∣48) B
  exact ((zeroShift _ dv _).pow 2).trans e

def edgesP (i : ℕ) := Nat.beq (sz (front i).v) binary &&
  Nat.beq (padB (front i).c) (48*binary)

lemma edgesP_ok : allTo edgesP 32 := by decide +kernel

lemma easternTip {A : Frame} (v : sz A.v=binary) (pad : padB A.c=48*binary)
    (K : At n p r A.v k₀)
    (h : Land A r n m k₀ k a) :
    (height n k + (96*binary-a.d)*sz r)^2 ≡ 24*n+1 [MOD dyMod*sz r] := by
  have H := K.2.2
  rw [scaled,v] at H
  have f := h.eq
  have d' := h.dist
  rw [pad] at f d'
  exact shifted h.left H d' f

def cr (s : ℕ) (a b : Stripe) : Crest :=
  ⟨s+a.d+b.d-96*binary,96*binary-a.d,a.hi,b.hi⟩

lemma crestTotal (pad : padB (front i).c=48*binary) (A : Land (front i) r n m k₀ k a)
    (B : Land (front i) r n m t₀ t b) (T : height n k₀+height n t₀=s*sz r) :
    height n k+height n t=(cr s a b).S*sz r := by
  have e := A.eq;have f := B.eq
  rw [pad] at e f
  have h : height n k+height n t+96*binary*sz r = (s+a.d+b.d)*sz r := by
    linarith only [e,f,T]
  dsimp only [cr]
  rw [Nat.sub_mul,← h,Nat.add_sub_cancel]

lemma cr_mem (R : Region n (front i).c r)
    (A : Land (front i) r n (masksP (front i)) k₀ k a)
    (B : Land (front i) r n (masksP (front i)) t₀ t b)
    (v : validS s) (T : height n k+height n t=(cr s a b).S*sz r) :
    cr s a b ∈ ridges (front i) := by
  let c := (front i).c
  have LL : c.l * sz r ≤ radius n := R.lo
  have HH : radius n ≤ c.h * sz r := R.hi
  have z : 2*c.l+a.lo+b.lo≤(cr s a b).S := by
    apply Nat.le_of_mul_le_mul_right _ (szPos r)
    rw [← T];unfold height
    linarith only [A.lo,B.lo,LL]
  have u : (cr s a b).S≤2*c.h+a.hi+b.hi := by
    apply Nat.le_of_mul_le_mul_right _ (szPos r)
    rw [← T];unfold height
    linarith only [A.hi,B.hi,HH]
  have h : cr s a b ∈ crestAt c a b s := by
    change _ ∈ (bif Nat.ble (2*c.l+a.lo+b.lo) (cr s a b).S &&
      Nat.ble (cr s a b).S (2*c.h+a.hi+b.hi) then [cr s a b] else [])
    rw [Nat.ble_eq.mpr z,Nat.ble_eq.mpr u]
    exact List.mem_cons_self
  refine List.mem_flatMap.mpr ⟨a,A.entry,List.mem_flatMap.mpr ⟨b,B.entry,?_⟩⟩
  simp only [steeps,List.mem_append]
  rcases v with rfl|rfl|rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

structure Centered (n k t : ℕ) : Prop where
  left : lifted n k
  right : lifted n t
  lo : excess n k < radius n
  hi : excess n t < radius n

lemma eastern (e : i<32) (R : Region n (front i).c (red x)) (ok : eastOK i)
    (F : ∀ v, At n p (red x) v (f v)) (G : ∀ v, At n q (red x) v (g v))
    (pq : p≠q) :
    let u := (front i).w
    Centered n (f u) (g u) ∧ ∃ a ∈ ridges (front i), East a n (2^x) (f u) (g u) := by
  simp only [eastOK,Bool.and_eq_true,Nat.ble_eq] at ok
  have h := rule ok.1.1.1
  obtain ⟨s,v,T⟩ := frontRoots (i:=i) (F _) (G _) pq
    (bound R (pathOK.start h.path) (F _)).1 (bound R (pathOK.start h.path) (G _)).1
    ((Nat.mul_le_mul_right _ ok.1.2).trans R.lo)
  have limit := allTo_ok alignedFront e
  rw [alignFront,Nat.ble_eq] at limit
  have A := seed_hit R h F;have B := seed_hit R h G
  obtain ⟨a,ha⟩ := land R h F (front_hit R A B (frontBound R h (G _) limit) v T)
  obtain ⟨b,hb⟩ := land R h G (front_hit R B A (frontBound R h (F _) limit) v ((add_comm _ _).trans T))
  have fw := allTo_ok edgesP_ok e
  simp only [edgesP,Bool.and_eq_true,Nat.beq_eq] at fw
  have E := crestTotal fw.2 ha hb T
  have y := cr_mem R ha hb v E
  refine ⟨⟨ha.right,hb.right,ha.small,hb.small⟩,cr s a b,y,?_⟩
  rw [← sz_red x]
  exact ⟨confirm_ok ok.2 y,E,ha.hi,hb.hi,endRoot (F _),endRoot (G _),
    easternTip fw.1 fw.2 (F _) ha⟩

end Pen
namespace Pen
open OMA.S_oeis_a373421

variable {i n k t p q x y d k₀ t₀ : ℕ} {m : ℕ} {r : Level}
  {a b : Stripe} {f g : Level → ℕ}

def edgesU (i : ℕ) := Nat.beq (sz (rear i).v) (2*ternary) &&
  Nat.beq (padB (rear i).c) (48*ternary)

lemma edgesU_ok : allTo edgesU 20 := by decide +kernel

lemma westernTip (e : i<20) (K : At n p r (rear i).v k₀)
    (h : Land (rear i) r n m k₀ k a) :
    ∃ Y, height n k ≡ Y+a.d*sz r [MOD trMod*sz r] ∧ Y^2 ≡ 24*n+1 [MOD trMod*sz r] := by
  have H := K.2.2
  have G := allTo_ok edgesU_ok e
  simp only [edgesU,Bool.and_eq_true,Nat.beq_eq] at G
  rw [scaled,G.1,mul_assoc] at H
  have e := squareTip h.left (H.of_dvd (dvd_mul_left _ _)) (by decide : 3∣24)
  rw [← mul_assoc] at e
  have f := h.eq
  rw [G.2] at f
  refine ⟨height n k₀,?_,e⟩
  rw [f]
  exact (zeroShift _ (by decide +kernel : trMod∣48*ternary) _).symm

lemma rearRoots (r1 : At n p (blue y) (rear i).v k)
    (r2 : At n q (blue y) (rear i).v t) (pq : p≠q)
    (l : lifted n k) (h : lifted n t) (ord : k≤t) :
    excess n t=excess n k+6*ternary*sz (blue y) ∨
    excess n t=excess n k+18*ternary*sz (blue y) := by
  change rootAt n p 1 (112+y) k at r1
  change rootAt n q 1 (112+y) t at r2
  have u := tipGap r1 r2 pq (x:=excess n k) (y:=excess n t)
    (by unfold lifted at l;omega) (by unfold lifted at h;omega) ord
  rw [pow_add,← mul_assoc,← mul_assoc] at u
  rw [sz_blue];exact u

def overlap (c : Band) (a b : Stripe) (d : ℕ) :=
  Nat.land a.mask (move c a.d (d+b.d) b.mask)

def pool (c : Band) (a b : Stripe) (d : ℕ) : Basin :=
  let m := overlap c a b d
  let v := crop c 0 m
  ⟨⟨c.l,c.h,d+b.d,a.d,v.lo,v.hi,b.hi⟩,m⟩

lemma pool_mem (A : Land (rear i) r n (masksU (rear i)) k₀ k a)
    (B : Land (rear i) r n (masksU (rear i)) t₀ t b)
    (v : d=6*ternary ∨ d=18*ternary)
    (h : hit (overlap (rear i).c a b d) (coord (rear i).c r (excess n k))) :
    pool (rear i).c a b d ∈ lakes (rear i) := by
  have e : pool (rear i).c a b d ∈ dipAt (rear i).c a b d := by
    change _ ∈ (bif Nat.beq (overlap (rear i).c a b d) 0 then []
        else [pool (rear i).c a b d])
    rw [hit_ne h];exact List.mem_cons_self
  refine List.mem_flatMap.mpr ⟨a,A.entry,List.mem_flatMap.mpr ⟨b,B.entry,?_⟩⟩
  apply List.mem_append.mpr
  rcases v with rfl|rfl
  · exact Or.inl e
  · exact Or.inr e

lemma buildWest (idx : i<20) (R : Region n (rear i).c r)
    (ok : confirm (basinOK (rear i).c) (lakes (rear i)))
    (F : ∀ v, At n p r v (f v)) (G : ∀ v, At n q r v (g v))
    (A : Land (rear i) r n (masksU (rear i)) (f (rear i).v) (f (rear i).w) a)
    (B : Land (rear i) r n (masksU (rear i)) (g (rear i).v) (g (rear i).w) b)
    (v : d=6*ternary ∨ d=18*ternary)
    (h : excess n (g (rear i).v)=excess n (f (rear i).v)+d*sz r) :
    ∃ z∈lakes (rear i), West z.data n (sz r) (f (rear i).w) (g (rear i).w) := by
  let k := f (rear i).w
  let t := g (rear i).w
  have e : height n t+a.d*sz r = height n k+(d+b.d)*sz r := by
    dsimp only [k,t]
    have e₁ := A.eq;have e₂ := B.eq
    unfold height at *
    linarith only [e₁,e₂,h]
  have u : excess n t+a.d*sz r = excess n k+(d+b.d)*sz r := by
    unfold height at e;omega
  have hit₁ : hit (overlap (rear i).c a b d) (coord (rear i).c r (excess n k)) :=
    hit_and.mpr ⟨A.alive,move_keeps R u B.alive⟩
  have mem := pool_mem A B v hit₁
  have good := confirm_ok ok mem
  rw [basinOK,Bool.and_eq_true] at good
  have w := enclosed R good.2 hit₁
  exact ⟨_,mem,good.1,R.lo,R.hi,e,w.1,w.2,B.hi,endRoot (F _),endRoot (G _),
    westernTip idx (F _) A⟩

lemma western (idx : i<20) (R : Region n (rear i).c (blue y)) (ok : westOK i)
    (F : ∀ v, At n p (blue y) v (f v)) (G : ∀ v, At n q (blue y) v (g v))
    (pq : p≠q) (ord : f (rear i).v ≤ g (rear i).v) :
    let u := (rear i).w
    Centered n (f u) (g u) ∧ ∃ z∈lakes (rear i), West z.data n (3^y) (f u) (g u) := by
  simp only [westOK,Bool.and_eq_true] at ok
  have h := rule ok.1.1.1
  have T := rearRoots (i:=i) (F _) (G _) pq
    (bound R (pathOK.start h.path) (F _)).1 (bound R (pathOK.start h.path) (G _)).1 ord
  have A := seed_hit R h F;have B := seed_hit R h G
  have z := end_hit R A B (R:=ternary) T
  obtain ⟨a,ha⟩ := land R h F (hit_and.mpr ⟨A,z.1⟩)
  obtain ⟨b,hb⟩ := land R h G (hit_and.mpr ⟨B,z.2⟩)
  refine ⟨⟨ha.right,hb.right,ha.small,hb.small⟩,?_⟩
  rw [← sz_blue y]
  rcases T with T|T
  · exact buildWest idx R ok.2 F G ha hb (Or.inl rfl) T
  · exact buildWest idx R ok.2 F G ha hb (Or.inr rfl) T

end Pen

namespace Pen
open OMA.S_oeis_a373421

lemma growth (B C W : ℕ) (hb : 2≤B) (hc : 0<C) (lo : C≤W) :
    ∃ i : ℕ, C*B^i ≤ W ∧ W ≤ C*B*B^i := by
  induction W,lo using Nat.le_induction with
  | base =>
    refine ⟨0,?_⟩
    simp only [pow_zero,mul_one,le_refl,true_and]
    exact Nat.le_mul_of_pos_right C (by omega)
  | succ W p ih =>
    obtain ⟨i,f,g⟩ := ih
    rcases g.eq_or_lt with h|h
    · have e : C*B^(i+1)=W := by rw [pow_succ',← mul_assoc];exact h.symm
      refine ⟨i+1,by omega,?_⟩
      rw [mul_right_comm C B,e]
      have := Nat.mul_le_mul_left W hb
      omega
    · exact ⟨i,by omega,h⟩

lemma tiles (f : ℕ → ℕ) (N V W : ℕ)
    (a : f 0*V≤W) (b : W≤f (N+1)*V) :
    ∃ i, i<N+1 ∧ f i*V≤W ∧ W≤f (i+1)*V := by
  induction N with
  | zero => exact ⟨0,by decide,a,b⟩
  | succ N ih =>
    rcases le_total W (f (N+1)*V) with w|w
    · obtain ⟨i,hi,l,h⟩ := ih w
      exact ⟨i,by omega,l,h⟩
    exact ⟨N+1,by omega,w,b⟩

lemma ratio {x y z a U V : ℕ}
    (p : 0<z) (w : z*V≤a*U) (h : x*a ≤ y*z) : x*V≤y*U := by
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [Nat.mul_le_mul_left x w,Nat.mul_le_mul_right U h]

lemma scales {n : ℕ} (rel : relevant n) (bad : ¬ IsRepresentable n)
    (big : edge 181 ≤ radius n) :
    ∃ x y i j : ℕ, i<32 ∧ j<20 ∧ Region n (front i).c (red x) ∧
      Region n (rear j).c (blue y) ∧ Within wide (2^x) (3^y) := by
  have pn : 0<n := by unfold relevant at rel;omega
  have p : 0<pEdge 0 := by decide +kernel
  have q : 0<uEdge 0 := by decide +kernel
  obtain ⟨x,ax,bx⟩ := growth 2 _ _ (by decide) p
    ((by decide +kernel : pEdge 0 ≤ edge 181).trans big)
  obtain ⟨y,ay,by'⟩ := growth 3 _ _ (by decide) q
    ((by decide +kernel : uEdge 0 ≤ edge 181).trans big)
  have w : Within wide (2^x) (3^y) :=
    ⟨ratio p (ax.trans by') (by decide +kernel), ratio q (ay.trans bx) (by decide +kernel)⟩
  rw [show pEdge 0*2=pEdge 32 by decide +kernel] at bx
  rw [show uEdge 0*3=uEdge 20 by decide +kernel] at by'
  obtain ⟨i,hi,pi,qi⟩ := tiles pEdge 31 _ _ ax bx
  obtain ⟨j,hj,pj,qj⟩ := tiles uEdge 19 _ _ ay by'
  rw [← sz_red x] at pi qi
  rw [← sz_blue y] at pj qj
  refine ⟨x,y,i,j,hi,hj,⟨pn,bad,?_,?_,pi,qi⟩,⟨pn,bad,?_,?_,pj,qj⟩,w⟩
  · exact (by decide : 0<16384)
  · exact (by decide +kernel : 0<6*binary)
  · exact (by decide : 0<16384)
  · exact (by decide +kernel : 0<6*ternary)

end Pen

namespace Pen
open OMA.S_oeis_a373421

/- Repeated ternary endpoint pairs can be grouped. A covering entry
uses the very same offsets with possibly wider bounds. -/
def wider (a b : Dip) :=
  Nat.beq a.m b.m && Nat.beq a.d b.d && Nat.ble b.K a.K &&
  Nat.ble a.T b.T && Nat.ble b.r a.r && Nat.ble a.s b.s &&
  Nat.ble a.t b.t && dipOK b

noncomputable def covers (a : Dip) : List Dip → Bool :=
  List.rec false fun b _ r => wider a b || r

lemma wider_ok {a b : Dip} {n U k t : ℕ}
    (h : West a n U k t) (q : wider a b) : West b n U k t := by
  simp only [wider,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at q
  obtain ⟨⟨⟨⟨⟨⟨⟨m,d⟩,l⟩,u⟩,r⟩,s⟩,v⟩,ok⟩ := q
  refine ⟨ok,(Nat.mul_le_mul_right U l).trans h.low,h.high.trans (Nat.mul_le_mul_right U u),
    ?_,(Nat.mul_le_mul_right U r).trans h.left,
    h.first.trans_le (Nat.mul_le_mul_right U s),
    h.second.trans_le (Nat.mul_le_mul_right U v),h.ck,h.ct,?_⟩
  · rw [← m,← d]
    exact h.diff
  · rw [← m]
    exact h.sq

lemma covers_ok {a : Dip} {u : List Dip} {n U k t : ℕ}
    (h : West a n U k t) (q : covers a u) : ∃ b∈u, West b n U k t := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    change (wider a b || covers a u)=true at q
    rcases Bool.or_eq_true_iff.mp q with q|q
    · exact ⟨b,List.mem_cons_self,wider_ok h q⟩
    obtain ⟨c,hc,z⟩ := ih q
    exact ⟨c,List.mem_cons_of_mem _ hc,z⟩

def reservoirs : List Dip :=
  [⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10164464092049315386848245746011076957616773520256774366,10225329146492724461020989732514137298680347014390048464,60783326465030473120998358591496173125133637146522875,70211763243434539908743978571035183477877138618095731,9629041816242451187484888489741968019823150439053129⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10167740976854467455337938018421044503362229675905550502,10225329146492724461020989732514137298680347014390048464,60783326465030473120998358591496173125133637146522875,62689074324495124918521409438424270962390302337585474,5015125945959609993481712755073941676991224187006838⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10179937786731773295051284454971159970708381596497332390,10225329146492724461020989732514137298680347014390048464,45336738551474874341074683305868432760000666650541814,62689074324495124918521409438424270962390302337585474,17252033254101058377577091877454359368849811203303523⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10183006401309254518767283437090782071159544928353159334,10225329146492724461020989732514137298680347014390048464,45136133513636489941335414795665475092921017683061541,47643696486616294938076271173202445931416629776564961,5316033502717186593090615520378378177610697638227249⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10191515227357497197591687517790214886978361739871562854,10225329146492724461020989732514137298680347014390048464,33801948875767771356066743969198366902920851020426087,70211763243434539908743978571035183477877138618095731,36710721924424345152286137367141253075575761048890054⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10194428013850965702915858426599074927640989433781586086,10225329146492724461020989732514137298680347014390048464,33601343837929386956327475458995409235841202052945813,62689074324495124918521409438424270962390302337585474,31695595978464735158804424612067311398584536861883216⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10205269622630793115994388592421399787504235585418725542,10225329146492724461020989732514137298680347014390048464,19960201264919247774057216765194287874425072264287214,62588771805575932718651775183322792128850477853845338,42528268021737492744724924163027025420885581105817986⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10207997280032998648186387687638841654571936324846127270,10225329146492724461020989732514137298680347014390048464,19859898746000055574187582510092809040885247780547078,47643696486616294938076271173202445931416629776564961,30291360713596044360629545040646607729026994089521301⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10210688224171835384647968223640697291606321487588395174,10225329146492724461020989732514137298680347014390048464,19859898746000055574187582510092809040885247780547078,20461713859515208773405388040701682042124194682987899,5817546097313147592438786795885772345309820056927932⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10215560680964769918252524648260559713077551268418041510,10225329146492724461020989732514137298680347014390048464,9729344335161643387354522744843446853362974922793265,70211763243434539908743978571035183477877138618095731,60783326465030473120998358591496173125133637146522876⟩,
   ⟨1446153693575399602344397119312713703670506220606592567,1577622211173163202557524130159324040367824967934464619,10215560680964769918252524648260559713077551268418041510,10225329146492724461020989732514137298680347014390048464,9729344335161643387354522744843446853362974922793265,14644167762202061180966601244815909696814374626059967,5115428464878802193351347010175420510531048670746975⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10218149824514519700762898789423990860333220329671395494,10225329146492724461020989732514137298680347014390048464,9528739297323258987615254234640489186283325955312992,62588771805575932718651775183322792128850477853845338,55366990443394094328038108816016316113983115024555491⟩,
   ⟨1446153693575399602344397119312713703670506220606592567,1577622211173163202557524130159324040367824967934464619,10218149824514519700762898789423990860333220329671395494,10225329146492724461020989732514137298680347014390048464,9528739297323258987615254234640489186283325955312992,13641142573010139182270258693801121361416129788658600,6419361210828300791656592326494645346548766959368753⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1577622211173163202557524130159324040367824967934464619,10220704119146306134201039688832002265799453120868157606,10225329146492724461020989732514137298680347014390048464,9629041816242451187484888489741968019823150439053128,20562016378434400973275022295803160875664019166728036,15847797989232367579402212306033655699292268430941608⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10227786810096588512388258936821612957989439131126630566,10225329146492724461020989732514137298680347014390048464,0,62488469286656740518782140928221313295310653370105201,64895729740717353315653363050656805300266440979868483⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10230211394454104541003369243681561284271839788395432102,10225329146492724461020989732514137298680347014390048464,0,47743999005535487137945905428303924764956454260305097,52558519913656712731688349673174908774868029479831662⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10232603344799737195635885275683210739413515488610781350,10225329146492724461020989732514137298680347014390048464,19960201264919247774057216765194287874425072264287214,20562016378434400973275022295803160875664019166728036,27783797740616239363888688663109636890531381996017883⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10236934417504567892173268764234199558499053071570466982,10225329146492724461020989732514137298680347014390048464,0,41826150389303147345637484377316673586106809719637029,53360940065010250330645423713986739443186625349752756⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,10239235878437678809960268000823916133837425570462337190,10225329146492724461020989732514137298680347014390048464,0,21063528973030361972623193571310555043363141585428720,34905276583878885554632720775314634071858920341567592⟩,
   ⟨2234964799161981203623159184392375723854418704573824877,2366433316759744803836286195238986060551737451901696928,10849759519856587925682103964415904501443675083831416062,10955709799813633351093917570550861391443228943989337640,106721880130020500661290847427973478886373250699505510,108226417913808383659335361254495661389470617955607563,2607865491898997196610490632638449672035436577243556⟩,
   ⟨2234964799161981203623159184392375723854418704573824877,2366433316759744803836286195238986060551737451901696928,10853643235181212599447665176161051222327178675711447038,10955709799813633351093917570550861391443228943989337640,106721880130020500661290847427973478886373250699505510,108226417913808383659335361254495661389470617955607563,6519663729747492991526226581596124180088591443108890⟩,
   ⟨2234964799161981203623159184392375723854418704573824877,2366433316759744803836286195238986060551737451901696928,10857474677128892249604876525273068330526527862506590206,10955709799813633351093917570550861391443228943989337640,106721880130020500661290847427973478886373250699505510,106822182648939692861160481683074957719913075183245648,8926924183808105788397448704031616185044379052872172⟩,
   ⟨2103496281564217603410032173545765387157099957245952825,2234964799161981203623159184392375723854418704573824877,10868098713554315816885705397257484368811506877894299646,10955709799813633351093917570550861391443228943989337640,87564099016454790486190704703591021680266774305139389,96892233275939665074066690428028553199470451292972109,9227831740565682388006351469336052685663852504092582⟩,
   ⟨2103496281564217603410032173545765387157099957245952825,2234964799161981203623159184392375723854418704573824877,10871735590090589859808370857547406858235107863797501950,10955709799813633351093917570550861391443228943989337640,87463796497535598286321070448489542846726949821399253,93181040075929553678890222989273836358496945394587049,9127529221646490188136717214234573852124028020352445⟩,
   ⟨1577622211173163202557524130159324040367824967934464619,1972027763966454003196905162699155050459781209918080774,11625225398691133166994101422084525143142537379455352718,11686090453134542241166845408587585484206110873588626816,60783326465030473120998358591496173125133637146522875,96190115643505319674979250642318201364691679906791152,35507091697394038753850526305923507073097867244008413⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12355606052012042057067029260121249235905419309054641894,12416471106455451131239773246624309576968992803187915992,60783326465030473120998358591496173125133637146522875,70211763243434539908743978571035183477877138618095731,9629041816242451187484888489741968019823150439053129⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12358882936817194125556721532531216781650875464703418030,12416471106455451131239773246624309576968992803187915992,60783326465030473120998358591496173125133637146522875,62689074324495124918521409438424270962390302337585474,5015125945959609993481712755073941676991224187006838⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12371079746694499965270067969081332248997027385295199918,12416471106455451131239773246624309576968992803187915992,45336738551474874341074683305868432760000666650541814,62689074324495124918521409438424270962390302337585474,17252033254101058377577091877454359368849811203303523⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12374148361271981188986066951200954349448190717151026862,12416471106455451131239773246624309576968992803187915992,45136133513636489941335414795665475092921017683061541,47643696486616294938076271173202445931416629776564961,5316033502717186593090615520378378177610697638227249⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12382657187320223867810471031900387165267007528669430382,12416471106455451131239773246624309576968992803187915992,33801948875767771356066743969198366902920851020426087,70211763243434539908743978571035183477877138618095731,36710721924424345152286137367141253075575761048890054⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12385569973813692373134641940709247205929635222579453614,12416471106455451131239773246624309576968992803187915992,33601343837929386956327475458995409235841202052945813,62689074324495124918521409438424270962390302337585474,31695595978464735158804424612067311398584536861883216⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12396411582593519786213172106531572065792881374216593070,12416471106455451131239773246624309576968992803187915992,19960201264919247774057216765194287874425072264287214,62588771805575932718651775183322792128850477853845338,42528268021737492744724924163027025420885581105817986⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12399139239995725318405171201749013932860582113643994798,12416471106455451131239773246624309576968992803187915992,19859898746000055574187582510092809040885247780547078,47643696486616294938076271173202445931416629776564961,30291360713596044360629545040646607729026994089521301⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12401830184134562054866751737750869569894967276386262702,12416471106455451131239773246624309576968992803187915992,19859898746000055574187582510092809040885247780547078,20461713859515208773405388040701682042124194682987899,5817546097313147592438786795885772345309820056927932⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1577622211173163202557524130159324040367824967934464619,12406702640927496588471308162370731991366197057215909038,12416471106455451131239773246624309576968992803187915992,9729344335161643387354522744843446853362974922793265,70211763243434539908743978571035183477877138618095731,60783326465030473120998358591496173125133637146522876⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12409291784477246370981682303534163138621866118469263022,12416471106455451131239773246624309576968992803187915992,9528739297323258987615254234640489186283325955312992,62588771805575932718651775183322792128850477853845338,55366990443394094328038108816016316113983115024555491⟩,
   ⟨1446153693575399602344397119312713703670506220606592567,1577622211173163202557524130159324040367824967934464619,12409291784477246370981682303534163138621866118469263022,12416471106455451131239773246624309576968992803187915992,9528739297323258987615254234640489186283325955312992,13641142573010139182270258693801121361416129788658600,6419361210828300791656592326494645346548766959368753⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1577622211173163202557524130159324040367824967934464619,12411846079109032804419823202942174544088098909666025134,12416471106455451131239773246624309576968992803187915992,9629041816242451187484888489741968019823150439053128,20562016378434400973275022295803160875664019166728036,15847797989232367579402212306033655699292268430941608⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12418928770059315182607042450931785236278084919924498094,12416471106455451131239773246624309576968992803187915992,0,62488469286656740518782140928221313295310653370105201,64895729740717353315653363050656805300266440979868483⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12421353354416831211222152757791733562560485577193299630,12416471106455451131239773246624309576968992803187915992,0,47743999005535487137945905428303924764956454260305097,52558519913656712731688349673174908774868029479831662⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12423745304762463865854668789793383017702161277408648878,12416471106455451131239773246624309576968992803187915992,19960201264919247774057216765194287874425072264287214,20562016378434400973275022295803160875664019166728036,27783797740616239363888688663109636890531381996017883⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12428076377467294562392052278344371836787698860368334510,12416471106455451131239773246624309576968992803187915992,0,41826150389303147345637484377316673586106809719637029,53360940065010250330645423713986739443186625349752756⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12430377838400405480179051514934088412126071359260204718,12416471106455451131239773246624309576968992803187915992,0,21063528973030361972623193571310555043363141585428720,34905276583878885554632720775314634071858920341567592⟩,
   ⟨3681118492737380805967556303705089427524924925180417444,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12462892190502824855848889373504558616243817031909590064,0,21163831491949554172492827826412033876902966069168856,157374652184212561595456146254220289823984614988274574⟩,
   ⟨3681118492737380805967556303705089427524924925180417444,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12472098034235268526996886319863424917597307027477070896,9027226702727297988267082959133095018584203536612308,12838722421656601583313184652989290693097533918737506,157374652184212561595456146254220289823984614988274574⟩,
   ⟨3418181457541853605541302282011868754130287430524673341,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12497624512379996563470098561961723365053757462032281456,0,55868503037990055327386280091523710281682237443256175,157374652184212561595456146254220289823984614988274574⟩,
   ⟨3418181457541853605541302282011868754130287430524673341,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12506362871860402079442611288388303487041640543762351152,8626016627050529188788545938727179684424905601651761,47142183892020333938728099897695051763717507357864277,157374652184212561595456146254220289823984614988274574⟩,
   ⟨3286712939944090005328175271165258417432968683196801290,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12538887698199884318678201785855278066631378998673769520,0,97092838313778049473805958938231510866550100260452382,157374652184212561595456146254220289823984614988274574⟩,
   ⟨3286712939944090005328175271165258417432968683196801290,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12547070670406500915254199071507603667834481216955974704,8124504032454568189440374663219785516725783182951077,87865006573212367085799607468895458180886247756359801,157374652184212561595456146254220289823984614988274574⟩,
   ⟨3155244422346326405115048260318648080735649935868929238,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12569760873201814725452609953372757843351326047671717424,0,127986014140889247033653309509486991596816041252414504,157374652184212561595456146254220289823984614988274574⟩,
   ⟨3023775904748562804901921249472037744038331188541057186,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12577528303851064072983732376863051285118333231431779376,7622991437858607190092203387712391349026660764250393,118356972324646795846168421019745023576992890813361375,157374652184212561595456146254220289823984614988274574⟩,
   ⟨2892307387150799204688794238625427407341012441213185135,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12606439260597270507859812819055917578086989635797484592,7322083881101030590483300622407954848407187313029983,164696736065313592185939446876628244672391802301304557,157374652184212561595456146254220289823984614988274574⟩,
   ⟨3155244422346326405115048260318648080735649935868929238,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12613713013669818593705143739635762556934191607603889200,14644167762202061180966601244815909696814374626059966,154465879135555987799236752856277403651329704959810608,157374652184212561595456146254220289823984614988274574⟩,
   ⟨2760838869553035604475667227778817070643693693885313083,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12633882082821208647214842301293677379615831457128993840,34804974064959693354763086520213155238319095857827455,192079323730253062750349598519331966228763886362361892,157374652184212561595456146254220289823984614988274574⟩,
   ⟨2892307387150799204688794238625427407341012441213185135,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12640786465620541400575840011062827105630948953804604464,41625545351464762945898215867113715919027160752156754,180143323978869190965863122162255985037524772797285618,157374652184212561595456146254220289823984614988274574⟩,
   ⟨2629370351955272004262540216932206733946374946557441032,3944055527932908006393810325398310100919562419836161548,12599066269785678353758005206133490600159713285587738286,12659931324229087427930749192636550941223286779721012384,60783326465030473120998358591496173125133637146522875,182249676876172227163125441519387040541861086955828490,157374652184212561595456146254220289823984614988274574⟩,
   ⟨2760838869553035604475667227778817070643693693885313083,3812587010335144406180683314551699764222243672508289496,12599066269785678353758005206133490600159713285587738286,12666485093839391564910133737456486032714199091018564656,67403292713697158312394219428193776138762053073371901,171015794757222700777726404948021411185400744776933173,156471929513939831796629437958306980322126194634613343⟩,
   ⟨3155244422346326405115048260318648080735649935868929238,3286712939944090005328175271165258417432968683196801290,12599066269785678353758005206133490600159713285587738286,12672950652126100974550427889083014902800600843735368752,134004165276040779025831364815575721609205510276822708,135308098021990277624136610131894946445223228565444487,140824736562545848616966494162476282289913575171152009⟩,
   ⟨3286712939944090005328175271165258417432968683196801290,3418181457541853605541302282011868754130287430524673341,12599066269785678353758005206133490600159713285587738286,12672950652126100974550427889083014902800600843735368752,134004165276040779025831364815575721609205510276822708,136612030767939776222441855448214171281240946854066265,152058618681495375002365530733841911646373917350047326⟩,
   ⟨3418181457541853605541302282011868754130287430524673341,3549649975139617205754429292858479090827606177852545393,12599066269785678353758005206133490600159713285587738286,12672950652126100974550427889083014902800600843735368752,134004165276040779025831364815575721609205510276822708,137715358476050890421007832254330438450179016175207769,154465879135555987799236752856277403651329704959810608⟩,
   ⟨3549649975139617205754429292858479090827606177852545393,3681118492737380805967556303705089427524924925180417444,12599066269785678353758005206133490600159713285587738286,12672950652126100974550427889083014902800600843735368752,134004165276040779025831364815575721609205510276822708,138718383665242812419704174805345226785577261012609137,155468904324747909797933095407292191986727949797211976⟩,
   ⟨3681118492737380805967556303705089427524924925180417444,3812587010335144406180683314551699764222243672508289496,12599066269785678353758005206133490600159713285587738286,12672950652126100974550427889083014902800600843735368752,73822653924525459104050811754688421485310820032740654,74223864000202227903529348775094336819470117967701202,156471929513939831796629437958306980322126194634613343⟩,
   ⟨2629370351955272004262540216932206733946374946557441032,3681118492737380805967556303705089427524924925180417444,12599066269785678353758005206133490600159713285587738286,12690878713594003244336826610556716967406502932202128432,91776804811060862880715343417853132688939402622225133,164195223470717631186591275601120850504692679882603874,155468904324747909797933095407292191986727949797211976⟩,
   ⟨2892307387150799204688794238625427407341012441213185135,3549649975139617205754429292858479090827606177852545393,12599066269785678353758005206133490600159713285587738286,12697015942748965691768824574795961168308829595913782320,127183593989535709434696235468675160928497445382493409,160183122713949943191805905397061697163099700532998403,154465879135555987799236752856277403651329704959810608⟩,
   ⟨2497901834357508404049413206085596397249056199229568980,3418181457541853605541302282011868754130287430524673341,12599066269785678353758005206133490600159713285587738286,12714033594845451049417632736194826799946463218950589360,114946686681394261050600856346294743236638858366196724,162289475611252979389068224754192752667436014691541275,152058618681495375002365530733841911646373917350047326⟩,
   ⟨2760838869553035604475667227778817070643693693885313083,3418181457541853605541302282011868754130287430524673341,12599066269785678353758005206133490600159713285587738286,12719859167832388060065974553812546881271718606770635824,120764232778707408643039643142180515581948678423124656,151958316162576182802495896478740432812834092866307189,152058618681495375002365530733841911646373917350047326⟩,
   ⟨2892307387150799204688794238625427407341012441213185135,3155244422346326405115048260318648080735649935868929238,12599066269785678353758005206133490600159713285587738286,12741542385392042886223034885457196600998210910044914736,143934114649040806812925156070622126129648134167096247,144335324724717575612403693091028041463807432102056796,113341846378687185852686708264671081900001666626354537⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12903391542002723724621725138648792305477580756254108776,0,9428436778404066787745619979539010352743501471572856,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12906668426807875793111417411058759851223036911902884912,3209680605414150395828296163247322673274383479684376,5015125945959609993481712755073941676991224187006838,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12918865236685181632824763847608875318569188832494666800,0,17252033254101058377577091877454359368849811203303523,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12921933851262662856540762829728497419020352164350493744,2908773048656573796219393397942886172654910028463965,5316033502717186593090615520378378177610697638227249,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12930442677310905535365166910427930234839168975868897264,0,36409814367666768552677234601836816574956287597669644,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12933355463804374040689337819236790275501796669778920496,2708168010818189396480124887739928505575261060983692,31695595978464735158804424612067311398584536861883216,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12944197072584201453767867985059115135365042821416059952,0,42528268021737492744724924163027025420885581105817986,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12946924729986406985959867080276557002432743560843461680,2607865491898997196610490632638449672035436577243555,30291360713596044360629545040646607729026994089521301,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12949615674125243722421447616278412639467128723585729584,5316033502717186593090615520378378177610697638227248,5817546097313147592438786795885772345309820056927932,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1577622211173163202557524130159324040367824967934464619,12964256596446132798794469125151852646541154250387382874,12954488130918178256026004040898275060938358504415375920,0,60482418908272896521389455826191736624514163695302466,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1577622211173163202557524130159324040367824967934464619,12964256596446132798794469125151852646541154250387382874,12957077274467928038536378182061706208194027565668729904,2407260454060612796871222122435492004955787609763282,55366990443394094328038108816016316113983115024555491,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1577622211173163202557524130159324040367824967934464619,12964256596446132798794469125151852646541154250387382874,12959631569099714471974519081469717613660260356865492016,5015125945959609993481712755073941676991224187006837,15847797989232367579402212306033655699292268430941608,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12966714260049996850161738329459328305850246367123964976,2407260454060612796871222122435492004955787609763282,64895729740717353315653363050656805300266440979868483,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12969138844407512878776848636319276632132647024392766512,4814520908121225593742444244870984009911575219526564,52558519913656712731688349673174908774868029479831662,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12971530794753145533409364668320926087274322724608115760,27282285146020278364540517387602242722832259577317198,27783797740616239363888688663109636890531381996017883,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12975861867457976229946748156871914906359860307567801392,11534789675707102985007939336670065857079815630115727,53360940065010250330645423713986739443186625349752756,70211763243434539908743978571035183477877138618095731⟩,
   ⟨1314685175977636002131270108466103366973187473278720516,1446153693575399602344397119312713703670506220606592567,12964256596446132798794469125151852646541154250387382874,12978163328391087147733747393461631481698232806459671600,13841747610848523582009527204004079028495778756138872,34905276583878885554632720775314634071858920341567592,70211763243434539908743978571035183477877138618095731⟩,
   ⟨2234964799161981203623159184392375723854418704573824877,2366433316759744803836286195238986060551737451901696928,13040901479819314595900887478526076779732320872629283590,13146851759776360021312701084661033669731874732787205168,106721880130020500661290847427973478886373250699505510,108226417913808383659335361254495661389470617955607563,2507562972979804996740856377536970838495612093503419⟩,
   ⟨2234964799161981203623159184392375723854418704573824877,2366433316759744803836286195238986060551737451901696928,13044785195143939269666448690271223500615824464509314566,13146851759776360021312701084661033669731874732787205168,106721880130020500661290847427973478886373250699505510,108226417913808383659335361254495661389470617955607563,6419361210828300791656592326494645346548766959368753⟩,
   ⟨2234964799161981203623159184392375723854418704573824877,2366433316759744803836286195238986060551737451901696928,13048616637091618919823660039383240608815173651304457734,13146851759776360021312701084661033669731874732787205168,106721880130020500661290847427973478886373250699505510,106822182648939692861160481683074957719913075183245648,8826621664888913588527814448930137351504554569132035⟩,
   ⟨2103496281564217603410032173545765387157099957245952825,2234964799161981203623159184392375723854418704573824877,13059240673517042487104488911367656647100152666692167174,13146851759776360021312701084661033669731874732787205168,87564099016454790486190704703591021680266774305139389,96791930757020472874197056172927074365930626809231972,9227831740565682388006351469336052685663852504092582⟩,
   ⟨2103496281564217603410032173545765387157099957245952825,2234964799161981203623159184392375723854418704573824877,13062877550053316530027154371657579136523753652595369478,13146851759776360021312701084661033669731874732787205168,87463796497535598286321070448489542846726949821399253,93181040075929553678890222989273836358496945394587049,9127529221646490188136717214234573852124028020352445⟩]

noncomputable def archiveScan (i : ℕ) :=
  confirm (fun a => confirm (bridge a) reservoirs) (ridges (front i))

end Pen

namespace Pen

noncomputable def vetted (i : ℕ) := eastOK i && archiveScan i
noncomputable def ware (j : ℕ) :=
  westOK j && confirm (fun u => covers u.data reservoirs) (lakes (rear j))

def SoundRows (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → f i = true

lemma chartRows (f : ℕ → Bool) (a b : ℕ)
    (h : allTo (fun i => f (a+i)) (b-a)) : SoundRows f a b := by
  intro i hi ht
  have r := allTo_ok h (i:=i-a) (by omega)
  rwa [Nat.add_sub_of_le hi] at r

lemma SoundRows.join {f : ℕ → Bool} {a b c : ℕ} (h : SoundRows f a b) (g : SoundRows f b c) :
    SoundRows f a c := by
  intro i lo hi
  rcases le_or_gt b i with q|q
  · exact g i q hi
  · exact h i lo q


end Pen

namespace Pen
open OMA.S_oeis_a373421

variable {p q n i j x y k t : ℕ} {f g u v : Level → ℕ}

lemma unison (W : Region n (rear j).c (blue y)) (ep : eastOK i) (wp : westOK j)
    (A : At n p (red x) (front i).w k) (B : At n p (blue y) (rear j).w t)
    (l : lifted n k) (r : lifted n t) (h : excess n k<radius n) (z : excess n t<radius n) :
    k=t := by
  simp only [eastOK,westOK,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ep wp
  have b0 : 54 ≤ (front i).w.b+(red x).b :=
    ep.1.1.2.ge.trans (Nat.le_add_right _ _)
  have bb : (front i).w.b+(red x).b≤(rear j).w.b+(blue y).b := by
    change (front i).w.b+0 ≤ (rear j).w.b+y
    rw [ep.1.1.2,add_zero]
    exact wp.1.1.2.trans (Nat.le_add_right _ _)
  have room : 4*(2^64*3^((rear j).w.b+(blue y).b))≤radius n := by
    change 4*(2^64*3^((rear j).w.b+y))≤radius n
    rw [pow_add,← mul_assoc (2^64),← mul_assoc 4,← sz_blue y]
    exact (Nat.mul_le_mul_right _ wp.1.2).trans W.lo
  exact stationary W.pos W.bad b0 bb room A B l r h z

set_option maxHeartbeats 2400000 in
lemma combine (hi : i<32) (hj : j<20) (E : Region n (front i).c (red x))
    (W : Region n (rear j).c (blue y)) (ep : eastOK i) (supply : ware j) (crs : archiveScan i)
    (s : Within wide (2^x) (3^y))
    (F : ∀ a, At n p (red x) a (f a)) (G : ∀ a, At n q (red x) a (g a))
    (U : ∀ a, At n p (blue y) a (u a)) (V : ∀ a, At n q (blue y) a (v a))
    (pq : p≠q) (ord : u (rear j).v ≤ v (rear j).v) : False := by
  rw [ware,Bool.and_eq_true] at supply
  have wp := supply.1
  obtain ⟨e,c,hc,ce⟩ := eastern hi E ep F G pq
  obtain ⟨w,d,hd,dw⟩ := western hj W wp U V pq ord
  have a := unison W ep wp (F _) (U _) e.left w.left e.lo w.lo
  have b := unison W ep wp (G _) (V _) e.right w.right e.hi w.hi
  rw [← a,← b] at dw
  have qq : covers d.data reservoirs := confirm_ok (f:=fun u : Basin => covers u.data reservoirs)
    (x:=d) supply.2 hd
  obtain ⟨b',yy,dw'⟩ := covers_ok (u:=reservoirs) dw qq
  unfold archiveScan at crs
  have hh : confirm (bridge c) reservoirs :=
    confirm_ok (f:=fun a => confirm (bridge a) reservoirs) (x:=c) crs hc
  have bb := confirm_ok hh yy
  exact E.bad (bridge_ok ce dw' e.left e.right s bb)

lemma bands (rel : relevant n) (bad : ¬ IsRepresentable n) (big : edge 181≤radius n)
    (east : SoundRows vetted 0 32) (west : SoundRows ware 0 20) : False := by
  obtain ⟨x,y,i,j,hi,hj,E,W,s⟩ := scales rel bad big
  have ep := east i (by omega) hi
  rw [vetted,Bool.and_eq_true] at ep
  have wp := west j (by omega) hj
  obtain ⟨f,F⟩ := roots n 0 (by decide)
  obtain ⟨g,G⟩ := roots n 1 (by decide)
  let f1 := fun a : Level => f (a.a+x) a.b
  let g1 := fun a : Level => g (a.a+x) a.b
  let f2 := fun a : Level => f a.a (a.b+y)
  let g2 := fun a : Level => g a.a (a.b+y)
  have F1 : ∀ a, At n 0 (red x) a (f1 a) := fun _ => F _ _
  have G1 : ∀ a, At n 1 (red x) a (g1 a) := fun _ => G _ _
  have F2 : ∀ a, At n 0 (blue y) a (f2 a) := fun _ => F _ _
  have G2 : ∀ a, At n 1 (blue y) a (g2 a) := fun _ => G _ _
  rcases le_total (f2 (rear j).v) (g2 (rear j).v) with ord|ord
  · exact combine hi hj E W ep.1 wp ep.2 s F1 G1 F2 G2 (by decide) ord
  · exact combine hi hj E W ep.1 wp ep.2 s G1 F1 G2 F2 (by decide) ord

lemma terminal (finite : Done 8 181) (east : SoundRows vetted 0 32) (west : SoundRows ware 0 20) :
    OMA.R_oeis_a373421_R1_H2_R1_H2_R1.H2 := by
  intro n lo z
  have rel : relevant n := ⟨lo,z⟩
  by_contra bad
  rcases lt_or_ge (radius n) (edge 181) with c|c
  · refine finite n rel bad ?_ c
    have x : 24*98000 < edge 8 ^ 2 → False := by decide +kernel
    by_contra! r
    have y := (rad_le n).trans_lt
      (Nat.pow_lt_pow_left r (by decide : 2≠0))
    exact x (lt_trans (by omega) y)
  exact bands rel bad c east west

end Pen

namespace Pen

set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 30000 in
theorem assembled :
    SoundRows ware 0 20 ∧ SoundRows vetted 0 32 ∧ Done 8 181 := by
  refine ⟨?_,?_,?_⟩
  · refine (SoundRows.join (b:=10) (SoundRows.join (b:=5) (SoundRows.join (b:=2) (SoundRows.join (b:=1) ?_ ?_)
          (SoundRows.join (b:=3) ?_ (SoundRows.join (b:=4) ?_ ?_)))
         (SoundRows.join (b:=7) (SoundRows.join (b:=6) ?_ ?_)
          (SoundRows.join (b:=8) ?_ (SoundRows.join (b:=9) ?_ ?_))))
        (SoundRows.join (b:=15) (SoundRows.join (b:=12) (SoundRows.join (b:=11) ?_ ?_)
          (SoundRows.join (b:=13) ?_ (SoundRows.join (b:=14) ?_ ?_)))
         (SoundRows.join (b:=17) (SoundRows.join (b:=16) ?_ ?_)
          (SoundRows.join (b:=18) ?_ (SoundRows.join (b:=19) ?_ ?_)))))
    · exact chartRows ware 0 1 (by decide +kernel)
    · exact chartRows ware 1 2 (by decide +kernel)
    · exact chartRows ware 2 3 (by decide +kernel)
    · exact chartRows ware 3 4 (by decide +kernel)
    · exact chartRows ware 4 5 (by decide +kernel)
    · exact chartRows ware 5 6 (by decide +kernel)
    · exact chartRows ware 6 7 (by decide +kernel)
    · exact chartRows ware 7 8 (by decide +kernel)
    · exact chartRows ware 8 9 (by decide +kernel)
    · exact chartRows ware 9 10 (by decide +kernel)
    · exact chartRows ware 10 11 (by decide +kernel)
    · exact chartRows ware 11 12 (by decide +kernel)
    · exact chartRows ware 12 13 (by decide +kernel)
    · exact chartRows ware 13 14 (by decide +kernel)
    · exact chartRows ware 14 15 (by decide +kernel)
    · exact chartRows ware 15 16 (by decide +kernel)
    · exact chartRows ware 16 17 (by decide +kernel)
    · exact chartRows ware 17 18 (by decide +kernel)
    · exact chartRows ware 18 19 (by decide +kernel)
    · exact chartRows ware 19 20 (by decide +kernel)
  · refine (SoundRows.join (b:=16) (SoundRows.join (b:=8) (SoundRows.join (b:=4) (SoundRows.join (b:=2) (SoundRows.join (b:=1) ?_ ?_)
           (SoundRows.join (b:=3) ?_ ?_))
          (SoundRows.join (b:=6) (SoundRows.join (b:=5) ?_ ?_)
           (SoundRows.join (b:=7) ?_ ?_)))
         (SoundRows.join (b:=12) (SoundRows.join (b:=10) (SoundRows.join (b:=9) ?_ ?_)
           (SoundRows.join (b:=11) ?_ ?_))
          (SoundRows.join (b:=14) (SoundRows.join (b:=13) ?_ ?_)
           (SoundRows.join (b:=15) ?_ ?_))))
        (SoundRows.join (b:=24) (SoundRows.join (b:=20) (SoundRows.join (b:=18) (SoundRows.join (b:=17) ?_ ?_)
           (SoundRows.join (b:=19) ?_ ?_))
          (SoundRows.join (b:=22) (SoundRows.join (b:=21) ?_ ?_)
           (SoundRows.join (b:=23) ?_ ?_)))
         (SoundRows.join (b:=28) (SoundRows.join (b:=26) (SoundRows.join (b:=25) ?_ ?_)
           (SoundRows.join (b:=27) ?_ ?_))
          (SoundRows.join (b:=30) (SoundRows.join (b:=29) ?_ ?_)
           (SoundRows.join (b:=31) ?_ ?_)))))
    · exact chartRows vetted 0 1 (by decide +kernel)
    · exact chartRows vetted 1 2 (by decide +kernel)
    · exact chartRows vetted 2 3 (by decide +kernel)
    · exact chartRows vetted 3 4 (by decide +kernel)
    · exact chartRows vetted 4 5 (by decide +kernel)
    · exact chartRows vetted 5 6 (by decide +kernel)
    · exact chartRows vetted 6 7 (by decide +kernel)
    · exact chartRows vetted 7 8 (by decide +kernel)
    · exact chartRows vetted 8 9 (by decide +kernel)
    · exact chartRows vetted 9 10 (by decide +kernel)
    · exact chartRows vetted 10 11 (by decide +kernel)
    · exact chartRows vetted 11 12 (by decide +kernel)
    · exact chartRows vetted 12 13 (by decide +kernel)
    · exact chartRows vetted 13 14 (by decide +kernel)
    · exact chartRows vetted 14 15 (by decide +kernel)
    · exact chartRows vetted 15 16 (by decide +kernel)
    · exact chartRows vetted 16 17 (by decide +kernel)
    · exact chartRows vetted 17 18 (by decide +kernel)
    · exact chartRows vetted 18 19 (by decide +kernel)
    · exact chartRows vetted 19 20 (by decide +kernel)
    · exact chartRows vetted 20 21 (by decide +kernel)
    · exact chartRows vetted 21 22 (by decide +kernel)
    · exact chartRows vetted 22 23 (by decide +kernel)
    · exact chartRows vetted 23 24 (by decide +kernel)
    · exact chartRows vetted 24 25 (by decide +kernel)
    · exact chartRows vetted 25 26 (by decide +kernel)
    · exact chartRows vetted 26 27 (by decide +kernel)
    · exact chartRows vetted 27 28 (by decide +kernel)
    · exact chartRows vetted 28 29 (by decide +kernel)
    · exact chartRows vetted 29 30 (by decide +kernel)
    · exact chartRows vetted 30 31 (by decide +kernel)
    · exact chartRows vetted 31 32 (by decide +kernel)
  · refine (Done.glue (b:=94) (Done.glue (b:=51) (Done.glue (b:=29) (Done.glue (b:=18) (Done.glue (b:=13) (Done.glue (b:=10) (Done.glue (b:=9) ?_ ?_)
             (Done.glue (b:=11) ?_ (Done.glue (b:=12) ?_ ?_)))
            (Done.glue (b:=15) (Done.glue (b:=14) ?_ ?_)
             (Done.glue (b:=16) ?_ (Done.glue (b:=17) ?_ ?_))))
           (Done.glue (b:=23) (Done.glue (b:=20) (Done.glue (b:=19) ?_ ?_)
             (Done.glue (b:=21) ?_ (Done.glue (b:=22) ?_ ?_)))
            (Done.glue (b:=26) (Done.glue (b:=24) ?_ (Done.glue (b:=25) ?_ ?_))
             (Done.glue (b:=27) ?_ (Done.glue (b:=28) ?_ ?_)))))
          (Done.glue (b:=40) (Done.glue (b:=34) (Done.glue (b:=31) (Done.glue (b:=30) ?_ ?_)
             (Done.glue (b:=32) ?_ (Done.glue (b:=33) ?_ ?_)))
            (Done.glue (b:=37) (Done.glue (b:=35) ?_ (Done.glue (b:=36) ?_ ?_))
             (Done.glue (b:=38) ?_ (Done.glue (b:=39) ?_ ?_))))
           (Done.glue (b:=45) (Done.glue (b:=42) (Done.glue (b:=41) ?_ ?_)
             (Done.glue (b:=43) ?_ (Done.glue (b:=44) ?_ ?_)))
            (Done.glue (b:=48) (Done.glue (b:=46) ?_ (Done.glue (b:=47) ?_ ?_))
             (Done.glue (b:=49) ?_ (Done.glue (b:=50) ?_ ?_))))))
         (Done.glue (b:=72) (Done.glue (b:=61) (Done.glue (b:=56) (Done.glue (b:=53) (Done.glue (b:=52) ?_ ?_)
             (Done.glue (b:=54) ?_ (Done.glue (b:=55) ?_ ?_)))
            (Done.glue (b:=58) (Done.glue (b:=57) ?_ ?_)
             (Done.glue (b:=59) ?_ (Done.glue (b:=60) ?_ ?_))))
           (Done.glue (b:=66) (Done.glue (b:=63) (Done.glue (b:=62) ?_ ?_)
             (Done.glue (b:=64) ?_ (Done.glue (b:=65) ?_ ?_)))
            (Done.glue (b:=69) (Done.glue (b:=67) ?_ (Done.glue (b:=68) ?_ ?_))
             (Done.glue (b:=70) ?_ (Done.glue (b:=71) ?_ ?_)))))
          (Done.glue (b:=83) (Done.glue (b:=77) (Done.glue (b:=74) (Done.glue (b:=73) ?_ ?_)
             (Done.glue (b:=75) ?_ (Done.glue (b:=76) ?_ ?_)))
            (Done.glue (b:=80) (Done.glue (b:=78) ?_ (Done.glue (b:=79) ?_ ?_))
             (Done.glue (b:=81) ?_ (Done.glue (b:=82) ?_ ?_))))
           (Done.glue (b:=88) (Done.glue (b:=85) (Done.glue (b:=84) ?_ ?_)
             (Done.glue (b:=86) ?_ (Done.glue (b:=87) ?_ ?_)))
            (Done.glue (b:=91) (Done.glue (b:=89) ?_ (Done.glue (b:=90) ?_ ?_))
             (Done.glue (b:=92) ?_ (Done.glue (b:=93) ?_ ?_)))))))
        (Done.glue (b:=137) (Done.glue (b:=115) (Done.glue (b:=104) (Done.glue (b:=99) (Done.glue (b:=96) (Done.glue (b:=95) ?_ ?_)
             (Done.glue (b:=97) ?_ (Done.glue (b:=98) ?_ ?_)))
            (Done.glue (b:=101) (Done.glue (b:=100) ?_ ?_)
             (Done.glue (b:=102) ?_ (Done.glue (b:=103) ?_ ?_))))
           (Done.glue (b:=109) (Done.glue (b:=106) (Done.glue (b:=105) ?_ ?_)
             (Done.glue (b:=107) ?_ (Done.glue (b:=108) ?_ ?_)))
            (Done.glue (b:=112) (Done.glue (b:=110) ?_ (Done.glue (b:=111) ?_ ?_))
             (Done.glue (b:=113) ?_ (Done.glue (b:=114) ?_ ?_)))))
          (Done.glue (b:=126) (Done.glue (b:=120) (Done.glue (b:=117) (Done.glue (b:=116) ?_ ?_)
             (Done.glue (b:=118) ?_ (Done.glue (b:=119) ?_ ?_)))
            (Done.glue (b:=123) (Done.glue (b:=121) ?_ (Done.glue (b:=122) ?_ ?_))
             (Done.glue (b:=124) ?_ (Done.glue (b:=125) ?_ ?_))))
           (Done.glue (b:=131) (Done.glue (b:=128) (Done.glue (b:=127) ?_ ?_)
             (Done.glue (b:=129) ?_ (Done.glue (b:=130) ?_ ?_)))
            (Done.glue (b:=134) (Done.glue (b:=132) ?_ (Done.glue (b:=133) ?_ ?_))
             (Done.glue (b:=135) ?_ (Done.glue (b:=136) ?_ ?_))))))
         (Done.glue (b:=159) (Done.glue (b:=148) (Done.glue (b:=142) (Done.glue (b:=139) (Done.glue (b:=138) ?_ ?_)
             (Done.glue (b:=140) ?_ (Done.glue (b:=141) ?_ ?_)))
            (Done.glue (b:=145) (Done.glue (b:=143) ?_ (Done.glue (b:=144) ?_ ?_))
             (Done.glue (b:=146) ?_ (Done.glue (b:=147) ?_ ?_))))
           (Done.glue (b:=153) (Done.glue (b:=150) (Done.glue (b:=149) ?_ ?_)
             (Done.glue (b:=151) ?_ (Done.glue (b:=152) ?_ ?_)))
            (Done.glue (b:=156) (Done.glue (b:=154) ?_ (Done.glue (b:=155) ?_ ?_))
             (Done.glue (b:=157) ?_ (Done.glue (b:=158) ?_ ?_)))))
          (Done.glue (b:=170) (Done.glue (b:=164) (Done.glue (b:=161) (Done.glue (b:=160) ?_ ?_)
             (Done.glue (b:=162) ?_ (Done.glue (b:=163) ?_ ?_)))
            (Done.glue (b:=167) (Done.glue (b:=165) ?_ (Done.glue (b:=166) ?_ ?_))
             (Done.glue (b:=168) ?_ (Done.glue (b:=169) ?_ ?_))))
           (Done.glue (b:=175) (Done.glue (b:=172) (Done.glue (b:=171) ?_ ?_)
             (Done.glue (b:=173) ?_ (Done.glue (b:=174) ?_ ?_)))
            (Done.glue (b:=178) (Done.glue (b:=176) ?_ (Done.glue (b:=177) ?_ ?_))
             (Done.glue (b:=179) ?_ (Done.glue (b:=180) ?_ ?_))))))))
    · exact sheet 8
          [[4],
            [8],
            [11],
            [16],
            [21],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 9
          [[4,4681170951],
            [6],
            [10],
            [15,587400193],
            [20,4798546183,6576931079,4060479495],
            [25,2047213575],
            [32,5805375493,3372679425,436470529,5905712129,4731437323,1560739847]]
          (by decide +kernel)
    · exact sheet 10
          [[4,2718236689,487194625,352453889,620889345],
            [8,252051969],
            [11,6241452055],
            [16,3892707841,386073601],
            [22,14428798987,9999679495],
            [28,1292370177,14395244557,7080443915],
            [32,7483031813]]
          (by decide +kernel)
    · exact sheet 11
          [[4,6929318657],
            [7],
            [11],
            [16,1879572487],
            [21],
            [27,27951300619,2047410433],
            [32,12851937537,23387506177]]
          (by decide +kernel)
    · exact sheet 12
          [[4,13103399681,34259599367],
            [8,12214011137,39661862919,29679485185],
            [11,46641184775],
            [16,3355771905],
            [21,16995648513,32313507847,1057097217,46322483205],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 13
          [[4,5335418113,61505602561,38051315723],
            [7],
            [11],
            [16,76269748485],
            [21],
            [27,33974583553],
            [32,97744781317]]
          (by decide +kernel)
    · exact sheet 14
          [[4,111585657857,5403181057,2902787329,16794583301,172772426241],
            [7,91956510981,126098276357,61673766919,5133960961],
            [11,178694848517],
            [16,64878150145,62462231041,130543846657,990315521,537330689,158310531077,195874652167,161330429957,177201676295],
            [22,4546889217,8623752705,79524463617,186412302347,369493249],
            [27,25384714497,5234624513,7650543617,10368452609,187284718081,2181759489],
            [32]]
          (by decide +kernel)
    · exact sheet 15
          [[4],
            [8],
            [12],
            [16,159182946817],
            [21,14428734977,14428734977,6896418817],
            [27,348731410177,193375043841,1762394625],
            [32,416713277447]]
          (by decide +kernel)
    · exact sheet 16
          [[4,536972296205,235183734803,3255828481,475231945229,9228386561],
            [8,346383122693,481942636033,4949542657,496522493959,647500660743,490532570625,441173805057,117944614923,2181302017,679243088133,209414062087,686809612299,507444461575,206243102731,501471772679,17029138177,369451794693,488368766983,43034214667,507712439809,661039808525,380189212933,225570521095,522292363269,631193206795],
            [11,311469801489],
            [13,7349011457],
            [18],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 17
          [[4,431728820993,62898308353,421545246725],
            [7],
            [11,76454887425],
            [16],
            [22,597269545985,6024134657,76051580417,44023875073,665989022721,48973153793,41256288257,112743351809,37766627329,1310234312965],
            [28,586347905281,586347905281,578496168193,13154255361,878120402951],
            [32,1521056874503,33487456769]]
          (by decide +kernel)
    · exact sheet 18
          [[2,1891732619525,40198343169],
            [6],
            [10,1849419696641,1076460324097],
            [13,18287364353],
            [16,2681049516545,3225051594763],
            [22],
            [27,338833703169,115192694785,377001869317,49660889089],
            [32,2228619247629]]
          (by decide +kernel)
    · exact sheet 19
          [[4,594870992897],
            [7],
            [10,201394946049,177839734785],
            [13,82628053249],
            [18,164165192449,229395008257,260801956609,302778551041],
            [24],
            [29,3074241396993,3156818331137],
            [32]]
          (by decide +kernel)
    · exact sheet 20
          [[4,3594267265025,245803713793,203927782657,3362490548993,411847820545,629280082433],
            [8,3152523494657,10179090251789,7959129161733,5368726880517],
            [12],
            [16,4818971132417,11444646051853,404163267329],
            [21,12519277068299],
            [27,75497932801],
            [32]]
          (by decide +kernel)
    · exact sheet 21
          [[7810553,1391586968833],
            [6,19333393743879,49392258049,14505497724417,392989641729],
            [10],
            [14],
            [19,1602040301057],
            [22],
            [27],
            [32,27467793367057,21970235293703,38188031737869]]
          (by decide +kernel)
    · exact sheet 22
          [[3,29268826786049,821816001793,980813677825,1302769041409,1386520903681,1560467079169,456256719361,1526023323905,312091213825],
            [7,13796106373633,1029232004097,29527062021633,37145730416653,33389512166145,30214256788993,40994021179399,2128743631873,2212495494145,44510844289053,34489023793921,2678499511297,1030205605633,33852950183943],
            [10],
            [15,15373165527553,14178191540737,32843816569345,15161168626177,92560884737,202636198913,24942268841991,627082986497,16620685754881,43268290248711,883925386241,5580724043787,49018966245383,36813642334215],
            [23431664],
            [25,6954861986049,6577072636161],
            [32]]
          (by decide +kernel)
    · exact sheet 23
          [[4],
            [7],
            [10],
            [13],
            [18,40988434432513,75949468156167,107079139459335],
            [21,102129474994183,99410559369221,2952036548609,1526023520257],
            [27,118727258669061,46046932959489,49352916926721],
            [32,136319444713479,106527521505287]]
          (by decide +kernel)
    · exact sheet 24
          [[3,3422535748097,109308780284673,6754625586433,74746793492741,110567156416517,452030103553,76948299776261,112886438756357],
            [70294998,105097783738643,111665912546817,1646030881025,66311058227969,2630902615041,132943181053957,63754160373767,122661028824577,3332828301057,7028949126145,478134667009,143127217921,130194401984517,131148387975175,157324586254343,4056915643393,124860052080129,186707581273345,129722375012357,6255938898945,87943416054021,129859394469895,4538690701057,88576923730181,6107694849,63049835153921,97945371476231,76948299645447,127540112130055,127088016556037,4056915643393,10653985410049,4404154205953,124551318274055,14932024495105,129724857974795,56163929751559],
            [8],
            [11],
            [16],
            [21],
            [27,7636150585345,8810287269889,177567891324933],
            [32]]
          (by decide +kernel)
    · exact sheet 25
          [[4,111237171184385,233712458727435,21970235490315,16816609953025],
            [7],
            [11],
            [16],
            [20,1090688450561,413748394590213,11507778651649,21317232297473],
            [210885000,115635217891335,388194094153733,335657550872583,150819590045953,150819590045953,144215071195393],
            [29,530597610323981,4653613977345],
            [32,21970922114817,16166827919873]]
          (by decide +kernel)
    · exact sheet 26
          [[4],
            [8,463518692347649,7642559678209,529411612213255],
            [11,334078009213957],
            [16,48204986123265,204316192735239],
            [21,800251494989831],
            [27,88886916677889,376492958157569,14858859644929],
            [32]]
          (by decide +kernel)
    · exact sheet 27
          [[4],
            [7],
            [632655006,53702544785409,41948494364673],
            [16],
            [22],
            [27,762490142654721,784858332332289],
            [32,936663347298565]]
          (by decide +kernel)
    · exact sheet 28
          [[4],
            [7,1099357547135749,2613725636329479,923435687018503,76844666194945,1018268564914183],
            [11],
            [13],
            [18],
            [21],
            [27,109758192224257],
            [32,3114129523085313]]
          (by decide +kernel)
    · exact sheet 29
          [[4,157323628777729,316932834332929,347533771673857],
            [8],
            [12],
            [16],
            [21,173452088377345],
            [27],
            [32,3378703485830657,8336226412789767,1862301948510213]]
          (by decide +kernel)
    · exact sheet 30
          [[3,2214145669398533,5425595225407493,314189576798209,335630053539841,380160274464769,73454864695297,736402041864193],
            [7,9267892228521995,3486785247838213,3589916001634817,11697390794375179,7521324030428673,3914107314700293,3873367050092551,3734971056196097,7287015578537217,3662707108282373,267415201122049,6025169639899397,530376720780289,10281038573535243,8206154418749447,4012128466700801,3873367050092551,8771234674969345,10206554025951245,267415201122049,6420993825898757,952589185846273],
            [10],
            [13,1565634934210573,8687016170819329,8719254195343105,4293926690359041,5643697439571973,17594501566465,229384390116353,86726782944257,287058870669313,487951303115777,12639831592665095,5935947398774789],
            [5693895081,1443245227442183,2531112074805255],
            [20],
            [22],
            [28],
            [32]]
          (by decide +kernel)
    · exact sheet 31
          [[4],
            [7],
            [11],
            [16,15054592464977925],
            [21,27439491440115719,21421657085968389,660710742099457,1440089483052545,851279815512577,17101455330377735,16483639786995719,736402041929729,1786610648942081,332706271395841],
            [27,8617701389631495,240903459176961,172216463131137,154935393780225],
            [32,19876700457926923,1911762320822017]]
          (by decide +kernel)
    · exact sheet 32
          [[2,27432113053962241,1529635324035073,42635433306947595,1761380216014081],
            [17081685248,189293068812289,173452088573953,104668254437377,28566540351438855,23261444308993,31163683452748301,9700501366767627,247518866571521,2439456347655169,43029602202484747,1432400333376513,34326161137664005,2441092881908993,2867429169171457,1803133403795713,3344617215626241,2626694457068545,184490153740033,41741278292672523,31298660584980485,29944412636929,33631940927815687,261763024291585],
            [7,34960194947317765,47840360710735105,29776647385910529,31511411370491911,16172953998658049,45398339866001421,43143651032432663,33978433220116493,41676567245225991,29291668269826315,14410161982341125,42557659653341191,1138512901703425,125404170031873,15185862721339399,31465497246174465,25514154001921],
            [9],
            [14],
            [19],
            [22],
            [27,30083866397835275],
            [32]]
          (by decide +kernel)
    · exact sheet 33
          [[4],
            [7],
            [10],
            [13],
            [18],
            [51245055750,38955776229377025,44088425356331265,37948079189987329,39199996659762177,106105853712334859,42451678817357825,43765040089269249,101358033654644741,2645949887348737,2584506085212161,5699512769450497,3532900360524289],
            [27,49969707937104129],
            [32]]
          (by decide +kernel)
    · exact sheet 34
          [[2],
            [6,153625468411379723,2130358289434369,12224802744830977],
            [10],
            [13],
            [16,219183225222594567],
            [22],
            [27,23276641432109313,10007143122080769],
            [32]]
          (by decide +kernel)
    · exact sheet 35
          [[4,114481947637252865,112833459732153089],
            [7],
            [153735167257],
            [11],
            [13],
            [18],
            [23],
            [27],
            [32,378184701227106309,436074433864597509]]
          (by decide +kernel)
    · exact sheet 36
          [[2],
            [5],
            [8,93059560770561,413556435727614213,18107458070252545],
            [10],
            [13,364765062824133637,658525489463497729],
            [16],
            [21,970517676350767115],
            [27,14794354658968065],
            [461205501777,1147691435103944709],
            [32]]
          (by decide +kernel)
    · exact sheet 37
          [[2],
            [6],
            [10],
            [14],
            [18],
            [23,39709406541447169],
            [27],
            [32,945077711987146759,1754606875827109895]]
          (by decide +kernel)
    · exact sheet 38
          [[3,1970779657940828177,101408117990227969,110318749200285697,104829987154427905,93430250597646337,2575284256865452307,17239668519469057,10210225535975425,2232358143393793],
            [7,5772655594178305,69397159376718849,1892714869776515089,921378895487633921,14783420812625665,2093350836622196743,951000271316779015,1507979405293584645,90929995095084033,2082765333959213061,2719399444941504519,2806329094527057937,881930796974407687,957407692506597889,2877073692014215179,1931063724375282177,2712370001958010887,2205044753683055117,69353367890691841,2106909895619117063,135965991368788993,141454753414646785,2099880452635623431,2168938041545195531,171994788387752961,944036858019643399,2611313053884547085,2582039656306638861],
            [10],
            [13,8047350870970369,59475813260526593,24810014717707265,122307573119386625,128414706921903361],
            [1383616505335,2676067196763045895,3315359708925263879],
            [18],
            [19],
            [25],
            [32,1926572870065127431]]
          (by decide +kernel)
    · exact sheet 39
          [[4,1800472080498819077],
            [7],
            [10],
            [13],
            [18,140806591310269185,294212062232581889],
            [21,2727388723221435649,7928723880982872071,3490855314048483333,5776868915865190407,183824594617434113],
            [27,5484706136376672517,2504904816458006785,2471522936379736321,2426906769736663297,2389352154648609025,2296910025201090817,3081365568761430273,48781740267012609,44357786513179137,3216183996893692161,32090800227877377],
            [32,3930819484589490183,5484706136376672269]]
          (by decide +kernel)
    · exact sheet 40
          [[4150849516012,6645750749219395329,4781951554047574285,404500976358653953,434500355681157121,434500355681157121,413660212288290817,437731837535059969,388901409454030849,435558644212826113,370177843124502529,530553505810219009,518225434536510721,7565980374290137095,2446846142372446213,1683475010416803851,3502637336232067841,458737212345746689,7495067410779799565,408664392228340993,39709406541643777,769551288961865217,28464669113450497,24109839637020673,373677690456375307,5386273307492353,2732399119395258373],
            [4398046511104,9741327643107917831,9461432867459760133,9424631908603854853,2886469335141122053,21115886654324993,281131796745423873,261164271705788673,367263139618884609,184778715845236737,435409651795497217,441308256800608513,12171503668966263041,505832632820698113,10281759598392311819,8921000912175300613,288776111473694721,547407124713704449,81094313829467905,12257635011840115969,338848931591100417,317989916111935489],
            [7],
            [11],
            [16,4156289026646868481,9970870486615457803],
            [21,11537528626610247681,12068663821951309313],
            [27,1323959202064236801],
            [32,3047534836247166993]]
          (by decide +kernel)
    · exact sheet 41
          [[4],
            [8],
            [12,747498449761009665,664696292335222785,634834604496846849,516143475329662977,357508216154292225],
            [16],
            [12452548548043,751676316684390913,1214532478180460033,11360065435448510721,10997302695437997313,293138368995530497,371388412521092865,1293850107768145409,320236744249971201,783092905746040321,1368126516270925313,1444992287540254465,1524309917127939841,663280189239263233,647550575892299777,1936014410352887297,603934624655671297],
            [23],
            [24],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 42
          [[4,14006095752739422977,15249150362981569537,1630203976725103873,20773702969577635847],
            [8,16387655530687564289,23656006731094622469,35681440191387605249,35005031565215667969,23721430657949565189,587620662988637953,35581492317519091457,933310377029212161],
            [11],
            [15,16303414163846595073,25298545178961182725,23998275576868044805,52836614341076058119,1068588626777671937,211931456913020161,48869763491313747469],
            [19],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 43
          [[1],
            [35184372088832,79484152298818961415,79146160763026472965,54989990702843304193,69931695910519439371],
            [37357645644135],
            [9],
            [11],
            [16],
            [21,4576415956993970689],
            [27,40799907489394524417,49643090554510704897,51176201030856147201],
            [32,117804921283820984833,100786665465313231889]]
          (by decide +kernel)
    · exact sheet 44
          [[2],
            [6,1583156464580034571,159080907198276567047,185088243866962231809,10404911813300850945,8004691124005376257,784382982354896641,11121094105216060417,10404911813300850945],
            [8],
            [10],
            [13,195091493358974468113],
            [17],
            [21],
            [112072936932410,198914839817100597761],
            [32,2200263575973986817,848297432804033025]]
          (by decide +kernel)
    · exact sheet 45
          [[4],
            [7],
            [11],
            [16,169293639405890241025],
            [21,407093892781596285697,152879642165813576705,173356170493147613441,167796297488738751745,172902646109102278913,528480378854093164289,1011359501198884865,4232772413087875073,9024886639979986945],
            [27,357663248744280431105,208653455238676283649,194009583643146256641,195134951386361037057],
            [32,223769180498563368449,5210811266880379649,5513160856243936001,570890408968755740679,448461128196900388871]]
          (by decide +kernel)
    · exact sheet 46
          [[2,61898791175741702149,27327537773158465537,26790415639931387905,25456646462787944449,23872083081395306497,312635991936821952773],
            [4,463251868348630892549,4420926339619356673,2396313923477176321],
            [7,558104479143977222149,681212533156952539143,677956963912924135431,548212064836301553669,533609109143587323909,696163528146304958475,363645634151740670213,1475070073522751233,511936267249538170887,252638827218317675009,245669946480511486465,266519131752548204549,545170141014169092103,546575264097908752389,543977948614687850507,685614621372656975883,663124129337303498759,397596188424492613893,535598868128743298817,371018147980083003653,543220292858191478789,537351892061053911047,323165728244203192839,264116690554221038081,548212064836301422609,709240989521577377799,17971965991254624001,569161026711845535749,544526657128718008331],
            [10],
            [336218810797236,308423854299323766785,838801437320830124039,814856719554400878599,6985097896113144833],
            [13],
            [16,874006873853426925835,692100609718394486789,695705852766847696903,109208158541491929095],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 47
          [[4,450651175079788479233,54622638247336346881],
            [7],
            [11,81652375513017024513,139474459099747254273],
            [14],
            [18],
            [23,618167502226836492289,638678918031278081025,639685613285483742209,699352234577189737729,719777629058640120065,1740991704450370109445,1152723019209972187141,815936377239930404875,477136344761477365767,691954478521674698753,487633537302222602247,46925070041604882433,1405225492344430395399],
            [27,593121088429009731841,791237775294116724993,19339716270653964801,18130317913199739393,13628846940340617729,12496314779359248897,9355966290321998337,8280945528140464641],
            [32,1521657900684163219461,1667255264529151564801,1576630710571167777035,25943397492480284161,63434746573562513921,2516261736825747996945]]
          (by decide +kernel)
    · exact sheet 48
          [[1008656432391715],
            [4,1947912739489575600135,870536492379624902401,2228605006676572700683,1926624482917264064525,67673174345356939521,5519607508541374465,2428326964645330945,23300952210548199681,1240702754573254657,1271428909181776494599,2043471013973305328141,965610850585275990035,11867150066013838593,14928439658319846657,23871072660304829697,27096134946849430785,132045303051410213889],
            [8],
            [12],
            [15],
            [19,3025472778709369953537],
            [22],
            [27],
            [32,3131085666613086322717]]
          (by decide +kernel)
    · exact sheet 49
          [[4,1841344921328672050945,1898726550818395980545,148001082765956226305,235618285260136321281,314612403488588039425,347450873563406605569],
            [7],
            [10,329055669956530733057,234151281519917858817,291026148803107422209,282862709890291400705,208513997619806142465,241797474561876361217,201626096037117624321,181505171782651412481,145406837250300379137],
            [13],
            [3025969297175152,2575959437525224200705,2653512107196977647105,5076216208391542734865,7527359755411356712967,93906458629698947841],
            [20],
            [23],
            [29],
            [32]]
          (by decide +kernel)
    · exact sheet 50
          [[2,10806417696694425419787,427598710940059108609],
            [6,585434984441168461831,4122242161515973450497,8890529838548948098049,230451622307819100161,399162693172684786689,451364886520132738305,463527637229978721537,335591341095295065345,480276162504844057857,822246894486721268737,483165293684971543809],
            [8],
            [11],
            [13],
            [16,14545236507480929730567,14597220822516228816903,9705272031141386190853],
            [21,6304237533106724143109,13431514334030715617287],
            [27,395507726095657273345,6158782226730774956801,17928744532863055888403],
            [32]]
          (by decide +kernel)
    · exact sheet 51
          [[2],
            [9077907891525461,21039301425041211588615],
            [7],
            [8],
            [9],
            [14],
            [19],
            [23],
            [27],
            [32,35177235918144888897543,9499368167541193113605]]
          (by decide +kernel)
    · exact sheet 52
          [[2,48888757386323432961,20842543946233870876679,15080482610682369610753,1329832624050945066241,30160588275139849748487,1176008920650274768129,502728565326538608897,1134681511154143659265],
            [4,38091821481790998118405,40655057723831763337223,47454455880238828093953],
            [7,32131265299582044806657,32198259400681506151937,32721561109940750458369,38157879925443675488269,23458814577486550991109,26860744019691269193989],
            [10],
            [13,24098496058159969468421,52944440139916575244295,24856637072291428171781],
            [16,40853229922984114264833],
            [21,43499707174177284882439,445452828241673068033],
            [27233723674576390],
            [27,63924408659272069611525,678772472283740119041],
            [32]]
          (by decide +kernel)
    · exact sheet 53
          [[3],
            [6],
            [10],
            [14],
            [18,43616366996198318473729,100044957117675836932101],
            [22,2033175671541597536257],
            [27,49574054976546738995457,49788678168594378588417,49862149118809722781953,49934631177112530387201,236295670198646735361],
            [32,83581492367558752338187,114631518439110238928903]]
          (by decide +kernel)
    · exact sheet 54
          [[2,147688083819197755424775,6942996243517535551489,6537348017881020235777,6847153563749085216769,6505708654400363692033,6100060428763848376321],
            [4,117906144234879455461383,1029409515668808007681,940078917339961491457,119842504243271848558599,560602937999125512193,128856178412778529758209,123315348881953652737],
            [7,143023277861387465399297,180600825097404348956683,60669702317147347552769,1242042156577888798465,60937678721545192933889,136706279568029189865477,70439283186026280524545,178125464769355400216583,159139356093473075822605,61505722844841558343687,122442769589941724777729,118718320265698885115905,118912924277056420847617,63030885558582170159617,177745988790014564237319,119180900681454266228737,174954018008656033939467,460209235754822010625,170945272300647188922375,139510702673216322797575,143879159890662503875085,132270786364747241619463,1613965930037650068225,137888706920559672426503,1966255048109847941889,4653676720169452963585,57254567446352239984647,67480005384275268798977,130232586917820414369281,130330548184774206627329,153521435537660645015565,2763062566179127822081,143365274040386460849921,67753252041451815373313,178145481846972690333703,26913094573123009904651,63952838947301999312915,4653676720169452963585,125996474001360888668161,63796472363137386086407],
            [9],
            [81701171023729175],
            [12,3791145666310216358401,214289833900664752832519,4824982555737634116865,3989163193053991601153],
            [13,78643744313383368394497,143721900028442620985381],
            [14],
            [19],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 55
          [[4],
            [7],
            [10,22147298576581340364801,22543602937150783815681],
            [14],
            [16],
            [20,1916515849520564076545,20767340124380817327617,445677911076211598229515,14483444817614207586817,219728673171629411533063,22066880167545454528001,4378318815781480698369,23039197897683024807425,12920984857545624323585,531856328774111947128839,474153164136485085118727,78230186404527121629191,425764110416686852866053],
            [23,426527215099522904752133,511130648800293194825733],
            [27,158539859580434846646529,153081244278688343982337,4060063925878941549057,3766180125017564774913],
            [245103513071187531,9387457076831140978689,116288078281583168389127],
            [32,669188765665735709229067,363765991197729105444869,670002445749981629644807,663514462739355028094987]]
          (by decide +kernel)
    · exact sheet 56
          [[1,666050635713821401153543,475225348238048151016705,4713148615642948182529,266835678178304830144773],
            [2,17397932817043618406913],
            [3],
            [7],
            [10],
            [14,274094217635640848417281,2690481318452888542209],
            [18],
            [22],
            [27,115238139883393866137605,751839508049625884262405],
            [32]]
          (by decide +kernel)
    · exact sheet 57
          [[4],
            [7],
            [10,80639378258582373466113,62014658432447368724481,66771983798105261277185,57436030335431057408001,55784798444720221650945,54111038360126911741953,49221653766291622264833,40449758474930321162241],
            [13],
            [735310539213562600],
            [18],
            [20],
            [26],
            [32,1056564706934761287188487,9896974251403566452481]]
          (by decide +kernel)
    · exact sheet 58
          [[3,1004491298145086624830465,1975081179219944778629127,2499916333659552765640973,111960027775280065086721],
            [1152921504606846976],
            [7,1751799432642782150590725],
            [9],
            [11],
            [14,239465100967251593593857],
            [18,136806646916936649286401],
            [22],
            [27,108100010087451319928833,42200162344961121588225,453807806738725799985157],
            [32]]
          (by decide +kernel)
    · exact sheet 59
          [[2205931617640687805,215891354705648717405441,297884935145972838633729,378774912211906127332609,290024897926666204942593,276056281559770116261121,2680928572610858169335821],
            [2305843009213693952],
            [7],
            [11],
            [16],
            [21,436623901627059281135105,376526831801617631879937],
            [27],
            [32,8747992445941108180516871,9662940348606681972211719]]
          (by decide +kernel)
    · exact sheet 60
          [[2,3915813985377352991309841,9970485643958058724360199,9986765210525227831197707,317984331785403523859713,146161817145977088250113],
            [3],
            [5,9127850166883442125963271,8596876718489279533744133,9157056839129271228694535,316564496443784772979713,231081367403750035170305,8854238622878728552185863,237266503045589617484801,618795951347442066656257],
            [7,8332382720833909928173057,9760932987589700433149965,9638151459035089657593869],
            [10],
            [13,25462878123417114120193,241169483632572548580353,13841057628789073897848839],
            [15,11215949189821628025470983,9916851196029794039177729],
            [18],
            [6617794852922063420],
            [25,1042517171807206089303297,1229048291571574860031233],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 61
          [[4,1017060173766565459726593,24007058524799462473406977],
            [7],
            [10],
            [14],
            [17],
            [20,8899121554257235095977991],
            [26,22952870826413000983380229],
            [29,12628605350320676888314113,13587222183253392714563841,152951388112394057810433,134395981186875310866945,39877832301017809429200915],
            [32]]
          (by decide +kernel)
    · exact sheet 62
          [[1,23486502951595235323084805],
            [3,10863612630266709236449285,218207382867391545212929,1561060630249983784386571,130670969510253773586433,11485383029481271805542405,28848869176314391560193],
            [18446744073709551616,31362454680908887677543169,34349961809807853894631431,15031273684823220472709125,1534156054018478402309121,35021678042842631692288005,35090280002368480109854725,40717222339957468897542157,15744113280381302834135045,45484323658890137178800139,50325217472366797896876043,16475910076875105961181191,43203499568336092599484427,15786852322082363706900485,35971330341385500125429767,37331299709593826570731525,15855454281608212124467205,185172024268143964849921,294443863580183846200321,2203838278597113219061761,2349264509494031016397825,2295704186787045099310081,2264994148710263307242497,2289734691277621636500481,25975185375449573920145669,2358336650803470054067201,36910822321340485520261125,26038596799957278318461189],
            [7,35189519738334499839803399,17312302744993862450481665,14955295270981965650264071,51107571450277591762141195,36575721072334683336540165,44064130940296671889326087,16755589967850688680705,34762332342912739574480903,45642664719444402146705419,17512704638147169697333255,16359083387891789550256135,428565653647956660654849,1204184622980899286419201,17378095986604544871825415,47753157617920147046531339,16818502627311438559641605],
            [9],
            [10],
            [12,631494856653472243262977,659327967041750363678209,1507869219096410875237633,1356634301921199828768001,1032036394445201120625665],
            [17],
            [22],
            [27,1001029410655684240741377,1292470048206544839775233],
            [32]]
          (by decide +kernel)
    · exact sheet 63
          [[2],
            [36893488147419103232],
            [7],
            [10],
            [14],
            [18],
            [21,42060756811114722897691649,44614206995511106129764609,45971068504088082697229569,92297153105301455859613701,92111718667372295251296261,1188208076754968855581185,46896460089573239596516353,111972648470185669777949191,97267518558759790457913351,135818482611428106149036039,2936960931408616986968065,2870986151228994775613441,4056065424645706673495553],
            [26,123763568112691912245903623,40817107744398400695369985],
            [59560153676298570807,51987671819421657176277249,139110067987007121810784261],
            [32,1164091887276578264196865,1247591218441412625442561,1398782347780672159098625,1930760596129645212734977]]
          (by decide +kernel)
    · exact sheet 64
          [[1],
            [5],
            [8,132341679593198002049722113],
            [12],
            [15],
            [18],
            [21],
            [26],
            [32,203953946117616317998366727]]
          (by decide +kernel)
    · exact sheet 65
          [[4],
            [7],
            [8],
            [10,15266625009425593642582017,14865375659982860553617409,11138960947323914734862337],
            [178680461028895712426],
            [15],
            [17],
            [23],
            [28,216043204313762609745559809,230550314149138159842033669],
            [32]]
          (by decide +kernel)
    · exact sheet 66
          [[2,36077701622854474478659329,36439233801126629419001601,36795899889520169942525697,8418897888904945480178945],
            [4],
            [7],
            [10],
            [12],
            [15,35322950450917737703480321,26119538300326266986964993],
            [20],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 67
          [[536041383086687137284],
            [4,52807779925531902005618945],
            [6],
            [10],
            [14],
            [17],
            [21],
            [26],
            [29],
            [32]]
          (by decide +kernel)
    · exact sheet 68
          [[1],
            [4],
            [7,2106318170598425177908519681,2233484323532112993158496261,2237874848941767291882766341,2294896121295920598897197061,2290505595886266300172926981,1714957214420883125831425,2274247068340475762447548421,2256210495068252465306533895,688136393006082285232849165,2970588340438502167078240263,72986584055933077974157057,2383050392105792388171104261],
            [10],
            [13,3609482667706412737616674823,2771991441259764585259401221,3315794592050297733340070155,7394156778488622217826305,62615047788832413122888705,2486996675118545923802998529,22324325919728758645654529,122312059456092396900524289,175443899581422426652808449,2854531461755497766306512901,393200810526357980625043463],
            [15,2904894864091877334403055621],
            [1608124149260061411857],
            [21],
            [23],
            [29],
            [32]]
          (by decide +kernel)
    · exact sheet 69
          [[2],
            [4],
            [7],
            [10],
            [14],
            [17,1654114059675012892410904583],
            [21,2833904801719749475646316801,2920743938268675975885821185,3006414252043796030525147393,5912441987161732140476082433,54640870919356689999729153,178887875692630219534566913,186533293788600676940187137,6983733244871507124580122631,2057835232668191572466204679,238183741184363910424501761,364125880740701758724510209,197502141575646524238790657],
            [27,5881390966814836036624056327,3227466934428985495166058753,3232608725408856143206482177,3237681309777119830652158209,54307267209867552423543297,49426582803193460728922625,3468023034545887158647062785,44611590609880663661347329,39861406436947864443814401,31260311078981099862491649,26689830207984968271004161,22180866325083912763736577,9678159201498038662201857],
            [32,220390401420351524768786177]]
          (by decide +kernel)
    · exact sheet 70
          [[1],
            [3,7852396100196665927758325761,146034131748164530444115201,313956984489948328177045761,50405054760944447282085889,30330826218567423838519297,7827932683069681279766233095,10984241330965495840510050327,6724384495732699240464385],
            [4,5194430354018033482244227079,7979684081034705165758571265],
            [4824372447780184235577,11835003903518189053051731979,11278767241003083629160628235,149324086578525817457092865,10401066808529882874705346583,4213935536667566735704129543,12886712302292715237630083085,6690592116274730133711028487,4044555136429142647719002119,4628788013823033753469124615,12862490606660432089808175117,11489757473780041492010696715,12304367909630518945250344971,8908139110498740371932914433,304066591489198351819483393,320625495887504010376775425,311392205459167756225742593,9010953188898415300938170375,26273311798556984951448577,1907195637822687500961537,11867619212874178710466592775,11848358065176952459826954247,6651451193466664878363181317,13382823120282752643437313,199753330280193046945072897,4386847490161309239501586439,8977391340266833664624689159,8908250471874174306941599751,613551601310543420544264449],
            [7,6830521068440458898261999877,9384184623952961225453928453,8908250471874174306941534219],
            [10],
            [15],
            [20],
            [24],
            [28],
            [32]]
          (by decide +kernel)
    · exact sheet 71
          [[2],
            [5],
            [7],
            [10],
            [14],
            [16],
            [21,10767032305678709133685031937,10783921849404692419791815681,11437605096610166527969337601,11768072099079889242816845057,11784961642805872528923628801,21712221956280827306072736007,13724029442707470572677496843,351131045792477215000760833,303659829682612099271496193,800647848775706217407120897,320549373408595385378279937,817537392501689503513904641,1717426994328962247831790337,12021861888690072694690939905,24985827919754698522806714375,15064025681987671797247836165,15013332542518787515949056005,30412275748078442612632191239,718604348955299301160321025,1054720854468624267081096705,1558489412693975660277404161,2055477431787069778413028865,2955367033614342522730914561],
            [14473117343340552706738,23627549756990512771870425349],
            [27],
            [30],
            [32]]
          (by decide +kernel)
    · exact sheet 72
          [[3],
            [7,37230780826618339025607720967],
            [10],
            [13],
            [15],
            [19],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 73
          [[2],
            [4],
            [6],
            [8],
            [10],
            [14],
            [15],
            [20],
            [26],
            [32,58085975824637865207808329217,103962153915896948316690644997,7583712015070317893717852929]]
          (by decide +kernel)
    · exact sheet 74
          [[2],
            [4],
            [6],
            [7,60531759432124225923433562117],
            [10],
            [13],
            [16],
            [21],
            [23],
            [27],
            [31],
            [32]]
          (by decide +kernel)
    · exact sheet 75
          [[1],
            [2],
            [3],
            [7],
            [11],
            [15],
            [18],
            [21],
            [26],
            [30],
            [32,482719882619218956747455070215]]
          (by decide +kernel)
    · exact sheet 76
          [[3,621369167019181547536156983303,4959683630130311257312198657],
            [302231454903657293676544,758076336173077490475433656331,24967890103021897672264518657,74284325830111606651662762021,767530747829924560595172392977,733228764486043947353059557387,579363861858546758810505576455,36941941446452101554692951041,37347290495875700421255760897,42289539317327532442900761601],
            [7,282644075349223544931762244097,113898407087243775448434868235,180140366309072641408285147405,18937361818379528736264423169,115755317146171845860783423757],
            [10],
            [13,322885179506195861252265354241,333778223803638404008739411969,23768366662108835784494951681,769828038425483085814973333511,2105689510164290961555984385,16242237608812301432935220225,110362896243229929768057634823],
            [390774168270194923082004,250325779933840027550094917655,14129193244878985162507692033],
            [18],
            [20],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 77
          [[4],
            [7],
            [10],
            [14],
            [17],
            [21,13799789005662925059231907841,726805445806761057894616539393,1872358765739045589509638520843,924658973398904905793783988487,15313879521860504768690000385,1994503851862271364897830338823,2227717006602125806312354349063,325071063156806694379878744071,1788834231977598311657835724805,1792034925001236295427828613125,52272889507891685479796244481,51191958709428755168962084865,94542042036124842362233950721,126349275258082865922835678721],
            [27,2140787204185217918252436029445,17579801415715449816172069377,13979021764122718074930070017,12746383762634642025630794241,885309576662570638588215230721,10514462513546157974916563457,9328456202724353693123740161],
            [32,1190049254014045867129908625415,204764085260357598679140871169]]
          (by decide +kernel)
    · exact sheet 78
          [[1],
            [3,1935610449622606234771448856581,1592855801245466571158753379333,1315927192884546916744606384139,2058745912727820900235605573639,68440638930880042840634822913,1992937411688730780106480091141,7006302611771278171191508993,3061604715996002960779640833,1385220499345795247459376103685,2031616504683070288404624900101],
            [1172322504810584769246018,2048417735702486512321631485959,1428734478964427194294789013765],
            [4],
            [5,2393754698353984448176702816261,32329574757072108937093589249,46365742714336536706241799169,36825472776558110830746151169,38364532448588337777226819841,2196970540416732145309526392843,2368520630575795147887627337735,2282467410809898646577391206407,2364024732556309145993974775815,2757600632725436663585869201419],
            [1208925819614629174706176],
            [6,2243223228455135526106841153541,1611041445676338260090888454405,1612662841874032655557139693831,2247842640789237606240192495621,1615598682422885311200897859845,5635696996301038225590260481,196798061631830183556216783115,47489501495304500436197847041,2286102223245279525102263402501],
            [7,34918796272144160239300784129,64290732514720724353204498433,2097638013354247277590611457],
            [11],
            [15,1140484111604697915187696108033],
            [20],
            [25],
            [28],
            [32]]
          (by decide +kernel)
    · exact sheet 79
          [[3],
            [7],
            [10],
            [14],
            [16],
            [19,7447467006762776621034389635077,2385224870537802710220622528519,7460269778857328556114361188357,8592255111139397370224164208647,7472588211748267436469964767237,4941503922619175048700710551565,86038089292115995045848551937,213267022179948089288251737601,443638760247729911834397319937,373951510793287950164629456385,378055669918701888688577906177,385487016307985173286840763905],
            [3516967514431754307738060,3158780524866318432507479403777,140050863139380581159686909697,166533699556103061781847748353,184308986826892765948055322625,487770072807012133399360188161],
            [24],
            [25],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 80
          [[3,7517834818671336345912876282113],
            [7,8251496942287518659885751074823,4459844242926340905902382317573,155560187839379683666699749121,9519147542515748061382454280199],
            [10],
            [13],
            [17,12205433808606838386135055269893,11443145319923582123755239702533],
            [20],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 81
          [[2],
            [4],
            [7],
            [10550902543295262923214187],
            [10],
            [13],
            [18],
            [23,24329742089048648835506383172097],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 82
          [[2],
            [4],
            [7],
            [10],
            [13],
            [15],
            [18],
            [22],
            [26],
            [31652707629885788769642567],
            [32]]
          (by decide +kernel)
    · exact sheet 83
          [[1],
            [38685626227668133590597632],
            [9],
            [13],
            [16],
            [19],
            [22],
            [27],
            [32,100039034685228332436071329497101]]
          (by decide +kernel)
    · exact sheet 84
          [[1,98042864824019310263322574651397],
            [3,1162287867426439119328479805441,689396024588113264765322919937,150928928280179672626828148737],
            [4],
            [7,62904409086861395043652637622277,64912974830731874383820948179457,65100868625858444345021470804481,65200712303978978505014712142337,146617901865705491868103581171717,75786490225434276490565342731009,65496874387941201382991159427077,45318234140941972268883987267621,191022140428413745222640196321291,69246297793564942255427375136775,66073535587431968547394395635717,145162826222275482482977060433665,2037638592612872153815596733185,108700764152353442343719147602181,147736865651062723838382894481415,72518878432101250792801167411713,68756291144655462299818769055751,73206547345963019101811457982471,4909394126419899925178465388289,115831298778637232727138103132421,208618378960751642651248460496907],
            [10],
            [13,81371403143840815699678520288257,83653998343002680277533266352129,82002819067258393777905981858817,226521661728754611381969510989831,85418218254165589272041538525185,230336204344375760966892425052167,26811326347841200422745575260171,1830592838300949966678867641345,8521887063562923478877557556225,15493818066207748171193267794433,888622769586551665554646379777],
            [94958122889657366308927708,88856961892806190233311240913165],
            [15],
            [16],
            [18],
            [24],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 85
          [[3],
            [5],
            [8],
            [10],
            [14],
            [17],
            [21,186107649267785082349071554846977,186384367552191592508645099708673,192075457205062039628259857208577,197413228604221797369447792904449,507798878489773207912351553028357,478997895262713910525418590568453,507798878489773207912351553028357,386381139152269695528241590304773,507021110085029177856243281166597,3965808298850540748833960759809,385603370747525665472133318443013,4242526583257050908407505621505,12385178288078304939921231250945,144901063406985518595057185325063,468906148063185013503869164847623,568922825585134729343766851878919,13059686288359509795201457913857,12782968003952999635627913052161,16271192128944564106246805069313,32667587891729975363868482536961],
            [27,519843208095244760234309194875143,5492011890899248650979495772673,4822602588083916840562481824257,3900802997276177514804529988097,3585247668895230046183915389441,3273939598937906116663677420033,3013875829128578129201072308737,2710258213558196233062109544961,2410727179196593753082385531393,1580170782138393688283171389953],
            [32,479278388887941419386414692368401]]
          (by decide +kernel)
    · exact sheet 86
          [[284874368668972098926783129,660764249455050719703272355069963,29774580948947381237146879131649,29021495483280132950427738439681,27984470943621426208950042624001,27279249620490870886041583484929,29239212593154386684202722918401,28118412573683132792977531207681,27772717874115943076050347884545,26376166710893870728591376252929,26030472011326681011664192929793,747173017198436068892399354642439,660675112763547414681686383919111,662141607482585858289838758887435],
            [3,1609324965869225505733343576065,706242056272225348283136344065,675350815052475298287454379900939,360547356705035631355953020929,267532567217742083797343926288403,508676448067188517939902189535239],
            [4,685252662859026212411779451060231,500347585414234565803705604636679],
            [5,12590432408193476184883773318145,18349726101134690667308339311873],
            [9],
            [13],
            [18],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 87
          [[2],
            [4],
            [7],
            [10],
            [14],
            [17],
            [854623106006916296780349394],
            [21],
            [24],
            [30],
            [32]]
          (by decide +kernel)
    · exact sheet 88
          [[3,1993968995448860517530743780671495,1349301901006947457805062029770759,1350797867008160838397041239719941,116088247406036830818914416919809],
            [7,1037288953290106731080231428753921,1130697978491957649423703879719681,2407469365634981424518936484131841,2413733474913374151415477976708097,29872802782026379369389941273857,33216074239830493492807821636865,37819873811784159431908045042945,42722968917828054207292718712577],
            [11],
            [14,1149640540447775292813429892710913],
            [18],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 89
          [[2],
            [4],
            [6],
            [8],
            [9],
            [10],
            [15],
            [20],
            [24],
            [29],
            [32]]
          (by decide +kernel)
    · exact sheet 90
          [[1],
            [3,10758086776241336938465089427996679,9573488941493484752254975482331397,139716718022047401096200761250049,8178530739608462432063484396437511,128044636914094614256936690782465,281762895974776604619543712834049,95948915245702884182498500161025,788900727144374855841191243939851],
            [5],
            [7,9184177995471193543922399125386753,9975225950551360643889872944693253],
            [10],
            [13,24148951920119366047885245481985,11952760886907398510224729945079813,1637756629780467777690603661754375],
            [15],
            [20],
            [23],
            [7691607954062246671023144570],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 91
          [[3],
            [7],
            [10],
            [14],
            [18],
            [23],
            [27,13597012996721829957155276302385409,13618579231195865335713816431362305,13639855192102011193021965195084033,13698850365913706509870474112598273,13719045906930087147862193446912257,13738969623407355879351488676954369,13775045232071657311901989020958977,13794215218270799870620691357827329,32997772572166376742277747311105],
            [32]]
          (by decide +kernel)
    · exact sheet 92
          [[1,25148265929075039965617107393576967],
            [3,271449646582646717850513823236097,161558013572275037586657547911169,35476617006322116423498537369601],
            [4],
            [7,47272237246167764860551314143641611,16657086376343465501794191794702849,16730747169494724156819795369200129,207314658892822379250782097639169,37563088870551042174726727251066885,19375245450232653084887151465732865,47973641997303459997245347919757323,28106384468056086566176328017969169,17770809413992666711127735948478977,17306123483660318955360503835855361,54085130264195977509565243049050125,34462029550673913751613852956833281,28096718583499998516257135623864583,36617527656326440117563988127514631,16929752479104865906326226219892743,920099336104070039412405671437313,46749190451681192775863870307106827,434703390985233851442304720376577,1315894806972505364219459579938561,1271732265085776339038948226500353,48300195588029802281757604868259847,48190303955019430601493748592934919,35192538825988913716608904571729409,35273325934819980568571743008273921,18370865982443103731956104505655303,35346986727971239223597346582771201,737766985909870852765492771292929,41809824514861267746094484456669197,4605941017972447319234098985566475,37263851380886072827491498931519499],
            [10],
            [23074823862186740013069433716],
            [13,512125179069246019299079601062913],
            [14,22265088626344224453353976752374029,58033038815025383341613484248399879],
            [15],
            [20],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 93
          [[2],
            [39614081257132168796771975168],
            [8],
            [10],
            [14],
            [18],
            [21,47721846354988546171455041463394561,47792686235796612772305868947988737,49178765306123380634076419066631425,49249605186931447234927246551225601,57382645016329919516227771588804619,140260286041272689878351995259715591,120023544366367245202202987580751879,104618051415803015896366549216919559,63002996602727824633247769235750917,127738436390604199300509103352709383,3194151666576402816628018936348673,4243713327445373501291905436950017],
            [25,98921019884608540544471742222500101],
            [27,996111545672743981915804928705025,916416679763669055958624008536577,772114245106463325756622632518145],
            [32,161228582187026472086837698173206535,141503942818656501866404386105262341,183789113714952316650543980205375499,4525601290095922005743256336140801,11841002842746141294958362106141441,143063683330426237617897364732313861]]
          (by decide +kernel)
    · exact sheet 94
          [[69224471586560220039208301155],
            [1,106717605320682444218183890427838471],
            [2,43882898438975854905639289803702277,25253273167077758006966224623960071],
            [3,63360426086776270926622550591537921,143880654072753887966667082971649,161958479907161096609592881577985,82816557416277482320219766390785,4405186026302103775695910113262081,4591939324029348365124135240743425],
            [4],
            [8],
            [10],
            [15,75225060356339642816114049936916993],
            [19,22385377430569512504857560611043585],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 95
          [[4],
            [7],
            [10],
            [14],
            [207673414759680660117624903470],
            [18],
            [19],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 96
          [[4,253367430981204675800504796882535169,267990077693134856460974269649395713,275760312099187306928288283527943169,19305750823549562329449872381710593,30423184617865514500476610746451201,2378909744853907753097771402607105],
            [6],
            [7],
            [11],
            [15],
            [20],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 97
          [[2],
            [623020244279041980352874710417],
            [6],
            [8],
            [12],
            [16],
            [21],
            [26],
            [29],
            [32]]
          (by decide +kernel)
    · exact sheet 98
          [[2,3079913191505328122070986291163234315,2124697922800349878409404650631266321,40547895732681349127558614550450433,94929722688951972576699758581514251,85017630909945157811665568005686529,165538389448665955264382335820964353],
            [4],
            [7,3394327565840283244275986194988072973,3137964961496199408590089155386343435,1072892863978361020615962468265426951,2434891040674816573354251017300869127,324222367680409142356604259472769065],
            [10],
            [13,3124133174669471071374369988921982983],
            [15],
            [18],
            [1869060732837125941058624131258],
            [25],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 99
          [[4],
            [8],
            [11],
            [15],
            [18],
            [21],
            [27,6737723602802144256940225206243507201,3485461589640834093116112389309268225,3500564354136628094229330672192913665,3505734412636821537555210821777293569,24537748886712161527420338699239937],
            [32,7635295705599760976428995052742639623,10719260781919311668358674829916766215]]
          (by decide +kernel)
    · exact sheet 100
          [[1,1133022180496188198366938124267880453],
            [3,37731500874987893781221420212420609,5817060037570162399927426880448168197],
            [5070602400912917605986812821504,8480336661434456843512461093809502977,10048479844130135561588018342948569093,9623174907143162807057649820627959813,9642032070189885022744204335699263493,12299907498604381420569557214477418503,17068135368380192269012683143513857,571954890176811640576884409829758977,9840787969788742456446798489779765253,9239076712682393647442014495016222731,9821930806742020240760243974708461573,7157019531033553425950098199613997317,532366603476774446169696609222072321,622212922499069509805983832894082049,9795291198750249269897681525698265093,678353047718727048252717953574767617],
            [7,9674634470315627972333822607244656647,4753487240748845089100208203873061377,9433074547132621101133714710218211333,6781511966896380613093940789103231237,6788312595453955006775620227624272135,6800626403211369895752857678377844997,9465625750070508968269788863256330247,832455053376727876538150404396810507,9630474619863342128092442941408149511,9612922086496901236696210230720135173,10696973736267203770702677320308555789,329190810461473258634933653737047809,11019827909038771990187462549787574289,12603685077012961950729776116350844935],
            [10],
            [11],
            [12,44986084643341474737825722537742337,282158005588748454386396140960285697],
            [13],
            [18],
            [24],
            [28],
            [32]]
          (by decide +kernel)
    · exact sheet 101
          [[2],
            [10141204801825835211973625643008],
            [8],
            [12],
            [16],
            [21,11875891897949384775640936334548086017,12253951694975775186602834544598982913,117849197359025318623841807558311937,12626922946466292809033907210710881537,12994874142368491742178211519129848065,899097547908300944167676738812776961,12659759767152732512973207079387075841,1432734370035466648376960180261946881,918727613776222924295627931765969409,1452364435903388628504911373215139329,938093466192128131303222895366902273,31334405271375006810419750768677617669,35994764084837820729325566420356038663,31337637888959495392035014155134173189,1506795779940994827951592671188551169,991792184399395690816887901175419393,469257244039566703560917782764002817,1010174614622305711531128433030992385,35391443519125969203602524186106331405,317104005235681068289663475676353025,520229074212871457318029487496306177,850740827362846772498946917125522945,1061146444795610465288240137763295745,349940825922120772228963344352547329,1816989929827496341931548130941936385,1078595392233763336513085642610577921,883577648049286476438246785801717249,1612232214360929040722369084059747841,901026595487439347663092290648999425,1629446305397289224729120162816132609,1126978809156079958243469018586944001,1660615631283245662452752460036113921,13205119893734300648544743394828430593,30788929168412162005073789873452614151,19389735739533673974999727758010089479,1105414630437857933223259885689708033,1646332001020596941193470535956697601,765841987345277100224940881465376769,731178948870764044993344297861709825,3146217925612412214835355191222280961],
            [26,10103274778526127914490890172103786503],
            [16821546595534133469527617181342,440549375538595389845037707117593089,253626688631341595217939839265669633],
            [32,46827126630168987599542425830828408839,36424943721053056362120687835286667275,514876524946265800567952756629968385,1190260627950959894957827112213744129]]
          (by decide +kernel)
    · exact sheet 102
          [[1,47226420201182039951924628359353597959],
            [2],
            [6],
            [10,35721741957780791827760870693374344961],
            [15,20514341076919503674781040468004639489,21168476536301190667037581460748502785,22352910919967535300535608755104785409,47483602133103672265735072159218547969,47516282009055512302560388660295122177,47575455026167132727301346849548680449,47606898596030276309239698357596994817,19314687507058475511602793067525046785],
            [18],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 103
          [[4],
            [7],
            [10],
            [14],
            [15],
            [16],
            [18],
            [24],
            [28,59471077106492142238361244455559037185],
            [32]]
          (by decide +kernel)
    · exact sheet 104
          [[3,4167682962866577084526841579039833857,4354698918182315710868635362359721729,4454076126638670735266388276685258497,5113488378335268808371956185540858113,7959551429680152564154801206597715201],
            [81129638414606681695789005144064],
            [7],
            [10],
            [13],
            [17],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 105
          [[2],
            [4],
            [6],
            [10],
            [14],
            [19],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 106
          [[2],
            [4],
            [7,570472654207651586615333425451983649537,869461505357632253090750832487698857997,583764934165500745344371496054787095297,584553017861975298238914692903015758593,584971792600490967148310985019350530817,454742370672738500744763029680231350533,594398758131780072327601952537029851905,305868835144827922979536638928832888839,19915551459796252788095924577431848705,484650000577899107885098688536539103493],
            [10],
            [13,17087887408475942919210216160751715329,444108546706459173761532573197988724743,448217734726617114210319505782139781125],
            [15,1053826801195571278683623672071797932045],
            [454181758079421603677245663896309],
            [23],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 107
          [[3],
            [7],
            [10],
            [14],
            [18],
            [22,1600164088376897029385478525357259964673,1601324728984056392573818482864850944257,614455292067866515969172049427383713799,818357481749210050428458989618880316417,1680542712660141710056590102641831526657,2382690245399430480151676050016156778503,57160691474454537857515260752459137025,2183925484730319934503606557201010131207],
            [27,887929515324058742695670348669885415681,890737221440494300169429671941782438145,12816115971085004781252067458072183297,11492580995035483289826749164470927873,10186860311981199702944296968431075841,9096073802014856087817942499701817857,7822609222557541019314706423745085953,6566285007010534291125830074740769281],
            [32,1673501934348912239308544646053357879309,2060655351481854985688514131012398612487]]
          (by decide +kernel)
    · exact sheet 108
          [[1,59478735666333718059021444844794363649],
            [3,2121147790331498071003382076391014350849,2122737825666799751393746123020222939137,2127146764533845853548927308156069298177,85016239338295004552718044538885640449,14625395609337229924593434823488176129,2832197190876269039304217059940144447499,8777818028314873458638696489901883393,2821817881439787479846799164459901714449,1941679322005671972784725314488762369],
            [1298074214633706907132624082305024,2157097675759187902924534142542923250433,2419278654272131454378982200288880295953,55975122066671523004755269110276102145,108045014266718070073167268261955898369,2465239646205199009116367012191212732421,2470067079945159896332124968049466474501,3204772585493135324893730379496314896391,45624824123706864327295210772544565249,95588410983352460218101863690160710657,3319374672159792328697031929257951494151,2520101234980975086283536362560578650123,3198925007912112968427775641162728603655,1116145740159735122657394008831275106311,15219074484592695075734784417871169281,107403280987329113138397615260103415809,157270083715551145842549946450000025601,109144241898068157920907551521489885185,112296576683966369499080338914404538369,159473173187375660206809614411783212033,113971675638029045136665507379743627265,161214134098114704989319550673169681409,2481672555786141090034059338703807447047,118616483662571440822782311473474770945,180823445506710969163649553288572439553,2937233246241957655949838626170035699723],
            [1362545274238264811031736991688932,1219460976144303055590145133054497851905,2410510051801137898670579580490574462983,2238226839699473378223047168619083923473,3257309227160889406624603899856253616135,1057827382867635053605490517933797474311,1886041372407206705322518994022539132947,2466925068224954117009959907840041156615,2532468236543156126982422922802359697419,1117798292899225700322042112391888044039,85154293673819181559897002436594763521,3162100248360725943310173771891669991431],
            [10],
            [11],
            [16],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 109
          [[2],
            [6],
            [10],
            [14],
            [17],
            [21,3044851162397720185568965000800279801089,3141634470436476130775210942572992667905,3774764571506144374298236583857674125319,8034739603610755042727237070188446351367,85801461863012036487039148928399315457,3302233754561216534282736668608628655105,1421223732138360350499657965555159793671,8338562749790730295696502952884898889991,7662955674167325101763698048703201411077,4124522946570052844235548907332094787591,7676702546028385596999196290190181793797,204481500762079271614520162907035860993,147244886045696364137238697964458355201,199838938333441818861160332876671942657,426083828783950499950413756360167526913,562694855248504920227990317370838287873],
            [4087635822714794433095210975066802,9214639879812522336958870472735601590277],
            [29],
            [32,381454933863511608302551765614122386433,387492099277235176034715255159398745089,393448006669458022746129187480604394497,409962879645608762963433379813870683137,312411448293241871450679239319867951617]]
          (by decide +kernel)
    · exact sheet 110
          [[4],
            [8,4810634973593667446366478875240649525761],
            [11],
            [14],
            [17],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 111
          [[4],
            [7],
            [10],
            [14],
            [15],
            [16],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 112
          [[2],
            [4],
            [7,1360517120961757976178274418708829454593],
            [11],
            [15,27483362846406654638661519965529720685573],
            [19],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 113
          [[1],
            [2],
            [4],
            [8],
            [12],
            [17],
            [21],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 114
          [[3,104937081619911980709855898537705159393287,1425690387591980368845291900965921882113],
            [83076749736557242056487941267521536,198109880359730193712783632059282469224459,6187499043930861933532623725411342093313,6855564510833581162209659134913101564929,200928890474726092570708141318458928070667,70844275131299208377481528879801158270983,6023509817315469330920594533291979711489,159316708638907427415851109749306371735559,10146966681755666930762769288502049639425,10258388180042965796843405209230783679489,10673107314727859549189393012038251187201,11632016914665877348946617444319633476609,158732895084693941639141872934165148467207],
            [7,169499069014679830106315242356462993489921,165539524314948492370517182145555034079249,167751359699934592383029117093861527519239],
            [10],
            [13,548771298595103311819146490778679250945,4434596051364651266381324226193280140289,1669428605184523339766856053412290298881,4915609258844361938382886952350557809921,12444260712777223605338613529034640856321,31370538676634565153622257354961524293639],
            [15,267472865681250083523569895770950107725837,242929626752129893935299452722535952416775,182545289178456150502116108724549198938125],
            [110366167213299449693570696326803737],
            [19],
            [22],
            [28],
            [32]]
          (by decide +kernel)
    · exact sheet 115
          [[4],
            [8],
            [12],
            [16],
            [21,199595610902151279408599564107881222381825,205706371886571920134510258669438219916545,7041557693633828011360561465362370207233,15903947893261423917944492759316377768449,206244370356698548243851747717828987393281,16225566892441457640360845104661482836481,24968672586172940538125745009344333284865,25285962712155131449738180892982017328641,8861444354676082119843354023433611714049,26165762511263003144810068348148761822721,26466940248035160924192185222070469723649,4022298353449577374156569314627148976641,9696566820235507205399872193767669964289,12765404047181060271921469219309999425025,4560296823576205483498058363017916453377,27302062713594586009748703392404527973889,4846180378402902125645927114435787624961,13303402517307688381262958267700766901761,13589286072134385023410827019118638073345,13871321739674110278177436693463246112257,437938467378112856057459771588870361055239,263392276515412329041795620238459931787269,536635278854252152271656565414148961075463,14258687259123469368128197520896279379969,16937979636762043129228612896306306948609,25800369836389639035812544190260314509825,34543475530121121933577444094943164958209,13152769566630419361872230046743032692737],
            [27,414043385238697743311105975033222663176453,226935506164622145806695900027757440073985,243705546713164389234984493384893453107457,3316550493065976045591357017832865923585,2982285998204079447349449255646663803393,2377037719311622824340274076207050392065,2055418720131589101923921730861945324033,1163615579419449130189495344865565737473],
            [32,675380243033978483250977673540820649639943]]
          (by decide +kernel)
    · exact sheet 116
          [[1],
            [3,104484164412107914171760411732790425485319,534670218461157757047745040019405786841095,263825569778564858517959324828244403684097,10571719934994880495710093062898595470593,540452405861364915818747113572828384673793,18394109445571490254934436316375842033921,11245365497304549272935479440815350367745,3369651517653438537300210083079696678913,2032929989697874959518487440463494381569,376638696738994056839628063360430365474827,451710304723282660788795654620136603649,206632048332472606419350481924819719880709],
            [331098501639898349080712088980411218,714270165934429640698127708250519060414469,218921681426606508315414784914957452509189,793403165409666749407507572531691525177357,271100383192175398380416864124769143947269,14419739928966290693001876510261853886465,27704883253989995302974914700944995257345,33023436980244610934591454316448515900929,632789888222983794652794757823896929435655,918826590805506283377022522308469239122177,906268582524859629382563988462154799841291,284711677869012936918951848422039872405509,12326208177561986702397796672698970678273,24944728598516122280326870722098328573953,905015898826520491754229211206653712465933,864542546585960503348681591279218653593613,37393408385098643828121034844195589721089,285947500906442924046185885121752830377989,673436281903917025082522755358706875039749,27133582007496397098141141813735084333057,27585348612654633767214317124617646184449,28031034605803829231536860807532582344705,28403356401205674518833323132858835736577,28838032310993771395549094380118733559809,40870491937678338377187355315300787555329,29266857643233816358770897507245540317185,41316177930827533841509898998215723715585,850485754431868296503438056308319252905991,41384490706191770305879913986390416496641,43912472721714641765419441754265098667521,30455928497516669654416799355240713099265],
            [5],
            [332306998946228968225951765070086144],
            [6,235619123108381463570676609081647040257,791148992370617192099681501653644077957127,181814757453453702242387380446798004748557,659824987227079486543987771061436146581509,618194194900805976227125883967702505095175,444404298947073579810593856209897078587409,1237213933327114315251712732276544836353,280261765119833175184161811070062186004487],
            [7,816418049854794332945717778442548354744331,302039836602773236845817785945695351537669],
            [9],
            [14],
            [19],
            [25,138707867247130105742748531400920915968257],
            [28],
            [32]]
          (by decide +kernel)
    · exact sheet 117
          [[4],
            [7],
            [10],
            [14],
            [17],
            [20,829824817644431129352283907240104736003329,2048894085225315983632803588763130625392645,1666787225119265931620854944489934693728263,2052413284421747470413091138583797603368965,2185846586643495901938410169710438475890949,1664361367034665609963526889183015666319365,2055799349471638876868270288768127607111685,2182506096781258201596184097029102242889989,21900027530210570406009033333087288168961,1661020877172427909621300816501679433318405,23088523511941758310869149820860451262977,58060946286867689901928749439591849330177,2454365011067956711327407745556714171269127],
            [993295504919695047242136266941233659,1265993067916662372148816338761998285275143,571520638547180720633153198048656015622151,62773525135833730034347738156623598995201],
            [25],
            [27,23919269899455886180703273671668246137089],
            [28],
            [32]]
          (by decide +kernel)
    · exact sheet 118
          [[2],
            [6,2151779821530396290178846559031177433401601,1790720975196535931152893193194731400659205],
            [10,2618287691548258274295820238468791690985479],
            [13],
            [16,3617733720114007828699129443550310707579137,3621753278665555144669067621844250131515649],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 119
          [[2],
            [4],
            [7],
            [9],
            [10],
            [14],
            [19],
            [25],
            [32,4026125727849597094582495059903709715955969,3876735350427723559358302638124050148557057,28045422780362190393269782763732576979201,541634290579187228717539079802403230450433]]
          (by decide +kernel)
    · exact sheet 120
          [[2],
            [4],
            [7,12166094113111417691173833524768162494546205],
            [10],
            [13],
            [17],
            [21],
            [23],
            [27],
            [8939659544277255425179226402471102958],
            [32]]
          (by decide +kernel)
    · exact sheet 121
          [[1],
            [2],
            [6],
            [10],
            [14],
            [17],
            [20],
            [26],
            [32,15821911256127349434074139817802035187089665,14688862463215936135120739187823218307563777,14752208048751702897165915084595223911137537,14773892845799298257281427499517586880004353,31672161103650259464994191514699559635995137,4125044302089273974183008048404667150238209,4188389887625040736228183945176672753811969,3972619534823070296084764887443620826055169,4035965120358837058129940784215626429628929,4405692184207317971924426255884017982636545,4359690727195637798274353503397257166586369,4296345141659871036229177606625251563012609,4274660344612275676113665191702888594145793,4253267416941114293826183094922971658453505]]
          (by decide +kernel)
    · exact sheet 122
          [[2,4620438509192388445666935265458962881249285],
            [4,198170963875285271269495574234261725249537],
            [7,42186292782983724154942215134455004873031685,40285230650749780053951684201838844694691845,20847190860332962390382875059047424525736705,40289229889128307895811834693264937867149319,141365924387165648982145501855837556967169,18517174132050769347487839874730121029552641,41315169923666121688475976139429678251704325,41014652080143938378701468684991755078533125,40618271636212039715302984943409416954576903,19910970706958933293833822266770643623676417,29167381193424544834760618352647313028153873,1340812754252479086154193316977148659894017,42974678513608543928250506423798739976519685],
            [10],
            [13,22529187203859808570236558022891420960957441,15711846643922959025466201223822153286657,73815681417598794834347018450025040774145,104691105338882032186316843603155127305217,155088993015485248438134161676839306661889,1149860129724489524806051661942976817595393,477924440302718438638735895957196286133249,2367743566801449618484311487792204030870529,2333708608833752519669297526580743281854977,7109279438296227918785319662160483381084171],
            [26818978632831766275537679207413308879,52308046003732381834005481332777900198789125],
            [16],
            [17],
            [19],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 123
          [[4],
            [8],
            [12],
            [17],
            [21,51187467682226592363186645754928165625929985,52751822494238276389019783562686756678079745,54295121667015652983102671700700451868248321,131635352295166357970053171914825509438488581,87187027141549580104414604744470226087247877,150763652052274529431210770952329779102613511,87400818492732792926317073396075744999309317,1044635926928160616458191632637639996084737,65024009551371373758870307668209901055180813,3282870984523420238286006008236449394132481,1120699669758956642369239087855122434101761,3358934727354216264197053463453931832149505,128928797838970723341446647574547655422116359,81535777099086128293119627721090653272670215,3635296389890539349566708677256352877969409,4427114078286947875667682244764987191664129,6695885969391612427753168656017212810596865],
            [27,42585536744488333821343168199173503075221511,1464155575880923885499588996600303093023233,1371529304117074173443679521140912833430017,1280149747834203190899297986653259828822529,1114689999591977861584164721973955512500737,1026767405691136142718594399565237414527489,940028217500754702256544739875785539060225,854456506816109173106616352756117796291073,62216747519493450067717399769168302994686209,782970722098954877945695586293477145051649,699512947419640277616267506819576762991105,617178483629551644677681306411229865574913,535952211378110771304897720199982750368257,388876879607243811913668151596156691415553,310723462806495617366494531677296159883777],
            [32]]
          (by decide +kernel)
    · exact sheet 124
          [[1],
            [80456935898495298826613037622239926644,944786818250389197838514296998625080387841,4011087280542244143275279291002668748446977,145370857516201610700056443519209272667209741,4912467870015458631749349615976502708408577,771639497243415430963696437957825251770369,553018675092844625411383644708839265927169,468381560953827956684729201548076403916801,141444086702595263803258229173021939760365575,205074093816566834397654011660099569582081,104615454793589205650616839292340305395713,51216150508422003818983593213051006835228683],
            [4,188430083828830123504058937995132037506793479,26899598241626067418945927642445303734796311,137690002207968986446458884087853106962366471,189644845784445847851474360655134984945205259],
            [5,198883558140641353101653805935435956962656267,154526255925586606263756113721496053954904071,6051336286169500582710989203100975361051905],
            [85070591730234615865843651857942052864],
            [6],
            [10],
            [14,80383678286154147856970532613864198206128641],
            [19],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 125
          [[2],
            [4],
            [7],
            [10],
            [14],
            [17],
            [241370807695485896479839112866719779937,206146452971432043410963411231494239699869953,206450707942755227514607601052364169451938049,212403872219478779514295962462528603904742657,212708127190801963617940152283398533656810753,4906684401512640031102170423816651320609793,5210939372835824134746360244686581072677889,5527704071170322375378152582387922337287169,6382869475903173662988027188809997985532929,5879380921561500527693784563202066927849985,14832321151942539015005042065597304516314625,6183635892884684631337974384071996679918081,15136576123265723118649231886467234268382721,26598478155277215945226025898074649882020865,27511684571366447276282078517334942578658305,13461368015370981680681798834945175525851137,28132704241024129620558060675906213595335681,13148754348167988902493104355269733399724033,12536093374390115232761626855503974757105665,19409293526996649564531747011711455713893889,28484381091415307772873692656720358185898497,37437321321796346260184950159115595774363137,11692438180837910687236524468499928781225985],
            [23],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 126
          [[4,270885361789836607759625888871790409938371329,294929534806074437307091306901405720249177089,581397104993596006931516778648568084110639111,31500800049359449974703413038830654397416705,847868689003116319840749311139402392299700235],
            [8,316951427494125573189443689727473463331719681,100793724852340444599302749005682281849421835,492627330984814532356695418017767956034420999,687618183616943082325349984974760626364894209,15977345565139616227590345925594144003280129],
            [11],
            [16,18226552626955983287441996271874006371220993,1621756250514021015627381739610246088247809],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 127
          [[2],
            [4],
            [724112423086457689439517338600159339817],
            [9],
            [11],
            [16],
            [22],
            [28,1034782794436910773769450815784325534730486017,989987484845048880661926227090371325294608641,151555235937236294851219568853764109156765185],
            [32]]
          (by decide +kernel)
    · exact sheet 128
          [[2],
            [6,214922200250183170727697454500171041615907841],
            [10],
            [13],
            [16],
            [20],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 129
          [[2],
            [6],
            [8],
            [12],
            [16],
            [21,2974085326488825829579308105414346592703087617],
            [27,6909304682222203141623557147366444566002749185,3741202122994944474535092862637976584921743617,3752978495989934598989511487274587353830588673,3769194965887090890073076516848220788345471233,3774746273931275302262647695068345708375376129,3780222863415092616128243111844004443912601857,3790139251216466625439625437983943070043799809,3795408656899032297947694954810077271478436097],
            [32,11042339111874928231945830966709606503751090199]]
          (by decide +kernel)
    · exact sheet 130
          [[2,12614735467566137810248552257079973476346691595,498105927193203077391976871785043703365763073,518236814896471194021460954866379651350134785,492437966965993323475521745629332712630386689,461788053612690554194448667988738486288121857],
            [4,85831473204147597440158291013424935122108417,78299160459009174633313878584376433920049153,46515836922957958775878576763914382869659649,10197963342445435578350372967609165792018433],
            [7,13649970408026638075112666723079414901517385741,4573108403991532637798543264549042055736789505,4586330254393364650213719699402293557245053441,4593356128636785546891145721837139159157901825,10321182952776809868609843569555810434357854213,5329510565651893320336618270307984146366339841,13466048398889139478042205397874271651557605387,13458746279577383059554744842173393337508036615,12018276736469591166081282437870646699616960523,10348962990167201200509290439272956038980960263,4751514365579777622930829010730228947784632833,4870778919117328975835054279356838782210801675,13426962956041331843697309540352931286457647111,10348951393619012932814089982305212685041028097,347463994917749716724585779386206670424508161,10425844932577218312305887157093216172694700039,7902466966268170538162850292819605739641045009,5108326288756267593195400503092602731880319489,4678686851444869179994726062652130631664730119,347463994917749716724585779386206670424508161,2445401837841373010883811572603663143195770891,13254645813915520092131422678255212501076410375],
            [10],
            [6517011807778119204955656047401434058380],
            [13],
            [14,16405086874537141157011811754835564986667761671],
            [15],
            [16],
            [20],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 131
          [[2],
            [4],
            [8],
            [12],
            [17],
            [21,13126102610430042799779974547686079988967022849,13507105124140350127760029677936603793868264705,36570244991516256162508805274654859648814678279,15781642725866956592261575087028970856040628231,32834412134270888899920746597076224147013435403,33751007873842555100166037162031206713404686343,862525855818030735805410772533000632910022145,309009999238328055250718440915380931458896385,39301188422335747475992657031719613380742348807,5910176969143302590107101593968261784752095239,35025334511157810023596040930888468930647425287,32191633051442259125062901590059557919374966789,32249291611076592604471132806321365686538993669,908524992031942918684884186953156743378698241,889052673867259136051656038417481239246340097,1736257691944287936309004410364876067841643009,853794406129040436277852212142143901890969601,2309245866688674399496924890518171273425126913,835058741479918045138049485649222296790040577],
            [27,38598133490997630906560922449685217534032216069,349829219225591171674413519007704104073953793,284963339636966007340153400713170366014423553,262758107460228358581868687832670685894803969,222551388637367603558291304515599737028608513,15885722362294701258261067120327531892746289409,201186198319463065873957716170281239221109249],
            [32,28006758835280496876159089457957888830518263821,27521725219695323406114716300759572720086220805,1225569561456219585334710053543631637636647425,27925482540747521911916002886885059175605338119]]
          (by decide +kernel)
    · exact sheet 132
          [[19551035423334357614866968142204302175147,20125189780353127417046291417914610415969435909],
            [2,43106053262260227214244694957941557864968421387,28639106387100501852445145871609806743796319237],
            [3,3010463831228220375551716816442872834587426823,52279642345124139840885764172552460193780137995,47178140577721621523126855667752571981004801,1756743616901033994997504291685506987228987399,24937957960923620998248029246944808679499563269,25092035518606623481163806389196953608817410309],
            [4,36565583437670892625598519521528333296377856005,166047916455887964822122708594794056651002369,339385168849265758102371993628457102133580289,401897343442929616066850542455803023194214913],
            [5],
            [9],
            [14,20644554292595567315797036052422643509891170817],
            [19,5156720134279732237427703258694997085855351553,5192288622637050526857172497271402945539146497,3976208682747915270638649597667835486750920961],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 133
          [[4],
            [7],
            [10],
            [14],
            [16],
            [58653106270003072844600904426612906525448],
            [19],
            [23],
            [29],
            [32]]
          (by decide +kernel)
    · exact sheet 134
          [[2,186198314040667469810815639540357510917622202375,8263202766656335586761812847760873838591411457],
            [5,102675571014300671001331206985907175199848202247],
            [7],
            [11],
            [16],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 135
          [[2],
            [175959318810009218533802713279838719576350],
            [8],
            [9],
            [14],
            [19],
            [25],
            [29],
            [32]]
          (by decide +kernel)
    · exact sheet 136
          [[1],
            [4,9669870378682740055168141835546660403344576769,20020791335252569763290754297322584899001727489],
            [7,620787455430903736043504711294768718187709289217,622083309808199922225431268561206932806660477697,632205436972551415091970999050364679278771262209,464072460778753626666366220284199660510702206989,702226778777466589471763131084279448436755136519],
            [10],
            [13],
            [16,789322360754098173303317565531016623436264394753],
            [20],
            [23],
            [25],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 137
          [[3],
            [6],
            [10],
            [14],
            [18],
            [23],
            [27,955956761900522937941844120846939968897443889409,964544064540223629840098157949114464501573812481,965946071448080862189690584643683100799103598849,5849758162036003562385428342014624015287976449,4500790307299191400319632034524268448021086721],
            [32,2828629794226164474917272379466041301797181980679]]
          (by decide +kernel)
    · exact sheet 138
          [[1,1771253607584373739904986109963134037649873371141],
            [3,18253603491323501166988700929218330240960036865,1579238077578257867481827948113454528174506770443,10883583303802275274030629123228324313325764609,2393725046833944454128485320807766766815674369],
            [1393796574908163946345982392040522594123776,1134720564708181522588753575688233105156582342661,115703587942851392162397500078380406315043654657,2644206665113785806840085570380358556630735323141,2645942089559801610141811775376505924340190412807,1187825245931767687116412109982655289070373502981,3803840057809168200530090006721324553997729988619,105186979295558656746120496699897621767311598593,3803522797674641362497628066240512254942606852107,1191810472416419917831085014466212910611892207621,170924153107280144271939036596935363373647137793,172793495651089787404728938856360211770353519617,1960863197060940867233834510040748258876471968005],
            [7,2659855300966063814518209388421491297439703236615,1305136745266950862657055225318263772558311098881,2515968674559934617233952846677626749656232186625,2517863521039016229927993142176762722359773057793,2519732863582825873060783044436187570756479439617,2523117657285694868239068211758619955142595007233,2524916281092010617788489273501940429232284193537,1310433152350876206661690435471940565263711799809,2643871780907119039705042587829550533466887946247,3513708686725025217825249644801798967260900360199,1198768304918361472251244158567279199401758031885,89975253647418889654088246051202665324411225857,3426289321381085770327521477566765377421041795083,1273713995909397553889088057158035202539451252741],
            [1583633869290082966804224419518548476187171],
            [11],
            [12,77128014981143751043551148775262017353163146241],
            [13,1521074861024322886536545585352317857020719793921],
            [14],
            [19],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 139
          [[2],
            [6],
            [10],
            [14],
            [17],
            [20,3468176769988637223678092959542049610804887098625,255223304205646482140518920634436030207473095169,3578344541116759363290002896081401497069347932417,6978651543509966734172369535363160393311718998023,6968476757242295266643751843677128688974476869637,270185278126852448268541286748396665749180912129,126620905794870985860910419655573251462673407489,131673829739088619711684540986602512005449063937,280360064394523915797158978434428370086423040513,6954465727251152231147551658125509401553618337797,84479504563560524761602876839483628970121761281,145684859730231655207884726538221799426307595777,231164477298123459337710519758727201599176902145,294371094385666951293359163986047657507281572353,93505621104544511903696656365969987333096608257,299167424535842283425148661968235588413119402497,244986923989282778611593797267401490867989579265,7285265635610953802083470682355638061339630437383,10281992201425704266258682775088757823079275036679,5322320570691799494041977806665555022125736656903],
            [26,2409492082297665125163225832919020687151113699335,6963491843792136218289645437651995759916593184775],
            [30,72639020268367002414377340050309806105280643585,67030992636938073016007633272035260915161498113,154973576405034209555646788452234617566661989633],
            [32,8552744049885209239902969102587811777522537332743,11469438293461657530737172847894818953495518314507,137052547046525237468497798079412236822136755713]]
          (by decide +kernel)
    · exact sheet 140
          [[1,11007010041024926529274288193793182529307508473863],
            [2,306706408276646669199359165059086416362285979393],
            [3],
            [7],
            [11],
            [16,5301124733180110860696298097315635070086475678209],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 141
          [[4],
            [7],
            [10],
            [14],
            [14252704823610746701238019775666936285684559],
            [16],
            [17],
            [18],
            [20],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 142
          [[3,47539688738163192077459994764709086262135551033351,6669049447260233232027025427362603549633569947909,48353528959812022907363270896390710490502758072589,24261334621991982743957204442283502208636718612485,1381416556506623142695220597143799643326540550401,2163736411090958793767794692713098697348162585857],
            [22300745198530623141535718272648361505980416],
            [7],
            [11],
            [16],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 143
          [[2],
            [4],
            [7],
            [11],
            [16],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 144
          [[2,3008639754181913746484308327505049695687357501697,219525767012616636115697551173520951451220622114827,6137919172519256350774604709782245911773841917185,8752089124589926880092290379582000599325642993153,2813982336731339639020438535704150025954634502401,11804063831121954279223974807534057374131299099137],
            [4],
            [7,926672774950899107183547533746213296782153352961,158393003014696143716567783674606712424923528909569,211417987228673384711238267742895907216057173761,171694178165525928640545946184605391798256465149957,160984267568770125890401954679831095521783889744641,84004079925671753548324856221628410618900512505869,5432870888192495958247263312773374192132267706113,179915124875512257555441673368634483783821085704197],
            [10],
            [13,4662172776107224393298906767394317474129534059521,2792224653198968617779516249986616441860542581249,845728783765898044895319122612841740820019741697,215539227285453016186656491166093882387934441439237,29627573774943927861947327066881215744092589064203],
            [16,219556536751075464974449741318495435791418140721157],
            [21],
            [23],
            [25],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 145
          [[3],
            [7],
            [10],
            [14],
            [18],
            [23,432783377362137593534099639434765094727348367087873,433106764494567522100549183199950967402086009100545,433425798955377701195211993185559474861790564931841,217911514280354161356754888345132768538605890506753,454855736729771368218957142955102962398812365347073,456809825152672147886470950509020003176285485619457,16248761527793786787030460652041829206590699405313,179617910448044734531180351930657019948350588190727],
            [27,244289722521091440161101159503639797085698599616769,244678225263255642063776108840197019489071463858433,245061498901691112957345938487824720436908669206785,245755487385582471624993719200402185248074426679553,246124261472871147649798456265962361201276012658945,2941540774285947419708018448449167394256651682305,2582627005874495938212357214639596502089026372097,1932746614923648863981605088732578699954837389825,1587410844111024950492761234015047674734513619457,1246723165501717489541801547234869054434775532033],
            [32,566839493192199901082166258711213401185163708071943]]
          (by decide +kernel)
    · exact sheet 146
          [[1,730527676573261027920978959975437099386628152885255],
            [3,4237713968336384346738172004703057589638683295745,593380783507302847597596093015325438545226579705863,2537250885293966662211429429161347903491811704833,214334034445766281550318516120373416366889331720203,560073894763292626152094173514044631749181440001],
            [356811923176489970264571492362373784095686656,605885792211915123314564536937852380201374288533505,800517144867966960001423348092251876635630979842059,26346693176766634532187543640796616821452406918145,29672838230596153547678558088678127677201102801921,677398976765439329306721550844871064258889441542149,678725931647790623957014345485703796028695458545669,958404697820285004443422237811088691357068909412365,304978919178391791738464227395026630321017147293703,26492658174220584174995911721996956220385650025473,39995104293061317730443359956890444148038732483585,879916784975050986226416544037343920886608170975239,835703063971514297268761456277055945791203158327307,960105160903327422127948980386630401043215781003277,649798798897862168383473016440177117293640130887687,493751591839789782953062628558252566523123384254727,43809302912689914087721191437428196684203594484737,44287854603905182729715406415840957873760428231681,682374473689875338393247934385058378709991382974471,46069059724402220661276147305713927803966096018433,49730719374061081223446500964257145135947327605761],
            [7,680674010606832920708721191809516669023844511383559,342951659887672429627065596425927150824317356356353,288814064941548320980625034211699689652348647309319,290269396114460050505366547591971494458280725381127,295818009570848360472297724088825760318311568129,705398584588949662066756619913044510971282666160139,284846028335869744641845659886229397363577731285009,503512609006627532592718270993689736734926938439693,8278033642305295552844545437819115148196491498241,859445225252516911814865520811504481004386232631309],
            [10],
            [11],
            [12],
            [17],
            [22],
            [28],
            [32]]
          (by decide +kernel)
    · exact sheet 147
          [[2],
            [6],
            [10],
            [14],
            [17],
            [20,7125249122526855354495949959706944780817260544001,889158878693418425117624603942295205222180830909697,891469564527910325826000611501075712963102391735553,64031540300318203571940037382885118876978358129153,2203033383623373455504035975851430600129870541357063,29798129552355495102832307121415621906926538006017,67861805624146930900713763108059041575655559270913,32402874836879390790158436193039738217260522872321,22932378744598790195003142770438313872480821187073,35989698514612007877185683694254275797000307023361,60483731764646901446486699357764668465518620509697,25243064579090690903379150329218821613402382012929,26470925097535575929117261812658931925296866529793,62794417599138802154862706916545176206440181335553,64022278117583687180600818399985286518334665852417,1136917952514462999777682328020778695436748702416901,129980194948801642947912152728858743290254472992769],
            [26,1133087687190634272448908602295604772738071501275141,2159380094587066031176976595456243902265514026336775,1783959537587114167738182038338441419394777072206085],
            [1154469090712470482800279601829021839140449544],
            [32,13633755655770852356957409079512873357037589912577,15270903013697365724608224390766353772896902601729,19810476730827709225377084509491002897255066917889,84787425837121011354648989780048624918498359052801]]
          (by decide +kernel)
    · exact sheet 148
          [[1],
            [5],
            [9,2556347721857103029391721962021254653123132641074177],
            [14,1361004808423090267906350731811394092510531394994689],
            [18],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 149
          [[4],
            [7],
            [10],
            [14],
            [15],
            [16],
            [17],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 150
          [[3,4985267935046345906821586189147824006261848302490625,668063045781387765668449833573690740008972347268097,365393268652641187234271729564587252396781582553345,565667151426231113908850698030327810226316506891521],
            [6],
            [10],
            [15],
            [20],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 151
          [[10390221816412234345202516416461196552264045921],
            [3],
            [4],
            [8],
            [12],
            [17],
            [21],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 152
          [[1],
            [4,409509572327581397711025644797419161651801300140033],
            [7,40696567363195920236020276485205286371203332233189377,43200347342199095356889410578502555811919443835289605,43285272454669578214508149435515850645187028923514885,56531172445834253456732523221102687116439610950156295,56363154449059367979449324477355968143048217998917639,19548372945837907349025126660531999838021563264073735,43810262194506074456687650437140159713354374096093191,1410979609056111645754472749807177145963899404420865,10175659619647704804532195703622379988709566156374027],
            [10],
            [13,73115599373334176153760597717103377873155030066004235,142361988383224681881858782529558861416023422013441,1210489363175704290812946614346841836506876346434561,48044574996313062587429095167719341449244775140383745,2363568446528421139376657111419264834020991614263553,7604823548064478213101689070858784583265741522141195],
            [15,68943086648914824937602301274879587478131952858693639],
            [31170665449236703035607549249383589656792137768],
            [21],
            [23],
            [29],
            [32]]
          (by decide +kernel)
    · exact sheet 153
          [[3],
            [7],
            [10],
            [14],
            [17],
            [22,51568876368531692076466832536744039300538077172335617,51798433083906579570036576376821769705641423358002177,54811567412084018093758890233471551799803138671911169,56409607779349214960734947386501844796790427199411457,56639164494724102454304691226579575201893773385078017,114153757532767125552238967517308545348681977452256769,114235430354734531400472646873624323258366343745068545,2488671624622439409129487825843813673649451922169345,3374398375907837445782121493091890444364045634962945,1052784604592164173920853227818781660093992849379841,3603955091282724939351865333169620849467391820629505,57636859897006476277662804967865712458733143161177089,24545781631132478485367120512201092034577942453813255,147150197912740399354738424992375593031851851742707975,135264792545449625358817284522579528261627185301159941,135506630072758148808833146345871293626674331900051461,3972254457465292604907461260344959473856141235650561,7039095311099542526883146302624676908604692545409537,3824370564057810959571396776583006978437161342795777,9442381904382621646978093924213563602559111623804417,161649008422572175160382647142618142401606550379954181],
            [27,62629988047150413952741902942621157538501907830997249,951925604039532930921378637438489076600849028219393,858790109899713503783910033064957746276408128569857,690150908314113347545499319908633797163129062687233,600538805102965073517948212977511040535143669694977],
            [32,65868037118454121512985957945723818425435355243413523,3801590921431230580595390980988746228040906532412417]]
          (by decide +kernel)
    · exact sheet 154
          [[2,8790069754101218643139346755332733755530311731118081,8679686946231803025791235816815955882553196590792705,8268833894824656178835258516792092595800405664464897,8654045574687262822811360122148061286846901054472193,8221212730406482605442100085908929593806923782291457,7706992513696837731815372350547909890109856766623745,151594236738339129768599588031025243519352018942909697,151704619546208545385947698969542021392329134083235073,151904488229569256682230259814764331257944872235392257,120526613927929770224267178662853772601699937933067269,2817838335348963861801726047589045825619100040895745,9270320817852605210014207120567799895956535188194561],
            [4,1069447757242697442587537305802628773926974548213761,589042241598757424196605908653725004959775272337409,256427227349221844031806844331101597969789813915649,104714519957937156797060995755659922347639170196111621,153607726052615546838192535592146512065234299105247237,4687051683182893658527451485169536346315530733813767,154154961761107672889480605663732471291431441610397697],
            [93511996347710109106822647748150768970376413310,180926652275133530307185684787181319366344603615035397,2242147819914764288542714568615610996316089528638977,148966174207650570886621737959163094436221702506241,117321936113639179960572849167145005770438324346224901,245616948659399458241940156209314960410401026505768971,117386767236107242547161900225186636104143605759017221,86298127367420469486769427486503042780821992815404801,117504641845877951509632758927596886694085476272636167,221655482458454603352368142864660339759728759483531271,3269946195435086841986795135196522951577832729355265,177185208083566418836584251615427634836025416305016837,128946691204597901394200141109573327996276954077921541,176845507633684487406109296187374455502955075952115717,128838733920660150302406357349172992545807167783239941,70391261760930476518207974161354399895422827979276295,5357812406119562237374380140492225485097988815871489,119680296724205602679466728442674660468915919436185861,6199813633529952934028781989067273536062654470031105,176896884767515715955224304883520831917054529440776197,120590878850480614404355854101072642808805319576453381,34531790329094487570299619971889083426755970991873,169666987364811440294338952689697366430287406453686277,121900682371605506040157232897081579549301063418183941,85502246221032501423518407995049122201209976630214663,170016020292445333072173458446403840136204366407729157,122245017444667837280511848657198175156956082696683781,251988863254322120845337067803357550219332431844097,218454423381577345503344564176971932069342464420741127,172906832609869330812687243067405356026168560273784837,11344123112626940590336673215298120733608688511901185,2191667262008792788591793262239817871473730154861313],
            [6],
            [7,30975189389563419203417647273273703285270022939082763,178893143316376709165649536142211251274679259969749003],
            [10],
            [15],
            [20],
            [26],
            [32]]
          (by decide +kernel)
    · exact sheet 155
          [[4],
            [8],
            [12],
            [16],
            [20,227615248672693026330193153114750373578180950090126593,227941939960562649723127870540013485216918415261373697,563027595452531848359864946820798699649532298626859013,649239666038422984424739441181551337772890942931992583,419987822236358991244922204091838834988949937612783879,563994945561765942159928394113965761109720885022425093,373090842665007705110114065960990558415047305341763589,553118571229336436874321980367584351660011712840925195,374009069526507255084393041321301480035460690084429829,564925700035456322900820409465183024325499444899872773,5861264685795199790002059054755009392657747517772289,277901406934519578044061634699144044420552029776576525,15474411058927516270381849541110556168475423827625473,6187955973664823182936776480018121031395212689019393,15801102346797139663316566966373667807212888998872577,32880807450155004306578314481404120980837541525791489,33207498738024627699513031906667232619575006697038593],
            [280535989043130327320467943244452306911129239935,672844785359484003933567841863702256630225706761584647,612543270925302839228605788953226368355475293182755079],
            [27,778127295111594387733094429110471528847302667623989255],
            [30],
            [32]]
          (by decide +kernel)
    · exact sheet 156
          [[3],
            [7,720185147561197891799522659562578658677761936264265735],
            [10],
            [13],
            [17],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 157
          [[4],
            [7],
            [10],
            [14],
            [15],
            [20],
            [26],
            [32,1067056020294912562924122443689859110638664664292720897,40733074501029869765552941231872633637187085777833729]]
          (by decide +kernel)
    · exact sheet 158
          [[2],
            [6],
            [10],
            [15],
            [20],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 159
          [[2],
            [3],
            [7],
            [11],
            [16],
            [20],
            [26],
            [32,4029280349237916284165114510119499202925223422732337409,4065298107048823454996729010953298098535607975592919297,4071178550230476676069553924608034108032882348675367169,8573255062966677532672202818714072206116213947682218497,1206746082053870648559237832644057174438801911421075969,1200380853126252364585811462713903642581940903685652993,1194101297834125609465563373767171390252576131258253825,1176688995867911921064421322490164283969181576138064385,1164847881061310256654798418155522269331142985478046209]]
          (by decide +kernel)
    · exact sheet 160
          [[3,96268241109577449702591322936919663021777750511845377],
            [5,4748090229869721877029234676750690656001654577080107013,482908771542979569573766256856449655810368405467040769,11078178411037528809160355750034084800864861682103222279,4987542658130017011147726399742926465942082564921294853,8204749271913987199738455074127255081579725828008902917,714520608894403742261824761642370786421097229198298113,722361199803274703692257979848685465750796393308228609],
            [7,11167514501831228037379848511466582844705459014790283271,5466627690494772850627966848455657177127647552459442689,14717855320594014847761429939516069111959367097289277447,366110792706320922660836145992775334091822399585781505,8743517235499651251505061450859785653945688800651575557],
            [10],
            [13,17955470140336222593792747137103527008558839759613132813,314009748168598226057321968373008374986281968511550465,124235262860166243280999065773680913448434801393075201,352664918832037528360150863181676544386294953121688833,657976002790131194839407229334289399023629958913786881,8081717004556018197335111632783223572516050470306709509],
            [7574471704164518837652634467600212286600489478315,17445378681136624221064147486884480862262127129735725063],
            [17],
            [19],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 161
          [[4],
            [7],
            [11],
            [16],
            [21,14057459885712358796336569626162376187832853634837389569,14487466462155905091430262172554970339940797268520539393,1106973437561499712225160040054015976830987406275777025,1722214805441967966969466631180770970483318690028127745,1129605362637475833019564910916784090099826544890614273,1744846730517944087763871502043539083752157828642964993,29168788699893872035673297092918269057823811824753967109,1235036576444725208515344931907523161223465816446734849,29110022180757900837319442669858370074117355201223327749,1850277944325193463259651523034278154875797100199085569,295211486994444192858032152715267032067312303869268481,910452854874912447602338743842022025719643587621619201,1293803095580696406869199354967422144929922439977374209,1909044463461164661613505946094177138582253723729724929,1313920362314897403130892573512104912280001674301673985,1929161730195365657875199164638859905932332958054024705,968428398321428745070064470229764631896981674516743681,1949008225933445278995983248223593937985633967207286273,30444945349000369142931889052397040956055539440233677831,43066679781494121136394200358261790781516103195962507271,10165263515663941995524276603939666655057158977984790535,1012106755315920639669838271471489843103119786803003393,991198512892264742522016356254650698223922015843188737,1204071759100102167103889404980410427833595161998335489,2442948395740801305960685770992331209338382709805221377],
            [27,29147880457470216138525475177701429912944614053794152455,15956999174972675651192935591409814266028335143634010369,339040790717825348254734862685940555826645705699492353,269391582852970594650166657577912130693067485218734593,245548896353176821302974694858288110130010614908453377,222027123626563937011675040239344072140913122578661889,202377260747263181305941552290269179157011174042501633,179436562325209223154888468915901753460246913436484097,156804637249233102360483598053133640191407774821646849,94049570183623233805854875771884090696280511315051009],
            [32,5588685135489931317597057437705578249080139382393798667,3848598233262185638036173699845845653582126313067995393]]
          (by decide +kernel)
    · exact sheet 162
          [[2,46068210848253486824121834335006043137310312083847249927,2264201348860325226481018067924456780596441869369606145,2207299819871472550559483002978470751758425858636906497,2075659444393803462911040702726049707611976702625972225,2187567750871035820301246833564449892358692610687238145,2212322620537449566886973970116389789020835452387721217,2130666221882183144379711768618463863520676599954538497,2052310863034221546574572537871931885245401101913686017,2101517412401569831240443400839172075602601270709452801,1999025846404514056731269468366042819374227443943604225,1976919750665300706562319294423333564767337751840423937,1969877036923900743592001100586751031456152114698518529,44152591422171125751173900551068156657786888181117616151,1595711352561059534661717778685781660300514855395660033,2416033176401683874320793233521454985170289900398380289],
            [22723415112493556512957903402800636859801468434952,25455975600049483315460004638378551648560122278556073995,27559731275165450705316161733554949003471266442156900359,224950742459320313342842842679496106414552454751453185,160816650689737358217087475149415248960858032913383425,136094775485412876551257746488939647094510001112350721,38765030344022133058315477323169072820897108654213169159,59461177496123470371486512128932758856760742429982721,30312368015510157232218144349640970938685413184897025,1812039733851533665469152498657481901075734261332246547,58287896669889199892281701007151484139017054761430876171],
            [5,58562487270997425601463238156594477272558939034361856013,459435246705422056741056106981381028653626327693024769,490797610340905902462788979806639745972422984132746753,894602059536107359160736245622734717953418967611089921,547585025409378854271837741571229504213311262988983809,577760925510680348664377569388253655238430114475433473,22958181747715151544281639833373924682665168223132909575],
            [23384026197294446691258957323460528314494920687616],
            [6,58806675644145013011711657129885586901926474510375976967,34254523018844723715362633697709237709001289703777697809,43423707967026703472589871628199259621765568313964756999,34165170589370447164237000223992380440286547955542786061,64784493808792152387202536655832740878398978051740008479,21734481765108088824127663851611501288119342849719205895,2775211818792126575498530818009808700080931882160422931],
            [7,531618944966488669284010770902086937253465692567659777,40091764725349672992313748514936907516567151307130369],
            [11],
            [15,22057164962132723792286952374691097904434306281522463233],
            [20],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 163
          [[4],
            [7],
            [10],
            [14],
            [17],
            [21,53304916583745110605918429569624194182655242774677029889,53389690580188821800041778770405079589101667202446918657,54883080159015679233677523854534771455878215291190848769,54966713128710302822268811515402128035395006375030107393,58261825548422254039408979175776187010817649204208407809,56710206208786403641748845851854052388349090181088682241,58346599544865965233532328376557072417264073631978296577,144388086554771018649012168581585427368734388058027196421,156563276885254418321755595598007015431237876607725994247,21874373876022756813985662403617765359302881887767166989,117155521465512456599095755718877623868312922940745187335,165876679726982391684556155234580565229769957272658640903,3953771119298283464097285460924393753933034480608019969,18840740773551684870746128289018240181887792626872025101,4038545115741994658220634661705279160379458908377908737,1661212613914745227834695958065615765286924857211490817,59603305713347000822066454539873672903093414775020585985,2417734744819245167526872264474551711327912474364371969,2507043975640603462570400640605854855567767015554049025,2668755013081684641745387153599549909308421528390755329,2754685603604531475386643147656622589376045132818965505,3568060355326714102276785738681411735394803505403461633,2768078942928763070835385110751468649330928898489199105,3484427385632090513685498077814055155878012421564203009,7791194777378300661268084066666852499761881345945899521,10252160248900173680245310431173872474371206480951576065],
            [25],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 164
          [[3,8543277151753809099010515790608542120973249770761684225],
            [7],
            [11],
            [16],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 165
          [[4],
            [7],
            [204510736012442008616621130625205731738213215914593],
            [12],
            [17],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 166
          [[1],
            [3],
            [7,49281718832557844841119302666895136299609341874297396737],
            [11],
            [15,532060538024126743322066736023120511204614598811386881],
            [20],
            [23],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 167
          [[1],
            [5],
            [9],
            [14],
            [19],
            [25],
            [32,1022937419041180886687531493169040675694350853933489258753,1024654092469166038368529314484853605174890948595829506305,1026347660105482166037502889617417575910105968043574493441,1029414180519179705435191522752705422855113935101811294465,1031043679124649986132388673454824727010470353082079576321,1032651245279434435443172184225188183606787734823493763329,1037108794582785139673864549352102002815336740934262259969,1038634726518771941168084834966157940131372380634120257793,1040140119973275165762728012861770358562674620143226913025,302387401480775836509865292838187341224703992526658601473,303934152110187079515407900731214649465921217406366384641,300647307022688188128629858958531619453334614536987345409,298930633594703036447632037642718689972794519874647097857,306965477500677105604271364240883005213259096615331037697,303719989588086232628392752465614865010587479116553126401,297237065958386908778658462510154719237579500426902110721,305225383042589457223035930361227283441889718625659781633,302003316160101080947394931149801935530047384454212878849,295822275831077254367845651377821326942738560132298572289,294170545544689369380969829374866872292571533368665309697,298894958396475298867608544884904572499991424711864353281,292541046939219088683772678672747568137215115388397027841,300400351850978523462251722780516990931293664220971008513,297243228110087413880732722881950117849824397948231090689,290933480784434639372989167902384111540897733646982840833,292480231413845882378531775795411419782114958526690624001,286475931481083935142296802775470292332348727536214344193,295511556804335908467395239305079775529452837735655277057,288022682110495178147839410668497600573565952415922127361,284949999545097133648076517161414355016313087836356346369,317485347369516568089902706578429756910839631603128599041,283444606090593909053433339265801936585010848327249691137,315768673941531416408904885262616827430299536940788351489,291054007500985204236702874178165956320903831624886780417,288022682110495178147839410668497600573565952415922127361,289528075564998402742482588564110019004868191925028782593,286517288655991953553196232772885182142263712906815472129,312660316177905634329118498997719464400243577198439825921,311008585891517749342242676994765009750076550434806563329,301788039891925513609349364781312492473818104902497600001,300282646437422289014706186885700074042515865393390944769]]
          (by decide +kernel)
    · exact sheet 168
          [[2,3073100705209855965922997385264500963866783081677986201607,142663759846757190766893133415439499020269468315942387713,137513424324368263035686303087406877033144976216185896961,142577878132263311955731339286307863620552937117640556545,128754928417312314933826650768974953871628222953276571649,127061360780996187264853075636410983136413203505531584513],
            [4,22563080838324963812785586833965060639831843013315264513,13381285514231265508660193888231833160027107319314120705,2929221970859189737826966437235939263295334608659808257],
            [7,3360351546765332532163290101184507090183353350168300945419,1255477108491461952400537272797206733511635936314253576705,1259111503055844221316316393550140478039052786161052748289,1261042760662327516957438942530430023704660392656185526785,18761006748089927306545814715209721226020253383058523905,2835912771614217507135409157453437932207562501981089366021,1466005080818206050386391428855473425190394778925674535681,3700552378916458223872818451994707101324805736253960159245,1274385480435529612054083177777918768282583446955359535111,1304516965799170395868004377666016627387435588224128846337,3693377774865035491694883962909790431753403986572101287943,3691370583592364525568693059048973873845001000559959015437,2804740126245864676112895843012319664349780562556828017665,39374583607304363373495057161721552429869608781216289537,2866874804685414684925877669224938905436211653786080641031,2857693009361320986621752276279205677956406918092079497223,2853779983553573119580362947881129558225580214466703287297,1984157373146662702511469781586360815671817919408325787661,1944312489084149592194152758880452776897730702231552131085],
            [10],
            [13,35273542101747330465065413901206268999038077677242221569,164972541904728813693758597646434130993810500954775159809,289386220328639458849947551979873804751133543512693565185],
            [1840596624111978077549590175626851585643918943231357,4427546095927357104583984048231119686895479089799727611927],
            [15,3989112037535740585029600743949003962735385012910935965719],
            [16],
            [17],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 169
          [[3],
            [7],
            [11],
            [16],
            [21,3599601987339088532125552789515716602277365684493131981057,3604954497399544441795395199811227423366440313858844532993,3709683670908636383669538081392220705216999254715701597441,3715036180969092293339380491687731526306073884081414149377,440435996355413096534317729009486886159322620786370348545,4329551296076215539477860309401391968943873258878925144071,446151787127980027417103545081890287390673311422509680129,1175956199484066530781378865494224621063842641023064211463,462000851317671420237343065533139422354403110927464334849,76466397267302393635047196313256658401387103764892881409,467426387090068936661237414383116088366974274304737216001,233968187444702266849589683641705936776383912405177927169,81818907327758303304889606608767479490461733130605433345,239320697505158176519432093937216757865458541770890479105,482470615988877563439824146686450228195827169928580892161,259243139536414731678090605290170777252502150359277307393,11037108563539125487773516314169546196346175020991439568903,4754213055332994837014359244021011143246996757042006786053,9042730107676682022024544787102652602109714471592663319047,247502052643239184152402811687531459464094252709460901889,314487136986806744711829063188644188806630144811963325953,474137765789425851044626445559246630496858948409607590401,631639555966825724259168932887695908871855757049892636161,232660313520931012000665025732269352282695702464309035009,227579610611982628993744300334577440077050644121074073601,916825954440696888244211814469465674757596693465912124161],
            [27,7468102163769555921395755021005225176995050981110942335237,105987468121962799118368146251190944579546282885439160833,69105284123593856186794897397380875474512500756203307521,63083710305580957808222185814931201749303542719776686593,4372529551717716735067659957926125046875483647941259231489,52180526612434151060884823556129968167052993179379171841,46386753792984264137517176615261331170230173693980836353,30321456624188137787532223711261446499477594236292301313],
            [32,9037377597616226112354702376807141781020639842226951028743]]
          (by decide +kernel)
    · exact sheet 170
          [[5521789872335934232648770526880554756931756829694075,12781445208682972714826263358612381221114069291784298889227,567117053572435096533702155228363179214068452784050143233,576063435985823085136673797419942344968117349482458906625,568730692261206821999286619260405476269013468571251638273,561496644564676800100760820793769921585585250734887796737,533417117450151810095700926363743391912577468845250969601,541437672699598631062645177722657735147114723236429561857,527796708442393513662759591929150134284094266796088623105,572313927257241708113458620776475975892049336559523725313,558514585395602780823859771667680664639513484797458120705,573219174901464662705532008706029776497692458254823194625,551181841670986517686472593508143795940409603886250852353,543947793974456495787946795041508241256981386049887010817,530849199941728920274772887489018941903988370510113800193,523888822109378326749831151970396054818510858551428775937,537231987255256875869639094874524173554156920230334038017,510247857852173209349945566176888453955490402111087837185,504588697342934591706694321647554884776126640932673683457,517173015390178706831523451803411987115686392731875803137,503532051132973589431637866009904386252665936291534864385,708048397961081525199238677354843893133592788758773695745,3325962687317204727201144606827660572924570184660713668613,8174920480811102126938012788659046761810981957702427017223,10207813561677343968488576471309919389630748922686137040903,352299206341005931474299371720628031505863752891405046017,562301593244205762427022688158560402672526164411784692993],
            [3,31268153201845523554655155132449958791622791208601518081,13719302611625219241841129380188278463018926523600732161,13063155106082551445774571322075419728000946542775101620235,7003495892425599323533429213204210760194460704047759361,3717845578890189088303310876494070816257442059357631479813],
            [4,13255085054680906359713291966284517328608112467841095434247,12882746782351112699814854856064796573887748541050452901893,12833791222502760901784795413960607469470565238143887802373,3922802023023295629701739611301344474718316999845584764933],
            [5,16573048756440579610125853254311415598529303143424968034561,242989614782891689954892834795439324487002246971309171713,320243407523473167204556637538968030273778911952962218497,337002134602623956992199078554930861537732254994918435329,385957694450975755022258520659119965954915557901483534849],
            [6],
            [10],
            [15,5665368530277519060625159934461898421378871758095374483969],
            [20,478112366221157963313619385841435936876282733753708800257],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 171
          [[4],
            [7],
            [10],
            [14],
            [17],
            [16565369617007802697946311580641664270795270489082232],
            [23],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 172
          [[3,2243281850763600438745792422018718856500219991398618957057],
            [7,40805539555853128185112414468651566317472574443486915854343,435381512345505227231143965915283546930756133506043308545,500049787342625783793564520788208469540630889963955907073,589100222076474816703991236519781112629022191434867108353,824190979921787355905963074877532552469267564256603145985,2853962938112631070231985554491083375579014181637968914945],
            [11],
            [16,22233467421760237347845952231488341740932738035565598343681,3318461870364135014136545647978646810265765223110702488321,2178868428981881308576859658893174284316937896257678501633],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 173
          [[2],
            [4],
            [6],
            [8],
            [11],
            [16],
            [21],
            [27,69584345728054821459719349093956839950222898339555096330497],
            [32]]
          (by decide +kernel)
    · exact sheet 174
          [[3],
            [6,168028383579783534352873843600511063174337647360678568356609,168384585318718930484515550463437353746691212566562213161729,171166934447476874734791738312114896382388825082910585613057],
            [10,179994108762864394558935817188500677280032762426688134146817],
            [13],
            [16],
            [21],
            [149088326553070224281516804225774978437157434401740113],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 175
          [[4],
            [8],
            [12],
            [15],
            [20,236327890649966106371794594055087724670175759811132591704321,228774174895675289985971913834470526847350999648076739450113,235724576475116677939439466178513062744673439461622167898369,1829111267721583173035894664515822577183842861792637774081,12784658228376888204796891444341351633084829543353256992001,719364672277069573465012308053785577961034420900976730053377,719711906566503014516141546380184084585838975357122195689217,24195384578949689639187921679976251813223726250206910370049,7526891917237399659368573530046680814467385925699333588481,6036983668946923921493192322432396773227795185029545985],
            [26,493623314513706135118895215096187078829509016341262308174849],
            [32,263852892692303587688860175745041786341558047664028554952961,264994025313961367971917421217531724058946593228385290092801,265384663889573989154437814334730044011851716991548937535745,576407771550452854497301946404355087696800931826377750675469,72322480797895166428632500416776737619905453627403303387649,80546867040775470172846239160022571548241968213579520541185,80124024087460171616206028727266231157799209362089405317633,79295335508834960734162979390310644405370716633338693288449,78154202887177180451105733917820706687982171068981958148609,77763564311564559268585340800622386735077047305818310705665,77378183587211733772356687259345607616663673991487006966273]]
          (by decide +kernel)
    · exact sheet 176
          [[2,84666442738445235568726842510674008199658309574262958915589,37070891683748371668927959172245621047750223588531238862849,36438662705976262785506155182330198985052722491615309987841,34623230175878009196673398335292263968408373658998560260097,32466434264051878864641319687956597581112950686915413147649],
            [4,5774574299634206102775613716239370036751340531313244372993,3136268236527169969977196569921143428936626178848917028865],
            [7,759527027350622202012189822066444946569270457236765075636229,323095562752742000886226511779190089582026293081245958998529,726553961495478549678066485657988378508523461322824143929349,374791474590229121114324302370394808186961450954187516156673,726544372233929425501056021172970042858706298074406174064651,979072687623682284225231924402396776926370393832856547361031,1788492726532263465291042367203164396835564075021664257793,343748727149379627628703406824348862580037583475376335555073,334719361215033501571458635712854383815212290409393440098817,929024830691005441348611435468985131669855553794810974044167,665718219136075469702805438098189751735452104527541931698945,743834273012155500102600348508425780529014568625604989353989,541054463044781086364623869875896869352583007978270749294853,502535839233761323992299758323932366966803377317854824825093,8394867371334631695292345040693297983956069450048152343297,25443611160130347859606915061964553798014275027832314005249,739612416670506554357032471407754414515462173382442648141829,731280069541382138574928769662010447696809857736676920262663,358331906358852504853564198686490088137948670238782031596033,680376281074588242707396182778242119013949997035375416404737,680897132508738404284090040267839878951156828719593612995329,681410973474542171612394911656208917775707993138702017981185,682341378483024032454834366568959956374726706699482605906689,916824553769282254405461860255638350429558836652481102741511,682835780430283756138961739107914080065122253962236597201665,359827768156580224626801793405685049479621712187249578150401,693965176945315533140066490502624250607912704027630087006977,362986312547305708526885106015294429549320846714600577368071,24587597761430670070297540049246049908848777034200596612865,1042366588477015869682177648719791678751605945541761792933899,752271698761432793169018847481411378055041221578666982244363],
            [10],
            [447264979659210672844550412677324935311472303205220344],
            [12],
            [13,417688523647670112115499695742075863437869673919197311403777],
            [14,941932960710828977460805017948469016093968258430337240858629],
            [15],
            [20],
            [25],
            [32]]
          (by decide +kernel)
    · exact sheet 177
          [[3],
            [7],
            [11],
            [16],
            [21,11731311916033778962867891383769187016024785092855307763713,923015587056501547577917224365842616168344452582586269311233,924385829631978260453396881401493386367147557700208682606849,951196498050305797573177459086227666520890646559563774366977,952566740625782510448657116121878436719693751677186187662593,980368346943548062262527325498048580308983510931367897729281,69430472642097330763704634003664090536261928768785674932737,109750930927511698306627510759747105800261111780698329908737,70913678483876501816086751620526461607448570557047648817665,111234136769290869359009628376609476871447753568960303793665,984167832158858954333372198702595679747421539794126775650561,2369057306068062391800813306941365332065114771961831748403205,1568347463671777731109828871112028827502034598012639601688581,2316456385862925480992059175748098232125425742080065525317643,76434281354214632684061237770581510873389176033167709311489,1572198786269872739565147074581682367298220939292343582785541,77823218511948396888578191076175537372607393857749566886401,21092875998124296124347792506012870536093935916156659700225,2513472318797204256979486233821090017644514775023210648502541,61413334283538663667270669262095885800093118928069314676225,22463118573601008999827449541663640734897041033779072995841,62783576859015376542750326297746655998896224045691727971841,134421052292849681647441646947028945866842798650571070448385,81674541110043405343896394545829077168793735137453547983361,135791294868326394522921303982679716065645903768193483744001,82992946302736001834902721316373407009848527838130858103297,123313404588150369377825598072456422273847710850043513079297,66583062074326268613595199502293755437334252908450605893121,124614064532841155427597303774265551798492845785911663199745,86648693925146498142099297266083602988259781474724871410177,126969152210560865685022174022166618252258964486637526386177,996254066774198316848408629604387720425985535733189894024449,654681825330767922117121980061962646548146843803232326516743,2818624524693859942098922329604711545413614177637188286414855,63213289754451060664719066577839657836272396458893732020225,82026185366317410000003950426112078319836154424207010242049,122896746339787901221200080312986303392534728145203625202177,59361967156356052209400863108186118040086055179189750923265,56742902018972669668622830635832658674386127542644290682881,236224922634513286744293934754002378723283590879618035950337],
            [27,2572683741333646653323555178825255454078411469126885123555591,26981663564915792494148073371153880342617713759221353153025,25335515822416516399905758342301700787988714856013225656833,22354857980302508105352406934801913557440970875407055061505,20770985335785395267676776452341949918434532598586285097473,19208431033334910537595203983548670106814037545931695325697,17666908135923608552680589818441553633160544288606480368129,16379134722265754226749639952210981446567546189340681830913,14875693110478026025362225080188437836104403606264716591617,1116501217344089593397966829868318476250039343318525381902593,13392487268698854972980107463326066764917761818002742706689,11929244830921720666986938548790796049691985015151073821185,9279771193487046627383959519902096289205101476834477736449,7871884398360724105005621313271017498977156341882682212865],
            [32,1130244890611520236123065841512191205396543999615250130141195,3544144043849850159490379689987073055000781727138166663413767,36408665905998605831906183501103856998472954497810914219521,87439245923476164753417949395521423191971920497262867843585,228939691009040919852516387984273700148151570477498023418625,1160414659836758139423738656523961733485912247102949557141515]]
          (by decide +kernel)
    · exact sheet 178
          [[1341794938977632018533651238031974805934416909615661037],
            [1],
            [2,1652386339586541409011514548435430464620893401910623721095179],
            [3,3268249088900550759305086522719845764253466598787985668177927,3146971073522135556809290614197301890085072071019858100225,1609072660811518201341354853686435649183293708741215649793,76709372970547003048663999818549233268424376218253852307201,80329258019643573642794767077997204821438298315316395142913,90903658946887562017287606572502051375549891743134456639233],
            [4],
            [8],
            [12],
            [17],
            [22],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 179
          [[4],
            [7],
            [10],
            [14],
            [4025384816932896055600953714095924417803250728846983117],
            [18],
            [19],
            [21],
            [27],
            [32]]
          (by decide +kernel)
    · exact sheet 180
          [[4,4900306350685385347258091586028831348994424044315958945121025,5183149473263871043359685879505147083096112966793257671467009,5333447665230827043334407131347200684976359334670471026381825,9860559925982035580600260400536629881237602381484737575256071,6668323093104380344513569907777076828463675480176583326629895,372895014285859035607315576252721773057443544572299746742529,587937458474735662502904252285164521132105853969167234565377,11401272049350040396216705752766843049244487839600615845633],
            [7],
            [11],
            [16],
            [21],
            [27],
            [32]]
          (by decide +kernel)

end Pen

theorem OMA.solution : OMA.R_oeis_a373421_R1_H2_R1_H2_R1.H2 := by
  exact Pen.terminal Pen.assembled.2.2 Pen.assembled.2.1 Pen.assembled.1
