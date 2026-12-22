import OMAStatements.S_oeis_a279143
import Mathlib.Analysis.Normed.Group.Tannery

/-!
The original Rule 137 integer sequence. Two independent conditions remain at t≥500.
The first bounds the difference a(t+8)−256a(t) and allows carries across places.
The second only observes ten bits of a(t+8) and two bits of a(t). Their combination
determines the difference as an integer.

The six correction values and the factorized recurrence were recorded by @sjortiz.
@BillyBlaz reduced the problem to exact translation of high digits plus central
periodicity. We retain @mw079's reflection and exterior lemmas and the coefficient
argument of the merged root reduction, ported from @connoranderson’s decimal-axis
reduction. Our independent checks prove the given recurrence through 511 and
eight explicit 512-digit leading words at all times from 512. Sparse binary extraction
uses reduction modulo 2^1028−1. The dyadic-limit theorem holds for the actual sequence
without either tail condition. The generic moving-frame argument is shared with the
companion dark-cell reduction.
Credit: @i-qedaudit.
-/

namespace OMA.R_oeis_a279143_R2
open OMA.S_oeis_a279143 Finset Filter PowerSeries

theorem mirrorX (t : ℕ) (x y : ℤ) : cell 137 t (-x) y = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell,neg_eq_zero]
  | succ t ih =>
    simp only [cell,show -x+1 = -(x-1) by omega, show -x-1 = -(x+1) by omega,ih]
    ac_rfl

theorem adjacent_abs (u v : ℤ) (hl : u-1≤v) (hr : v≤u+1) : |u| ≤ |v|+1 := by
  have hv := abs_le.mp (le_refl |v|)
  exact abs_le.mpr (by omega)

theorem outside (t : ℕ) (x y : ℤ) (h : (t:ℤ) < |x| + |y|) :
    cell 137 t x y = decide (t%2=1) := by
  induction t generalizing x y with
  | zero =>
    change decide (x=0 ∧ y=0) = false
    apply decide_eq_false
    rintro ⟨rfl,rfl⟩
    simp at h
  | succ t ih =>
    have xp := adjacent_abs x (x+1) (by omega) (by omega)
    have xm := adjacent_abs x (x-1) (by omega) (by omega)
    have yp := adjacent_abs y (y+1) (by omega) (by omega)
    have ym := adjacent_abs y (y-1) (by omega) (by omega)
    simp only [cell,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega)]
    rcases show t%2=0 ∨ t%2=1 by omega with h | h
    · simp [h,show (t+1)%2=1 by omega]
    · simp [h,show (t+1)%2=0 by omega]; decide

theorem unary_third (g : Bool → Bool) (b : Bool) : g (g (g b)) = g b := by
  cases hf : g false <;> cases ht : g true <;> cases b <;> simp only [hf, ht]

theorem driven_period (a : ℕ → Bool) (F : ℕ → Bool → Bool) (T P : ℕ)
    (step : ∀ t, a (t+1) = F t (a t))
    (per : ∀ t, T ≤ t → F (t+P) = F t) (t : ℕ) (ht : T+P ≤ t) :
    a (t+2*P) = a t := by
  let run (s k : ℕ) (b : Bool) : Bool := Nat.rec (motive := fun _ => Bool) b (fun j v => F (s+j) v) k
  have jump (s k : ℕ) : a (s+k) = run s k (a s) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change a (s+k+1) = F (s+k) (run s k (a s))
      rw [step,ih]
  have shift (s k : ℕ) (hs : T ≤ s) (b : Bool) : run (s+P) k b = run s k b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change F (s+P+k) (run (s+P) k b) = F (s+k) (run s k b)
      rw [show s+P+k=s+k+P by omega,per _ (by omega),ih]
  let s := t-P
  have hs : T ≤ s := by dsimp [s]; omega
  have h1 := jump s P
  have h2 := (jump (s+P) P).trans (shift s P hs _)
  have h3 := (jump (s+P+P) P).trans ((shift (s+P) P (by omega) _).trans (shift s P hs _))
  have chain : a (s+P+P+P) = a (s+P) := by
    rw [h3,h2,h1]
    exact unary_third (run s P) (a s)
  convert chain using 1 <;> congr 1 <;> dsimp [s] <;> omega

theorem period_below (f : ℕ → ℤ → ℤ → Bool) (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (step : ∀ t u y, f (t+1) u y =
      rule (f t (u-1) y) (f t (u-2) y) (f t u y) (f t (u-1) (y+1)) (f t (u-1) (y-1)))
    (outside : ∀ t u y, u < 0 → f (t+2) u y = f t u y)
    (d : ℕ) (u y : ℤ) (hu : u < (d:ℤ)) (t : ℕ) (ht : 2^(d+1) ≤ t) :
    f (t+2^(d+1)) u y = f t u y := by
  induction d generalizing u y t with
  | zero => exact outside t u y (by omega)
  | succ d ih =>
    let P := 2^(d+1)
    have hp : 2^(d+1+1) = 2*P := by dsimp [P]; rw [pow_succ]; omega
    rw [hp] at ht ⊢
    let driver (i : ℕ) (b : Bool) := rule (f i (u-1) y) (f i (u-2) y) b
      (f i (u-1) (y+1)) (f i (u-1) (y-1))
    apply driven_period (fun i => f i u y) driver P P
    · exact fun i => step i u y
    · intro i hi
      funext b
      dsimp only [driver]
      have hsmall : u-1 < (d:ℤ) := by exact_mod_cast (show u-1 < (d:ℤ) by omega)
      rw [ih (u-1) y hsmall i hi, ih (u-2) y (by omega) i hi,
        ih (u-1) (y+1) hsmall i hi, ih (u-1) (y-1) hsmall i hi]
    · omega

theorem periodic_blocks {α : Type*} (a : ℕ → α) (T P : ℕ)
    (per : ∀ t, T ≤ t → a (t+P) = a t) (s k : ℕ) (hs : T ≤ s) :
    a (s+k*P) = a s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,per _ (by omega),ih]

theorem cycle_phase {α : Type*} (a : ℕ → α) (T P : ℕ)
    (per : ∀ t, T ≤ t → a (t+P) = a t) (t : ℕ) (ht : T ≤ t) :
    a t = a (T+(t-T)%P) := by
  let r := (t-T)%P
  let k := (t-T)/P
  have idn : T+r+k*P=t := by
    have := Nat.mod_add_div (t-T) P
    dsimp only [r,k]
    rw [Nat.mul_comm ((t-T)/P) P]
    omega
  calc
    a t = a (T+r+k*P) := congrArg a idn.symm
    _ = a (T+r) := periodic_blocks a T P per (T+r) k (by omega)

theorem moving_period (u : ℕ) (y : ℤ) (t : ℕ) (ht : 2^(u+2) ≤ t) :
    cell 137 (t+2^(u+2)) (((t+2^(u+2):ℕ):ℤ)-u) y = cell 137 t ((t:ℤ)-u) y := by
  let front (t : ℕ) (u y : ℤ) := cell 137 t ((t:ℤ)-u) y
  have front_step (t : ℕ) (u y : ℤ) :
      front (t+1) u y = (137:ℕ).testBit ((front t (u-1) y).toNat+
        2*((front t (u-2) y).toNat+(front t u y).toNat+
        (front t (u-1) (y+1)).toNat+(front t (u-1) (y-1)).toNat)) := by
    simp only [front,cell,Nat.cast_add,Nat.cast_one]
    rw [show (t:ℤ)+1-u=t-(u-1) by omega,show (t:ℤ)-(u-1)+1=t-(u-2) by omega,
      show (t:ℤ)-(u-1)-1=t-u by omega]
  have front_period (u : ℕ) (y : ℤ) (t : ℕ) (ht : 2^(u+2) ≤ t) :
      front (t+2^(u+2)) (u:ℤ) y = front t u y := by
    let rule (c e w n s : Bool) := (137:ℕ).testBit (c.toNat+2*(e.toNat+w.toNat+n.toNat+s.toNat))
    have neg (i : ℕ) (v a : ℤ) (hv : v<0) : front (i+2) v a = front i v a := by
      have out (s : ℕ) : front s v a = decide (s%2=1) := by
        apply outside
        have := le_abs_self ((s:ℤ)-v)
        have := abs_nonneg a
        omega
      rw [out,out,show (i+2)%2=i%2 by omega]
    exact period_below front rule front_step neg (u+1) u y (by omega) t ht
  exact front_period u y t ht

theorem dyadic_limit (r : ℕ) :
    Tendsto (fun k : ℕ => (a (2^k+r):ℝ)/(2:ℝ)^(2^k+r)) atTop
      (nhds (∑' u : ℕ, if cell 137 (2^(u+2)+r) (((2^(u+2)+r:ℕ):ℤ)-u) 0 then (1/2:ℝ)^u else 0)) := by
  let front (t : ℕ) (u y : ℤ) := cell 137 t ((t:ℤ)-u) y
  have front_period (u : ℕ) (y : ℤ) (t : ℕ) (ht : 2^(u+2)≤t) :
      front (t+2^(u+2)) u y = front t u y := moving_period u y t ht
  have weighted_digits (t : ℕ) :
      (a t : ℝ) / (2:ℝ)^t =
        ∑ u ∈ range (t+1), if front t u 0 then (1/2:ℝ)^u else 0 := by
    unfold a
    push_cast
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro u hu
    have hut : u ≤ t := by simpa only [mem_range, Nat.lt_succ_iff] using hu
    have ref : cell 137 t ((u:ℤ)-t) 0 = front t u 0 := by
      change _ = cell 137 t ((t:ℤ)-u) 0
      rw [show (u:ℤ)-t = -((t:ℤ)-u) by omega, mirrorX]
    rw [ref]
    split
    · have hp : (2:ℝ)^t=(2:ℝ)^(t-u)*(2:ℝ)^u := by rw [←pow_add,Nat.sub_add_cancel hut]
      rw [hp,div_pow,one_pow]
      field_simp
    · simp
  have stable_dyadic (r u k : ℕ) (y : ℤ) (hk : u+2 ≤ k) :
      front (2^k+r) u y = front (2^(u+2)+r) u y := by
    let P := 2^(u+2)
    have hp : 0<P := Nat.two_pow_pos _
    obtain ⟨b,hb⟩ : P ∣ 2^k := Nat.pow_dvd_pow 2 hk
    have hpk : P ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    have idn : (P+r)+(b-1)*P=2^k+r := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm b P,←hb]
      omega
    rw [← idn]
    apply periodic_blocks (fun s => front s u y) P P
    · exact front_period u y
    · omega
  have normalized_limit (r : ℕ) :
      Tendsto (fun k : ℕ => (a (2^k+r):ℝ) / (2:ℝ)^(2^k+r)) atTop
        (nhds (∑' u : ℕ, if front (2^(u+2)+r) u 0 then (1/2:ℝ)^u else 0)) := by
    let f (k u : ℕ) : ℝ :=
      if u ≤ 2^k+r ∧ front (2^k+r) u 0 = true then (1/2:ℝ)^u else 0
    let g (u : ℕ) : ℝ := if front (2^(u+2)+r) u 0 then (1/2:ℝ)^u else 0
    have repr (k : ℕ) : (∑' u : ℕ, f k u) = (a (2^k+r):ℝ) / (2:ℝ)^(2^k+r) := by
      rw [weighted_digits,tsum_eq_sum (s:=range (2^k+r+1))]
      · apply sum_congr rfl
        intro u hu
        have hle : u ≤ 2^k+r := Nat.lt_succ_iff.1 (mem_range.1 hu)
        simp [f,hle]
      · intro u hu
        have hle : ¬u ≤ 2^k+r := by simpa only [mem_range,Nat.lt_succ_iff] using hu
        simp [f,hle]
    have geom : Summable (fun u : ℕ => (1/2:ℝ)^u) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have point (u : ℕ) : Tendsto (fun k => f k u) atTop (nhds (g u)) := by
      apply tendsto_const_nhds.congr'
      refine eventually_atTop.2 ⟨u+2,?_⟩
      intro k hk
      have hku : u ≤ 2^k+r := by have := Nat.lt_two_pow_self (n:=k); omega
      simp [f,g,hku,stable_dyadic r u k 0 hk]
    have bound : ∀ᶠ k in atTop, ∀ u, ‖f k u‖ ≤ (1/2:ℝ)^u := by
      apply Eventually.of_forall
      intro k u
      dsimp [f]
      split <;> simp
    have ans := tendsto_tsum_of_dominated_convergence geom point bound
    simpa only [repr,g] using ans
  exact normalized_limit r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem axis_certificate :
    (∀ n : ℕ, n<16 → a n = ([1,0,5,0,21,0,85,0,349,20,1345,28,5589,320,21525,448]:List ℤ).getD n 0) ∧
    (∀ n : ℕ, 16≤n → n≤511 → a n = -a (n-1) + a (n-3) + a (n-4) + 256*a (n-8) + 256*a (n-9) - 256*a (n-11) - 256*a (n-12)) ∧ (
    let phaseWord (p : ℕ) : ℕ :=
      match p with
      | 0 => 0xaeaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0a
      | 1 => 0x5005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070
      | 2 => 0xa83a82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aa
      | 3 => 0x1d41c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00
      | 4 => 0xaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaae
      | 5 => 0x5070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005
      | 6 => 0xa82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba8
      | _ => 0x1c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141
    ∀ t u : ℕ, 512≤t → u≤511 →
      cell 137 t ((t:ℤ)-u) 0 = (phaseWord (t%8)).testBit (511-u)) := by
  let readBit (z : ℕ) (i : ℤ) : Bool := if 0 ≤ i then z.testBit i.toNat else false
  let deltaStep (even c e w n s : Bool) : Bool :=
    let parity := e ^^ w ^^ n ^^ s
    if even then (c || e || w || n || s) ^^ (c && parity)
    else (c && e && w && n && s) || (parity ^^ (c && parity))
  let advance (stride count t z : ℕ) : ℕ :=
    let c := z <<< stride
    let e := z <<< (2*stride)
    let n := z <<< (stride-1)
    let s := z <<< (stride+1)
    let parity := e ^^^ z ^^^ n ^^^ s
    (if t%2=0 then (c ||| e ||| z ||| n ||| s) ^^^ (c &&& parity)
     else (c &&& e &&& z &&& n &&& s) ||| (parity ^^^ (c &&& parity))) % 2^count
  have read_shift (z s : ℕ) (i : ℤ) : readBit (z <<< s) i = readBit z (i-s) := by
    by_cases hp : 0 ≤ i
    · by_cases hq : 0 ≤ i-(s:ℤ)
      · have hsi : s ≤ i.toNat := by omega
        have hi : i.toNat - s = (i-(s:ℤ)).toNat := by omega
        unfold readBit
        rw [if_pos hp,if_pos hq,Nat.testBit_shiftLeft,show decide (i.toNat ≥ s)=true from decide_eq_true hsi,Bool.true_and]
        exact congrArg (Nat.testBit z) hi
      · have hsi : ¬s ≤ i.toNat := by omega
        unfold readBit
        rw [if_pos hp,if_neg hq,Nat.testBit_shiftLeft,show decide (i.toNat ≥ s)=false from decide_eq_false hsi,Bool.false_and]
    · have hq : ¬0 ≤ i-(s:ℤ) := by omega
      unfold readBit
      rw [if_neg hp,if_neg hq]
  have read_power (b : ℕ) (i : ℤ) : readBit (2^b) i = decide ((b:ℤ)=i) := by
    by_cases hp : 0 ≤ i
    · unfold readBit
      rw [if_pos hp,Nat.testBit_two_pow]
      by_cases hb : b=i.toNat
      · have heq : (b:ℤ) = i := by omega
        simp only [decide_eq_true hb,decide_eq_true heq]
      · have hne : (b:ℤ) ≠ i := by omega
        simp only [decide_eq_false hb,decide_eq_false hne]
    · have hb : (b:ℤ) ≠ i := by omega
      simp only [readBit,if_neg hp,decide_eq_false hb]
  have read_next (stride count t z : ℕ) (i : ℤ) (hi : i < (count:ℤ)) :
      readBit (advance stride count t z) i =
      deltaStep (decide (t%2=0)) (readBit z (i-stride)) (readBit z (i-(2*stride:ℕ)))
        (readBit z i) (readBit z (i-(stride-1:ℕ))) (readBit z (i-(stride+1:ℕ))) := by
    rw [← read_shift,← read_shift,← read_shift,← read_shift]
    by_cases hp : 0 ≤ i
    · have hit : i.toNat < count := by omega
      by_cases he : t%2=0 <;>
        simp [advance,deltaStep,readBit,hp,he,Nat.testBit_mod_two_pow,hit,Nat.testBit_xor,
          Nat.testBit_and,Nat.testBit_or]
    · simp [readBit,hp,deltaStep]
  have raw_deviation (b c e w n s : Bool) :
      ((137:ℕ).testBit ((c ^^ b).toNat + 2*((e ^^ b).toNat+(w ^^ b).toNat+
        (n ^^ b).toNat+(s ^^ b).toNat)) ^^ !b) = deltaStep (!b) c e w n s := by
    cases b <;> cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide
  have no_alias (W : ℕ) (u y : ℤ) (h : u+|y| ≤ 2*(W:ℤ)+2) :
      (2*(W:ℤ)+5)*u+y=0 ↔ u=0 ∧ y=0 := by
    constructor
    · intro eq
      have hy := abs_le.mp (le_refl |y|)
      have hu : u=0 := by
        rcases lt_trichotomy u 0 with hn | hz | hp
        · have aux := mul_nonneg (show 0 ≤ 2*(W:ℤ)+4 by positivity) (show 0 ≤ -u-1 by omega)
          nlinarith
        · exact hz
        · have aux := mul_nonneg (show 0 ≤ 2*(W:ℤ)+6 by positivity) (show 0 ≤ u-1 by omega)
          nlinarith
      exact ⟨hu, by simpa [hu] using eq⟩
    · rintro ⟨rfl,rfl⟩
      simp
  have bit_index_lt (W : ℕ) (u y : ℤ) (hu : u ≤ (W:ℤ)) (h : u+|y| ≤ 2*(W:ℤ)+2) :
      (2*(W:ℤ)+5)*u+y+(W+2) < (2*(W:ℤ)+5)*(W+1) := by
    have hm := abs_le.mp (le_refl |y|)
    have aux := mul_nonneg (show 0 ≤ 2*(W:ℤ)+4 by positivity) (sub_nonneg.mpr hu)
    nlinarith
  let front (t : ℕ) (u y : ℤ) := cell 137 t ((t:ℤ)-u) y
  let bg (t : ℕ) : Bool := decide (t%2=1)
  let index (W : ℕ) (u y : ℤ) : ℤ := (2*(W:ℤ)+5)*u+y+(W+2)
  let packet (W : ℕ) (t : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) (2^(W+2)) (advance (2*W+5) ((2*W+5)*(W+1))) t
  have front_step (t : ℕ) (u y : ℤ) :
      front (t+1) u y = (137:ℕ).testBit ((front t (u-1) y).toNat+
        2*((front t (u-2) y).toNat+(front t u y).toNat+
        (front t (u-1) (y+1)).toNat+(front t (u-1) (y-1)).toNat)) := by
    simp only [front,cell,Nat.cast_add,Nat.cast_one]
    rw [show (t:ℤ)+1-u=t-(u-1) by omega,show (t:ℤ)-(u-1)+1=t-(u-2) by omega,
      show (t:ℤ)-(u-1)-1=t-u by omega]
  have packet_correct (W t : ℕ) (u y : ℤ) (h : u ≤ (W:ℤ) ∧ u+|y| ≤ 2*(W:ℤ)+2) :
      (front t u y ^^ bg t) = readBit (packet W t) (index W u y) := by
    induction t generalizing u y with
    | zero =>
      change (decide ((0:ℤ)-u=0 ∧ y=0) ^^ false) = readBit (2^(W+2)) (index W u y)
      rw [Bool.xor_false,read_power]
      have heq : ((W+2:ℕ):ℤ) = index W u y ↔ u=0 ∧ y=0 := by
        rw [← no_alias W u y h.2]
        unfold index
        push_cast
        omega
      simp only [zero_sub,neg_eq_zero,heq]
    | succ t ih =>
      let stride := 2*W+5
      let count := stride*(W+1)
      let i := index W u y
      have hi : i < (count:ℤ) := by
        dsimp [count,stride,i,index]
        exact bit_index_lt W u y h.1 h.2
      have east : i-(2*stride:ℕ) = index W (u-2) y := by dsimp [i,stride,index]; ring
      have center : i-stride = index W (u-1) y := by dsimp [i,stride,index]; ring
      have west : i = index W u y := rfl
      have north : i-(stride-1:ℕ) = index W (u-1) (y+1) := by
        rw [show stride-1=2*W+4 by rfl]
        dsimp [i,index]; ring
      have south : i-(stride+1:ℕ) = index W (u-1) (y-1) := by dsimp [i,stride,index]; ring
      have hu := h.1
      have hy := h.2
      have m1 : u-1 ≤ (W:ℤ) ∧ u-1+|y| ≤ 2*(W:ℤ)+2 := by omega
      have m2 : u-2 ≤ (W:ℤ) ∧ u-2+|y| ≤ 2*(W:ℤ)+2 := by omega
      have hl := abs_le.mp (le_refl |y|)
      have hn : |y+1| ≤ |y|+1 := abs_le.mpr (by omega)
      have hs : |y-1| ≤ |y|+1 := abs_le.mpr (by omega)
      have back (v a : ℤ) (hv : v ≤ (W:ℤ) ∧ v+|a| ≤ 2*(W:ℤ)+2) :
          front t v a = (readBit (packet W t) (index W v a) ^^ bg t) := by
        rw [← ih v a hv]
        cases front t v a <;> cases bg t <;> rfl
      have flip : bg (t+1) = !bg t := by
        by_cases ht : t%2=0
        · simp [bg,show (t+1)%2=1 by omega,ht]
        · simp [bg,show (t+1)%2=0 by omega,show t%2=1 by omega]
      have even : decide (t%2=0) = !bg t := by
        by_cases ht : t%2=0
        · simp [ht,bg]
        · simp [bg,show t%2=1 by omega]
      change (front (t+1) u y ^^ bg (t+1)) = readBit (advance stride count t (packet W t)) i
      rw [read_next stride count t (packet W t) i hi,center,east,north,south,west,even,flip,front_step]
      rw [back (u-1) y m1,back (u-2) y m2,back u y h,back (u-1) (y+1) (by omega),
        back (u-1) (y-1) (by omega)]
      exact raw_deviation _ _ _ _ _ _
  let mask (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i w => w ||| 2^(1027*i)) n
  have mask_succ (n : ℕ) : mask (n+1)=mask n ||| 2^(1027*n) := rfl
  have mask_lt (n : ℕ) : mask n < 2^(1027*n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hpow : 2^(1027*n) < 2^(1027*(n+1)) := Nat.pow_lt_pow_right (by decide) (by omega)
      exact Nat.or_lt_two_pow (ih.trans hpow) hpow
  have mask_bit (n u : ℕ) (hu : u<n) : (mask n).testBit (1027*u) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [mask_succ,Nat.testBit_or,Nat.testBit_two_pow]
      by_cases h : u=n
      · simp [h]
      · simp [ih (by omega)]
  have sparse_sum (n z : ℕ) : z &&& mask n =
      ∑ u ∈ range n, (z.testBit (1027*u)).toNat*2^(1027*u) := by
    induction n with
    | zero => simp [mask]
    | succ n ih =>
      rw [mask_succ,Nat.and_or_distrib_left,Nat.and_two_pow,sum_range_succ,←ih]
      have hs : z &&& mask n < 2^(1027*n) := lt_of_le_of_lt Nat.and_le_right (mask_lt n)
      cases h : z.testBit (1027*n) with
      | false => simp
      | true =>
        simpa [Nat.or_comm,add_comm,mul_comm] using
          (Nat.two_pow_add_eq_or_of_lt hs 1).symm
  let raw (t z : ℕ) : ℕ := (z >>> 513) ^^^ (if t%2=1 then mask 512 else 0)
  have raw_bit (t u : ℕ) (hu : u≤511) :
      (raw t (packet 511 t)).testBit (1027*u) = front t u 0 := by
    have safe : (u:ℤ) ≤ 511 ∧ (u:ℤ)+|(0:ℤ)| ≤ 2*511+2 := by rw [abs_zero]; omega
    have h := packet_correct 511 t u 0 safe
    have hi : index 511 (u:ℤ) 0 = ((1027*u+513:ℕ):ℤ) := by unfold index; push_cast; ring
    rw [hi] at h
    have rd (z i : ℕ) : readBit z (i:ℤ) = z.testBit i := by simp [readBit]
    rw [rd] at h
    dsimp only [raw]
    rw [Nat.testBit_xor,Nat.testBit_shiftRight]
    rw [show 513+1027*u=1027*u+513 by omega]
    by_cases odd : t%2=1
    · rw [if_pos odd,mask_bit 512 u (by omega),←h]
      simp [bg,odd]
    · rw [if_neg odd,←h]
      simp [bg,odd]
  let word (t z : ℕ) : ℕ := (((z &&& mask (t+1)) <<< t) % (2^1028-1))
  have word_sum (t z : ℕ) (ht : t≤511) : word t z =
      ∑ u ∈ range (t+1), (z.testBit (1027*u)).toNat*2^(t-u) := by
    let M : ℕ := 2^1028-1
    let b (u : ℕ) := (z.testBit (1027*u)).toNat
    let v := ∑ u ∈ range (t+1), b u * 2^(t-u)
    have reversed : ∑ u ∈ range (t+1), (2:ℕ)^(t-u) = 2^(t+1)-1 := by
      have h1 := sum_range_reflect (fun i : ℕ => (2:ℕ)^i) (t+1)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1]
      apply Nat.eq_sub_of_add_eq
      simpa using geom_sum_mul_add (1:ℕ) (t+1)
    have small : v < M := by
      have hv : v ≤ ∑ u ∈ range (t+1), (2:ℕ)^(t-u) := by
        apply sum_le_sum
        intro u _
        dsimp [b]
        cases z.testBit (1027*u) <;> simp
      rw [reversed] at hv
      have hh : (2:ℕ)^(t+1) < 2^1028 := Nat.pow_lt_pow_right (by decide) (by omega)
      dsimp [M]
      omega
    have base : (2:ℕ)^1028 ≡ 1 [MOD M] := by decide +kernel
    have congr : (∑ u ∈ range (t+1), (b u * 2^(1027*u))*2^t) ≡ v [MOD M] := by
      apply Nat.ModEq.sum
      intro u hu
      have hut : u≤t := Nat.lt_succ_iff.mp (mem_range.mp hu)
      rw [mul_assoc,←pow_add,show 1027*u+t=1028*u+(t-u) by omega,pow_add,pow_mul]
      simpa only [one_pow,one_mul] using ((base.pow u).mul_right ((2:ℕ)^(t-u))).mul_left (b u)
    have eval : word t z = v := by
      change (((z &&& mask (t+1)) <<< t) % M)=v
      rw [Nat.shiftLeft_eq,sparse_sum (t+1) z,sum_mul]
      exact Eq.trans congr (Nat.mod_eq_of_lt small)
    exact eval
  let dense (t z : ℕ) : ℕ := word t (raw t z)
  have dense_correct (t : ℕ) (ht : t≤511) : (dense t (packet 511 t) : ℤ) = a t := by
    change (word t (raw t (packet 511 t)) : ℤ) = a t
    rw [word_sum t (raw t (packet 511 t)) ht]
    push_cast
    unfold a
    apply sum_congr rfl
    intro u hu
    have hut : u≤t := Nat.lt_succ_iff.mp (mem_range.mp hu)
    have ref : cell 137 t ((u:ℤ)-t) 0 = front t u 0 := by
      change _ = cell 137 t ((t:ℤ)-u) 0
      rw [show (u:ℤ)-t = -((t:ℤ)-u) by omega,mirrorX]
    simp only [ref,raw_bit t u (by omega)]
    cases front t u 0 <;> simp
  have binary_lt (g : ℕ → Bool) (n : ℕ) :
      (∑ i ∈ range n, (g i).toNat*2^i) < 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      cases g n <;> simp only [Bool.toNat_false,Bool.toNat_true,one_mul,zero_mul,add_zero] <;> omega
  have binary_bit (g : ℕ → Bool) (n j : ℕ) (hj : j<n) :
      (∑ i ∈ range n, (g i).toNat*2^i).testBit j = g j := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [sum_range_succ,add_comm,mul_comm, Nat.testBit_two_pow_mul_add _ (binary_lt g n)]
      by_cases h : j<n
      · simpa only [if_pos h] using ih h
      · have he : j=n := by omega
        subst j
        rw [if_neg (by omega : ¬n<n),Nat.sub_self]
        cases g n <;> rfl
  have word_bit (l z u : ℕ) (hl : l≤511) (hu : u≤l) :
      (word l z).testBit (l-u) = z.testBit (1027*u) := by
    rw [word_sum l z hl,←sum_range_reflect (fun j => (z.testBit (1027*j)).toNat*2^(l-j)) (l+1)]
    simp only [Nat.add_sub_cancel]
    have repr : (∑ j ∈ range (l+1), (z.testBit (1027*(l-j))).toNat*2^(l-(l-j))) =
        ∑ j ∈ range (l+1), (z.testBit (1027*(l-j))).toNat*2^j := by
      apply sum_congr rfl
      intro j hj
      have h : j≤l := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show l-(l-j)=j by omega]
    rw [repr,binary_bit (fun j => z.testBit (1027*(l-j))) (l+1) (l-u) (by omega)]
    rw [show l-(l-u)=u by omega]
  let correction (t : ℕ) : ℤ :=
    if t<4 then ([93,20,65,28]:List ℤ).getD t 0
    else ([-235,448,85,0,213,320]:List ℤ).getD (t%6) 0
  let model (n : ℕ) : ℤ :=
    let r := n%8
    Nat.rec (motive := fun _ => ℤ) (([1,0,5,0,21,0,85,0]:List ℤ).getD r 0)
      (fun j x => 256*x+correction (r+8*j)) (n/8)
  let phaseWord (p : ℕ) : ℕ :=
    match p with
    | 0 => 0xaeaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0a
    | 1 => 0x5005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070
    | 2 => 0xa83a82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aa
    | 3 => 0x1d41c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00
    | 4 => 0xaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaaea0aaae
    | 5 => 0x5070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005070005
    | 6 => 0xa82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba82aaba8
    | _ => 0x1c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141c00141
  let stage (t z : ℕ) : Bool :=
    if t<512 then @decide _ (Int.decEq (dense t z:ℤ) (model t))
    else @decide _ (Nat.decEq (word 511 (raw t z)) (phaseWord (t%8)))
  let sample (t : ℕ) : ℕ × Bool :=
    Nat.rec (motive := fun _ => ℕ × Bool) (2^513,true)
      (fun i s => (advance 1027 (1027*512) i s.1,s.2 && stage i s.1)) t
  have sample_data (t : ℕ) : (sample t).1 = packet 511 t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change advance _ _ t (sample t).1 = advance _ _ t (packet 511 t)
      rw [ih]
  have sample_safe (b : ℕ) (h : (sample b).2=true) (t : ℕ) (ht : t<b) :
      stage t (packet 511 t) = true := by
    induction b generalizing t with
    | zero => omega
    | succ b ih =>
      change ((sample b).2 && stage b (sample b).1) = true at h
      obtain ⟨prev,last⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : t=b
      · subst t; rwa [sample_data] at last
      · exact ih prev t (by omega)
  have packet_period (t : ℕ) (h : 515 ≤ t) :
      packet 511 (t+512) = packet 511 t := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction r with
    | zero =>
      change packet 511 1027 = packet 511 515
      decide +kernel
    | succ r ih =>
      rw [show 515+(r+1)+512=(515+r+512)+1 by omega]
      change advance _ _ (515+r+512) (packet 511 (515+r+512)) =
        advance _ _ (515+r) (packet 511 (515+r))
      rw [ih]
      dsimp only [advance]
      rw [show (515+r+512)%2=(515+r)%2 by omega]
  have verified (t : ℕ) (h : t<1027) : stage t (packet 511 t)=true :=
    sample_safe 1027 (by decide +kernel) t h
  have checked_int (x y : ℤ) (h : @decide (x=y) (Int.decEq x y)=true) : x=y := of_decide_eq_true h
  have original_sample (t : ℕ) (ht : t≤511) : a t=model t := by
    have h : stage t (packet 511 t) = true :=
      verified t (lt_of_le_of_lt ht (by decide : 511<1027))
    have hp : t<512 := Nat.lt_succ_of_le ht
    have q : @decide _ (Int.decEq (dense t (packet 511 t):ℤ) (model t)) = true := by
      exact (if_pos hp).symm.trans h
    have eq : (dense t (packet 511 t):ℤ)=model t := checked_int (dense t (packet 511 t):ℤ) (model t) q
    exact (dense_correct t ht).symm.trans eq
  have checked_nat (x y : ℕ) (h : @decide (x=y) (Nat.decEq x y)=true) : x=y := of_decide_eq_true h
  have prefix_from (t : ℕ) (ht : 512≤t) :
      word 511 (raw t (packet 511 t)) = phaseWord (t%8) := by
    have early (s : ℕ) (hlo : 512≤ s) (hhi : s<1027) :
        word 511 (raw s (packet 511 s)) = phaseWord (s%8) := by
      have h : stage s (packet 511 s)=true := verified s hhi
      have hp : ¬s<512 := Nat.not_lt.mpr hlo
      have q : @decide _ (Nat.decEq (word 511 (raw s (packet 511 s))) (phaseWord (s%8))) = true := by
        exact (if_neg hp).symm.trans h
      exact checked_nat (word 511 (raw s (packet 511 s))) (phaseWord (s%8)) q
    by_cases small : t<1027
    · exact early t ht small
    · let s := 515+(t-515)%512
      have hs : 512≤ s ∧ s<1027 := by dsimp [s]; omega
      have same := cycle_phase (packet 511) 515 512 packet_period t (by omega)
      have p8 : t%8=s%8 := by dsimp [s]; omega
      have p2 : t%2=s%2 := by dsimp [s]; omega
      let view (p z : ℕ) := (z >>> 513) ^^^ (if p=1 then mask 512 else 0)
      have pp : packet 511 t=packet 511 s := same
      have changeRow : raw t (packet 511 t) = raw s (packet 511 s) := congrArg₂ view p2 pp
      calc
        word 511 (raw t (packet 511 t)) = word 511 (raw s (packet 511 s)) :=
          congrArg (word 511) changeRow
        _ = phaseWord (s%8) := early s hs.1 hs.2
        _ = phaseWord (t%8) := congrArg phaseWord p8.symm
  let relation (x : ℕ → ℤ) (n : ℕ) := x n =
    -x (n-1) + x (n-3) + x (n-4) + 256*x (n-8) +256*x (n-9) -256*x (n-11) -256*x (n-12)
  have sample_recurrence (n : ℕ) (lo : 16≤n) (hi : n≤511) : relation a n := by
    have table : ∀ j : Fin 512, 16≤j.val → relation model j.val := by unfold relation; decide +kernel
    have same (i : ℕ) (h : i≤n) : a i=model i := original_sample i (by omega)
    unfold relation
    rw [same n (by omega),same (n-1) (by omega),same (n-3) (by omega),same (n-4) (by omega),
      same (n-8) (by omega),same (n-9) (by omega),same (n-11) (by omega),same (n-12) (by omega)]
    exact table ⟨n,by omega⟩ lo
  have phase_digit (t u : ℕ) (ht : 512≤t) (hu : u≤511) :
      front t u 0 = (phaseWord (t%8)).testBit (511-u) := by
    calc
      front t u 0 = (raw t (packet 511 t)).testBit (1027*u) := (raw_bit t u hu).symm
      _ = (word 511 (raw t (packet 511 t))).testBit (511-u) := (word_bit 511 _ u (by decide) hu).symm
      _ = (phaseWord (t%8)).testBit (511-u) := congrArg (fun x : ℕ => x.testBit (511-u)) (prefix_from t ht)
  refine ⟨?_,sample_recurrence,phase_digit⟩
  intro n hn
  rw [original_sample n (by omega)]
  have init : ∀ j : Fin 16, model j.val = ([1,0,5,0,21,0,85,0,349,20,1345,28,5589,320,21525,448]:List ℤ).getD j.val 0 := by decide +kernel
  exact init ⟨n,hn⟩

def H1 : Prop := ∀ t : ℕ, 500≤t → |a (t+8)-256*a t| < 576

def H2 : Prop := ∀ t : ℕ, 500≤t →
  a (t+8)%1024 = (256*(a t%4)+([-235,448,85,0,213,320]:List ℤ).getD (t%6) 0)%1024

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279143.main := by
  intro envelope low
  let initial (n : ℕ) : ℤ := ([1,0,5,0,21,0,85,0,
    349,20,1345,28,5589,320,
    21525,448] : List ℤ).getD n 0

  let relation (n : ℕ) : Prop :=
    a n = -a (n-1) + a (n-3) + a (n-4) + 256*a (n-8) +
      256*a (n-9) - 256*a (n-11) - 256*a (n-12)

  let d (n : ℕ) : ℤ := a (n+8)-256*a n

  have recurrence_of_difference (B : ℕ)
      (small : ∀ n : ℕ, 16 ≤ n → n < B+12 → relation n)
      (late : ∀ n : ℕ, B ≤ n → d (n+4)+d (n+3)-d (n+1)-d n = 0) :
      ∀ n : ℕ, 16 ≤ n → relation n := by
    intro n hn
    by_cases h : n < B+12
    · exact small n hn h
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+12 := ⟨n-12,by omega⟩
      have eq := late k (by omega)
      unfold d at eq
      unfold relation
      simp only [show k+12-1=k+11 by omega, show k+12-3=k+9 by omega,
        show k+12-4=k+8 by omega,show k+12-8=k+4 by omega,
        show k+12-9=k+3 by omega,show k+12-11=k+1 by omega,
        show k+12-12=k by omega]
      linarith only [eq]

  have finish (early : ∀ n : ℕ, n<16 → a n=initial n)
      (rec : ∀ n : ℕ, 16 ≤ n → relation n) : type_of% @OMA.S_oeis_a279143.main := by
    have recur (n : ℕ) (hn : 16 ≤ n) :
        (a n:ℚ) = -(a (n-1):ℚ) + a (n-3) + a (n-4) + 256*a (n-8) +
          256*a (n-9) - 256*a (n-11) - 256*a (n-12) := by
      exact_mod_cast rec n hn
    refine ⟨?_,?_⟩
    · intro n hn
      exact_mod_cast rec n hn
    · let F : PowerSeries ℚ := mk (fun n => (a n : ℚ))
      have den : F*(256*X^12 + 256*X^11 - 256*X^9 -
          256*X^8 - X^4 - X^3 + X + 1) =
          C 256*(F*X^12) + C 256*(F*X^11) -
          C 256*(F*X^9) - C 256*(F*X^8) - F*X^4 - F*X^3 + F*X^1 + F := by
        simp only [map_ofNat,pow_one]
        ring
      have num : (-28*X^15 - 8*X^14 + 448*X^13 + 128*X^12 +
          28*X^9 + 72*X^8 + 64*X^7 + 80*X^6 +
          16*X^5 + 20*X^4 + 4*X^3 + 5*X^2 + X + 1 : PowerSeries ℚ) =
          C (-28)*X^15 - C 8*X^14 + C 448*X^13 + C 128*X^12 +
          C 28*X^9 + C 72*X^8 + C 64*X^7 + C 80*X^6 +
          C 16*X^5 + C 20*X^4 + C 4*X^3 + C 5*X^2 + C 1*X^1 + C 1 := by
        simp only [map_neg,map_ofNat,map_one,pow_one,one_mul]
      change F*_ = _
      rw [den,num]
      ext n
      simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_C,F,coeff_mk]
      by_cases hn : n<16
      · interval_cases n <;> norm_num [early,initial]
      · simp (disch := omega) only [if_pos,if_neg,sub_zero,add_zero]
        linarith only [recur n (by omega)]


  let c (n : ℕ) : ℤ := ([-235,448,85,0,213,320]:List ℤ).getD (n%6) 0
  have unique (t : ℕ) (ht : 500≤t) : d t = c t := by
    obtain ⟨lb,ub⟩ := abs_lt.mp (envelope t ht)
    have md := low t ht
    change a (t+8)%1024 = (256*(a t%4)+c t)%1024 at md
    have cb : ∀ j : Fin 6, |([-235,448,85,0,213,320]:List ℤ).getD j.val 0| ≤ 448 := by decide +kernel
    obtain ⟨cl,cu⟩ := abs_le.mp (cb ⟨t%6,by omega⟩)
    change -448≤c t at cl
    change c t≤448 at cu
    dsimp [d]
    omega
  have cycle (t : ℕ) : c (t+4)+c (t+3)-c (t+1)-c t = 0 := by
    have val : ∀ j : Fin 6, c (j.val+4)+c (j.val+3)-c (j.val+1)-c j.val = 0 := by decide +kernel
    simpa only [c,show (t%6+4)%6=(t+4)%6 by omega,show (t%6+3)%6=(t+3)%6 by omega,
      show (t%6+1)%6=(t+1)%6 by omega,Nat.mod_mod] using val ⟨t%6,by omega⟩
  apply finish
  · exact axis_certificate.1
  · apply recurrence_of_difference 500
    · intro n hn hsmall
      exact axis_certificate.2.1 n hn (by omega)
    · intro n hn
      simpa only [unique _ (show 500≤n+4 by omega),unique _ (show 500≤n+3 by omega),
        unique _ (show 500≤n+1 by omega),unique n hn] using cycle n

end OMA.R_oeis_a279143_R2
