import OMAReductions.R_oeis_a279144_R1_H2_R2

/-!
On the axis, the changes of three Boolean parities identify the values of the
cells at 3, 5, and 9 independently. The inner group of sites 0, 2, 4 and the
outer pair 6, 8 can therefore be treated separately. A finite certificate covers
the first 500 relevant times. Both tail conditions are necessary and sufficient.

The four-neighbor domination and the reflection used below come from the merged
reduction by @thehalvo. Its symmetry and domination arguments credit @connoranderson,
and its initial cone computation credits @KeyJayY.
The companion fourth identity treats the transverse parity at (7,1). The existing
time-12 split by @josephabickel and its base case formalized by @timlantin concern the
same initial configuration. The new parity identities and finite certificate are
by @i-qedaudit.
-/

namespace OMA.R_oeis_a279144_R1_H2_R2_H1_R2
open OMA.S_oeis_a279144

def H1 : Prop := ∀ t : ℕ, 512≤t →
  cell 137 t 0 0=cell 137 t 2 0 ∧ cell 137 t 2 0=cell 137 t 4 0

def H2 : Prop := ∀ t : ℕ, 512≤t → cell 137 t 6 0=cell 137 t 8 0

theorem dark_neighbors (t : ℕ) (x y : ℤ) (even : (x+y)%2=0) (h : cell 137 t x y=false) :
    cell 137 t (x+1) y=false ∧ cell 137 t (x-1) y=false ∧
    cell 137 t x (y+1)=false ∧ cell 137 t x (y-1)=false := by
  have dom := OMA.R_oeis_a279144_R1_H2_R2.local_rules.1
  have east := dom t (x+1) y (by omega)
  have west := dom t (x-1) y (by omega)
  have north := dom t x (y+1) (by omega)
  have south := dom t x (y-1) (by omega)
  simp only [add_sub_cancel_right,sub_add_cancel,h] at east west north south
  grind

theorem even_dark_birth (t : ℕ) (x y : ℤ) (p : (x+y)%2=0) (h : cell 137 t x y=false) :
    cell 137 (t+1) x y=true := by
  obtain ⟨e,w,n,s⟩ := dark_neighbors t x y p h
  simp only [cell,h,e,w,n,s]
  decide

theorem even_update (t : ℕ) (x y : ℤ) (even : (x+y)%2=0) :
    cell 137 (t+1) x y = ((!cell 137 t x y) ^^ cell 137 t (x+1) y ^^ cell 137 t (x-1) y
      ^^ cell 137 t x (y+1) ^^ cell 137 t x (y-1)) := by
  cases hc : cell 137 t x y with
  | false =>
    obtain ⟨e,w,n,s⟩ := dark_neighbors t x y even hc
    rw [even_dark_birth t x y even hc,e,w,n,s]
    rfl
  | true =>
    simp only [cell,hc]
    cases cell 137 t (x+1) y <;> cases cell 137 t (x-1) y <;>
      cases cell 137 t x (y+1) <;> cases cell 137 t x (y-1) <;> decide

/- Every synchronization equality used below is checked throughout the initial window. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem finite_certificate (t : ℕ) (ht : 12≤t) (hi : t≤511) :
    cell 137 t 0 0=cell 137 t 2 0 ∧ cell 137 t 2 0=cell 137 t 4 0 ∧
    cell 137 t 6 0=cell 137 t 8 0 ∧ cell 137 t 6 0=cell 137 t 7 1 := by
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
  let vbit (z t x y : ℕ) := z.testBit (1027*(t-x)+513+y)
  let checks (t z : ℕ) : Bool :=
    if 12≤t then
      let b := vbit z t
      (b 0 0 == b 2 0) && (b 2 0 == b 4 0) && (b 6 0 == b 8 0) && (b 6 0 == b 7 1)
    else true
  let states (n : ℕ) : ℕ × Bool :=
    Nat.rec (motive := fun _ => ℕ × Bool) (2^513,true)
      (fun t st => (advance 1027 (1027*512) t st.1,st.2 && checks t st.1)) n
  have states_eq (n : ℕ) : (states n).1=packet 511 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change advance _ _ n (states n).1=advance _ _ n (packet 511 n)
      rw [ih]
  have checked_before (n : ℕ) (h : (states n).2=true) (t : ℕ) (ht : t<n) :
      checks t (packet 511 t)=true := by
    induction n generalizing t with
    | zero => omega
    | succ n ih =>
      change ((states n).2 && checks n (states n).1)=true at h
      obtain ⟨prev,last⟩ := Bool.and_eq_true_iff.mp h
      by_cases he : t=n
      · subst t; rwa [states_eq] at last
      · exact ih prev t (by omega)
  have model_bit (t x y : ℕ) (hi : t≤511) (hx : x≤t) (hy : y≤1) :
      (cell 137 t (x:ℤ) (y:ℤ) ^^ bg t) = vbit (packet 511 t) t x y := by
    let u := t-x
    have ux : (t:ℤ)-(u:ℤ)=x := by dsimp [u]; omega
    have safe : (u:ℤ)≤511 ∧ (u:ℤ)+|(y:ℤ)|≤2*511+2 := by
      rw [abs_of_nonneg (Int.natCast_nonneg y)]; dsimp [u]; omega
    have h := packet_correct 511 t (u:ℤ) y safe
    have i : index 511 (u:ℤ) (y:ℤ) = ((1027*u+513+y:ℕ):ℤ) := by
      unfold index; push_cast; ring
    have read (z k : ℕ) : readBit z (k:ℤ)=z.testBit k := by simp [readBit]
    simp only [front,ux,i,read] at h
    exact h
  have valid := checked_before 512 (by decide +kernel) t (by omega)
  dsimp only [checks] at valid
  rw [if_pos ht] at valid
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  have eq (x y z w : ℕ) (hx : x≤t) (hz : z≤t) (hy : y≤1) (hw : w≤1)
      (same : vbit (packet 511 t) t x y=vbit (packet 511 t) t z w) :
      cell 137 t (x:ℤ) (y:ℤ)=cell 137 t (z:ℤ) (w:ℤ) := by
    rw [←model_bit t x y hi hx hy,←model_bit t z w hi hz hw] at same
    have cancel (a b c : Bool) : (a ^^ c)=(b ^^ c) → a=b := by decide +revert +kernel
    exact cancel _ _ _ same
  exact ⟨eq 0 0 2 0 (by omega) (by omega) (by decide) (by decide) valid.1.1.1,
    eq 2 0 4 0 (by omega) (by omega) (by decide) (by decide) valid.1.1.2,
    eq 6 0 8 0 (by omega) (by omega) (by decide) (by decide) valid.1.2,
    eq 6 0 7 1 (by omega) (by omega) (by decide) (by decide) valid.2⟩

theorem constant_iff (f g : ℕ → Bool) (T : ℕ)
    (step : ∀ t, f (t+1)=(f t ^^ g t)) (start : f T=false) :
    (∀ t, T≤t → g t=false) ↔ ∀ t, T≤t → f t=false := by
  constructor
  · intro allOff t ht
    induction t, ht using Nat.le_induction with
    | base => exact start
    | succ n hn ih => rw [step,ih,allOff n hn]; rfl
  · intro stable t ht
    have h := step t
    rw [stable (t+1) (by omega),stable t ht,Bool.false_xor] at h
    exact h.symm

theorem adjacent_pair (v w a z b : Bool) :
    (((!v) ^^ (a ^^ z)) ^^ ((!w) ^^ (z ^^ b))) = ((v ^^ w) ^^ (a ^^ b)) := by decide +revert +kernel

theorem erase_shared (a b q z : Bool) : ((a ^^ q) ^^ (b ^^ (q ^^ z)))=((a ^^ b) ^^ z) := by decide +revert +kernel

/-- The four individual all-time equivalences follow by telescoping from time 12. -/
theorem axis_characterizations :
  let A (t : ℕ) (x : ℤ) := cell 137 t x 0
  let north (t : ℕ) := cell 137 t 7 1
  let lateral (t : ℕ) := cell 137 t 6 1 ^^ cell 137 t 8 1 ^^ cell 137 t 7 2
  let pair02 (t : ℕ) := A t 0 ^^ A t 2
  let pair24 (t : ℕ) := A t 2 ^^ A t 4
  let pair68 (t : ℕ) := A t 6 ^^ A t 8
  let pair6N (t : ℕ) := A t 6 ^^ north t
  let measure9 (t : ℕ) := pair24 t ^^ pair68 t
  let measureT (t : ℕ) := pair24 t ^^ pair6N t
  ((∀ t, 12≤t → A t 3=false) ↔ ∀ t, 12≤t → pair02 t=false) ∧
      ((∀ t, 12≤t → A t 5=false) ↔ ∀ t, 12≤t → pair24 t=false) ∧
      ((∀ t, 12≤t → A t 9=false) ↔ ∀ t, 12≤t → measure9 t=false) ∧
      ((∀ t, 12≤t → lateral t=false) ↔ ∀ t, 12≤t → measureT t=false) := by
  let A (t : ℕ) (x : ℤ) := cell 137 t x 0
  let north (t : ℕ) := cell 137 t 7 1
  let lateral (t : ℕ) := cell 137 t 6 1 ^^ cell 137 t 8 1 ^^ cell 137 t 7 2
  let pair02 (t : ℕ) := A t 0 ^^ A t 2
  let pair24 (t : ℕ) := A t 2 ^^ A t 4
  let pair68 (t : ℕ) := A t 6 ^^ A t 8
  let pair6N (t : ℕ) := A t 6 ^^ north t
  let measure9 (t : ℕ) := pair24 t ^^ pair68 t
  let measureT (t : ℕ) := pair24 t ^^ pair6N t
  let spatial (t : ℕ) : Prop :=
    A t 0=A t 2 ∧ A t 2=A t 4 ∧ A t 6=A t 8 ∧ A t 6=north t
  have axis_tick (t : ℕ) (x : ℤ) (he : x%2=0) :
      A (t+1) x = ((!A t x) ^^ (A t (x-1) ^^ A t (x+1))) := by
    have h := even_update t x 0 (by simpa using he)
    change A (t+1) x = (((!A t x) ^^ A t (x+1) ^^ A t (x-1)) ^^ cell 137 t x 1 ^^ cell 137 t x (-1)) at h
    rw [OMA.R_oeis_a279144_R1_H2_R2.mirrorY t x 1] at h
    have bo (a b c d : Bool) : (a ^^ c ^^ b ^^ d ^^ d) = (a ^^ (b ^^ c)) := by decide +revert +kernel
    exact h.trans (bo _ _ _ _)
  have origin_tick (t : ℕ) : A (t+1) 0 = !A t 0 := by
    simp only [A,OMA.R_oeis_a279144_R1_H2_R2.local_rules.2.1,ite_true]
    by_cases q : t%2=0
    · simp [q,show (t+1)%2=1 by omega]
    · simp [q,show (t+1)%2=0 by omega]
  have north_tick (t : ℕ) :
      north (t+1) = ((!north t) ^^ (A t 7 ^^ lateral t)) := by
    have h := even_update t 7 1 (by decide)
    have bo (a b c d e : Bool) : (a ^^ c ^^ b ^^ d ^^ e) = (a ^^ (e ^^ (b ^^ c ^^ d))) := by decide +revert +kernel
    exact h.trans (bo _ _ _ _ _)
  have pair02_tick (t : ℕ) : pair02 (t+1)=(pair02 t ^^ A t 3) := by
    have h := axis_tick t 2 (by decide)
    change A (t+1) 2=((!A t 2) ^^ (A t 1 ^^ A t 3)) at h
    have off : A t 1=false := OMA.R_oeis_a279144_R1_H2_R2.local_rules.2.2.1 t
    dsimp only [pair02]
    rw [origin_tick,h,off,Bool.false_xor]
    have b (a v x : Bool) : (!a ^^ (!v ^^ x))=((a ^^ v) ^^ x) := by decide +revert +kernel
    exact b _ _ _
  have pair24_tick (t : ℕ) : pair24 (t+1)=(pair24 t ^^ A t 5) := by
    dsimp only [pair24]
    rw [axis_tick t 2 (by decide),axis_tick t 4 (by decide)]
    have b := adjacent_pair (A t 2) (A t 4) (A t 1) (A t 3) (A t 5)
    have off : A t 1=false := OMA.R_oeis_a279144_R1_H2_R2.local_rules.2.2.1 t
    rw [off,Bool.false_xor] at b
    simpa only [show (2:ℤ)-1=1 by decide,show (2:ℤ)+1=3 by decide,
      show (4:ℤ)-1=3 by decide,show (4:ℤ)+1=5 by decide,off,Bool.false_xor] using b
  have pair68_tick (t : ℕ) : pair68 (t+1)=(pair68 t ^^ (A t 5 ^^ A t 9)) := by
    dsimp only [pair68]
    rw [axis_tick t 6 (by decide),axis_tick t 8 (by decide)]
    exact adjacent_pair (A t 6) (A t 8) (A t 5) (A t 7) (A t 9)
  have pair6N_tick (t : ℕ) : pair6N (t+1)=(pair6N t ^^ (A t 5 ^^ lateral t)) := by
    dsimp only [pair6N]
    rw [axis_tick t 6 (by decide),north_tick]
    exact adjacent_pair (A t 6) (north t) (A t 5) (A t 7) (lateral t)
  have measure9_tick (t : ℕ) : measure9 (t+1)=(measure9 t ^^ A t 9) := by
    dsimp only [measure9]
    rw [pair24_tick,pair68_tick]
    exact erase_shared _ _ _ _
  have measureT_tick (t : ℕ) : measureT (t+1)=(measureT t ^^ lateral t) := by
    dsimp only [measureT]
    rw [pair24_tick,pair6N_tick]
    exact erase_shared _ _ _ _
  have coordinates (t : ℕ) :
      spatial t ↔ pair02 t=false ∧ pair24 t=false ∧ measure9 t=false ∧ measureT t=false := by
    have alg (a b c d e f : Bool) :
        (a=b ∧ b=c ∧ d=e ∧ d=f) ↔
        (a ^^ b)=false ∧ (b ^^ c)=false ∧ ((b ^^ c) ^^ (d ^^ e))=false ∧
          ((b ^^ c) ^^ (d ^^ f))=false := by decide +revert +kernel
    exact alg _ _ _ _ _ _
  have seed_spatial : spatial 12 := finite_certificate 12 (by decide) (by decide)
  obtain ⟨q3,q5,q9,qt⟩ := (coordinates 12).mp seed_spatial
  exact ⟨constant_iff pair02 (fun t => A t 3) 12 pair02_tick q3,
    constant_iff pair24 (fun t => A t 5) 12 pair24_tick q5,
    constant_iff measure9 (fun t => A t 9) 12 measure9_tick q9,
    constant_iff measureT lateral 12 measureT_tick qt⟩

/-- The dark-axis hypothesis is equivalent to both tail conditions together. -/
theorem dark_iff :
    (∀ t : ℕ, 12≤t → cell 137 t 3 0=false ∧ cell 137 t 5 0=false ∧ cell 137 t 9 0=false)
      ↔ H1 ∧ H2 := by
  let A (t : ℕ) (x : ℤ) := cell 137 t x 0
  let pair02 (t : ℕ) := A t 0 ^^ A t 2
  let pair24 (t : ℕ) := A t 2 ^^ A t 4
  let pair68 (t : ℕ) := A t 6 ^^ A t 8
  let measure9 (t : ℕ) := pair24 t ^^ pair68 t
  have dark_coordinates (t : ℕ) :
      (A t 0=A t 2 ∧ A t 2=A t 4 ∧ A t 6=A t 8) ↔
      pair02 t=false ∧ pair24 t=false ∧ measure9 t=false := by
    have al (a b c d e : Bool) : (a=b ∧ b=c ∧ d=e) ↔
        (a ^^ b)=false ∧ (b ^^ c)=false ∧ ((b ^^ c) ^^ (d ^^ e))=false := by decide +revert +kernel
    exact al _ _ _ _ _
  obtain ⟨e3,e5,e9,_⟩ := axis_characterizations
  constructor
  · intro quiet
    have spatial' (t : ℕ) (ht : 12≤t) := (dark_coordinates t).mpr
      ⟨e3.mp (fun s hs => (quiet s hs).1) t ht,e5.mp (fun s hs => (quiet s hs).2.1) t ht,
        e9.mp (fun s hs => (quiet s hs).2.2) t ht⟩
    exact ⟨fun t ht => ⟨(spatial' t (by omega)).1,(spatial' t (by omega)).2.1⟩,
      fun t ht => (spatial' t (by omega)).2.2⟩
  · rintro ⟨inner,outer⟩
    have sync (t : ℕ) (ht : 12≤t) : A t 0=A t 2 ∧ A t 2=A t 4 ∧ A t 6=A t 8 := by
      by_cases late : 512≤t
      · exact ⟨(inner t late).1,(inner t late).2,outer t late⟩
      · obtain ⟨d2,d4,d8,_⟩ := finite_certificate t ht (by omega)
        exact ⟨d2,d4,d8⟩
    have eqs (t : ℕ) (ht : 12≤t) := (dark_coordinates t).mp (sync t ht)
    intro t ht
    exact ⟨e3.mpr (fun s hs => (eqs s hs).1) t ht,e5.mpr (fun s hs => (eqs s hs).2.1) t ht,
      e9.mpr (fun s hs => (eqs s hs).2.2) t ht⟩

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R2.H1 := fun a b => dark_iff.mpr ⟨a,b⟩

end OMA.R_oeis_a279144_R1_H2_R2_H1_R2
