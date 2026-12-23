import OMAReductions.R_oeis_a279143_R1

/-!
Rule 137 from the single seed, OEIS A279143. This refines @mw079's moving-front reduction
and its depth-15 edge theorem. Related finite front frames occur in @braklouis's split of
A279141 and @zxcipo753's depth-31 submission. The prior row-closure tests are recorded
by @anuragbhatnagar. Here a triangular recurrence proves a uniform eventual power-of-two
period at every front depth for every transverse position. A separate packed calculation
certifies the first 512 layers for all time and the designated dark sites in that band.
The only remaining tests at each deeper eligible layer are a finite startup and one cycle.
Credit: @i-qedaudit.
-/

namespace OMA.R_oeis_a279143_R1_H1_R1
open OMA.S_oeis_a279143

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

/- General depth-dependent period, exact repetition of the complete finite band,
and the dark-residue condition in the first 512 layers. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem front_certificate :
    (∀ (u : ℕ) (y : ℤ) (t : ℕ), 2^(u+2) ≤ t →
      cell 137 (t+2^(u+2)) (((t+2^(u+2):ℕ):ℤ)-u) y = cell 137 t ((t:ℤ)-u) y) ∧
    (∀ (t u : ℕ), 515 ≤ t → u ≤ 511 → ∀ y : ℤ,
      cell 137 (t+512) (((t+512:ℕ):ℤ)-u) y = cell 137 t ((t:ℤ)-u) y) ∧
    (∀ (t u : ℕ), 24 ≤ t → 15 ≤ u → u ≤ 511 → u+3 ≤ t →
      (9*(t:ℤ)-u+1)%24=0 → cell 137 t ((t:ℤ)-u) 1=false) := by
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
  have front_period (u : ℕ) (y : ℤ) (t : ℕ) (ht : 2^(u+2) ≤ t) :
      front (t+2^(u+2)) (u:ℤ) y = front t u y := by
    let rule (c e w n s : Bool) := (137:ℕ).testBit (c.toNat+2*(e.toNat+w.toNat+n.toNat+s.toNat))
    have neg (i : ℕ) (v a : ℤ) (hv : v<0) : front (i+2) v a = front i v a := by
      have out (s : ℕ) : front s v a = decide (s%2=1) := by
        apply OMA.R_oeis_a279143_R1.outside
        have := le_abs_self ((s:ℤ)-v)
        have := abs_nonneg a
        omega
      rw [out,out,show (i+2)%2=i%2 by omega]
    exact period_below front rule front_step neg (u+1) u y (by omega) t ht
  let phaseTest (W t z : ℕ) : Bool :=
    if 24 ≤ t then (List.range (W/24+1)).all (fun j =>
      let u := 15+(9*t+10)%24+24*j
      decide ((u ≤ W ∧ u+3 ≤ t) → z.testBit ((2*W+5)*u+W+3) = decide (t%2=1)))
    else true
  let tracker (W t : ℕ) : ℕ × Bool :=
    Nat.rec (motive := fun _ => ℕ × Bool) (2^(W+2),true)
      (fun i st => (advance (2*W+5) ((2*W+5)*(W+1)) i st.1,st.2 && phaseTest W i st.1)) t
  have track_data (W t : ℕ) : (tracker W t).1 = packet W t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change advance _ _ t (tracker W t).1 = advance _ _ t (packet W t)
      rw [ih]
  have track_safe (W b : ℕ) (safe : (tracker W b).2 = true) (t : ℕ) (ht : t<b) :
      phaseTest W t (packet W t) = true := by
    induction b generalizing t with
    | zero => omega
    | succ n ih =>
      change ((tracker W n).2 && phaseTest W n (tracker W n).1) = true at safe
      obtain ⟨prev,last⟩ := Bool.and_eq_true_iff.mp safe
      by_cases h : t=n
      · subst t
        rw [track_data] at last
        exact last
      · exact ih prev t (by omega)
  have phase_member (W t u z : ℕ) (ht : 24 ≤ t) (lo : 15 ≤ u) (hi : u ≤ W)
      (hx : u+3 ≤ t) (r : (9*(t:ℤ)-u+1)%24=0) (safe : phaseTest W t z = true) :
      z.testBit ((2*W+5)*u+W+3) = decide (t%2=1) := by
    have base : u = 15+(9*t+10)%24+24*((u-(15+(9*t+10)%24))/24) := by omega
    let j := (u-(15+(9*t+10)%24))/24
    have hj : j<W/24+1 := by dsimp only [j]; omega
    unfold phaseTest at safe
    rw [if_pos ht] at safe
    have ok := of_decide_eq_true ((List.all_eq_true.mp safe) j (List.mem_range.mpr hj))
    change ((15+(9*t+10)%24+24*j ≤ W ∧ 15+(9*t+10)%24+24*j+3 ≤ t) →
      z.testBit ((2*W+5)*(15+(9*t+10)%24+24*j)+W+3) = decide (t%2=1)) at ok
    change u=15+(9*t+10)%24+24*j at base
    rw [← base] at ok
    exact ok ⟨hi,hx⟩
  have checked_cycle : (tracker 511 1027).1 = (tracker 511 515).1 ∧
      (tracker 511 1027).2 = true := by decide +kernel
  have packet_period (t : ℕ) (h : 515 ≤ t) :
      packet 511 (t+512) = packet 511 t := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction r with
    | zero =>
      exact (track_data 511 1027).symm.trans (checked_cycle.1.trans (track_data 511 515))
    | succ r ih =>
      rw [show 515+(r+1)+512=(515+r+512)+1 by omega]
      change advance _ _ (515+r+512) (packet 511 (515+r+512)) =
        advance _ _ (515+r) (packet 511 (515+r))
      rw [ih]
      simp only [advance,show (515+r+512)%2=(515+r)%2 by omega]
  have shifted_read (W u z : ℕ) :
      readBit z (index W (u:ℤ) 1) = z.testBit ((2*W+5)*u+W+3) := by
    have h : index W (u:ℤ) 1 = (((2*W+5)*u+W+3:ℕ):ℤ) := by
      unfold index
      push_cast
      ring
    rw [h]
    let k := (2*W+5)*u+W+3
    change readBit z (k:ℤ) = z.testBit k
    unfold readBit
    rw [if_pos (show (0:ℤ) ≤ (k:ℤ) by exact_mod_cast Nat.zero_le k)]
    rfl
  have finite_band (t u : ℕ) (ht : 24 ≤ t) (lo : 15 ≤ u) (hi : u ≤ 511)
      (hx : u+3 ≤ t) (r : (9*(t:ℤ)-u+1)%24=0) : front t u 1 = false := by
    let j := if t<515 then t else 515+(t-515)%512
    have same : packet 511 t = packet 511 j := by
      by_cases hb : t<515
      · simp only [j,if_pos hb]
      · simp only [j,if_neg hb]
        exact cycle_phase (packet 511) 515 512 packet_period t (by omega)
    have jlo : 24 ≤ j := by dsimp [j]; split <;> omega
    have jhi : j < 1027 := by dsimp [j]; split <;> omega
    have jx : u+3 ≤ j := by dsimp [j]; split <;> omega
    have jr : (9*(j:ℤ)-u+1)%24=0 := by dsimp only [j]; split <;> omega
    have jbg : bg t = decide (j%2=1) := by
      have e : t%2=j%2 := by dsimp only [j]; split <;> omega
      exact congrArg (fun m : ℕ => decide (m=1)) e
    have bit := phase_member 511 j u (packet 511 j) jlo lo hi jx jr
      (track_safe 511 1027 checked_cycle.2 j jhi)
    have sound := packet_correct 511 t (u:ℤ) 1 (by simpa using (show (u:ℤ) ≤ 511 ∧ (u:ℤ)+1 ≤ 2*511+2 by omega))
    rw [same,shifted_read,bit,← jbg] at sound
    have cancel (c b : Bool) (e : (c ^^ b)=b) : c=false := by
      cases c <;> cases b <;> first | rfl | contradiction
    exact cancel _ _ sound
  have whole_band (t u : ℕ) (ht : 515 ≤ t) (hu : u ≤ 511) (y : ℤ) :
      front (t+512) u y = front t u y := by
    by_cases near : |y| ≤ (u:ℤ)
    · have safe : (u:ℤ) ≤ 511 ∧ (u:ℤ)+|y| ≤ 2*511+2 := by omega
      have now := packet_correct 511 t u y safe
      have later := packet_correct 511 (t+512) u y safe
      have parity : bg (t+512) = bg t := by unfold bg; rw [show (t+512)%2=t%2 by omega]
      rw [packet_period t ht,← now,parity] at later
      have cancel (a c b : Bool) (h : (a ^^ b) = (c ^^ b)) : a=c := by
        cases a <;> cases c <;> cases b <;> first | rfl | contradiction
      exact cancel _ _ _ later
    · have exterior (s : ℕ) : front s u y = decide (s%2=1) := by
        apply OMA.R_oeis_a279143_R1.outside
        have := le_abs_self ((s:ℤ)-u)
        omega
      rw [exterior,exterior,show (t+512)%2=t%2 by omega]
  exact ⟨front_period,whole_band,finite_band⟩

def H1 : Prop := ∀ (k j : ℕ), 171 ≤ k →
  let u := 3*k+1
  let t := 8*j+(3*k)%8
  u+3 ≤ t → t < 2^(u+2) → cell 137 t ((t:ℤ)-u) 1 = false

def H2 : Prop := ∀ (k j : ℕ), 171 ≤ k →
  let u := 3*k+1
  let P := 2^(u+2)
  let r := 8*j+(3*k)%8
  r < P → cell 137 (P+r) (((P+r:ℕ):ℤ)-u) 1 = false

theorem main : H1 → H2 → OMA.R_oeis_a279143_R1.H1 := by
  let front (t : ℕ) (u y : ℤ) := cell 137 t ((t:ℤ)-u) y
  have finite_band := front_certificate.2.2
  have front_period := front_certificate.1
  intro early cycle t x ht hx hdepth hres
  let u := ((t:ℤ)-x).toNat
  have hu : (u:ℤ)=(t:ℤ)-x := by dsimp only [u]; omega
  have lo : 15 ≤ u := by omega
  have ux : u+3 ≤ t := by omega
  have hr : (9*(t:ℤ)-u+1)%24=0 := by omega
  suffices answer : front t (u:ℤ) 1=false by
    simpa only [front,hu,sub_sub_cancel] using answer
  by_cases small : u ≤ 511
  · exact finite_band t u ht lo small ux hr
  let k := (u-1)/3
  have uk : u=3*k+1 := by dsimp only [k]; omega
  have tk : t%8=(3*k)%8 := by omega
  have hk : 171 ≤ k := by omega
  let P := 2^(u+2)
  by_cases before : t < P
  · have idt : t=8*(t/8)+(3*k)%8 := by omega
    have he := early k (t/8) hk
    change (3*k+1)+3 ≤ (8*(t/8)+(3*k)%8) →
      (8*(t/8)+(3*k)%8) < 2^((3*k+1)+2) →
      front (8*(t/8)+(3*k)%8) (3*k+1:ℕ) 1 = false at he
    rw [← uk,← idt] at he
    exact he ux before
  · have div8 : 8 ∣ P := by
      refine ⟨2^(u-1),?_⟩
      dsimp only [P]
      rw [show u+2=3+(u-1) by omega,pow_add]
      norm_num
    let r := (t-P)%P
    have rb : r<P := Nat.mod_lt _ (by dsimp only [P]; positivity)
    have rem8 : r%8=t%8 := by
      change ((t-P)%P)%8=t%8
      rw [Nat.mod_mod_of_dvd _ div8]
      obtain ⟨v,hv⟩ := div8
      omega
    have idr : r=8*(r/8)+(3*k)%8 := by omega
    have he := cycle k (r/8) hk
    change (8*(r/8)+(3*k)%8) < 2^((3*k+1)+2) →
      front (2^((3*k+1)+2)+(8*(r/8)+(3*k)%8)) (3*k+1:ℕ) 1 = false at he
    rw [← uk,← idr] at he
    exact (cycle_phase (fun i => front i (u:ℤ) 1) P P (front_period u 1) t (by omega)).trans (he rb)

end OMA.R_oeis_a279143_R1_H1_R1
