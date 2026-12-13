import OMAReductions.R_oeis_a279143_R1

/-!
Rule 137 from the single seed, OEIS A279143. The five target residues in @mw079's reduction
have two causes. Four are births of a dark even site. At the exceptional phase a lit upper
neighbor and a pair of equal odd neighbors force survival; a nearby birth excludes the eastern
odd neighbor. The even-sublattice update also yields a four-corner parity formula for every
rectangle and every stage. The bounded guard certificates use the front representation and
uniform period theorem of the companion dark-site submission by @i-qedaudit, with separate
checks of the light-site conditions. The finite-frame approach goes back to the project's
merged reduction and its sibling A279141. The remaining hypotheses only inspect finite
time intervals at each eligible deeper layer.
Credit: @i-qedaudit.
-/

namespace OMA.R_oeis_a279143_R1_H2_R1
open OMA.S_oeis_a279143 Finset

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

theorem dark_neighbors (t : ℕ) (x y : ℤ) (even : (x+y)%2=0) (h : cell 137 t x y=false) :
    cell 137 t (x+1) y=false ∧ cell 137 t (x-1) y=false ∧
    cell 137 t x (y+1)=false ∧ cell 137 t x (y-1)=false := by
  have dom := OMA.R_oeis_a279143_R1.local_rules.1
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

theorem survivor (t : ℕ) (x : ℤ) (odd : x%2=1) (east : cell 137 t (x+2) 1=false)
    (upper : cell 137 t x 2=true) (pair : cell 137 t (x-1) 1=cell 137 t x 0) :
    cell 137 (t+1) x 1=true := by
  have dom := OMA.R_oeis_a279143_R1.local_rules.1
  have hm := (dom t x 2 (by omega) upper).2.2.2
  change cell 137 t x 1=true at hm
  have off : cell 137 t (x+1) 1=false := by
    cases he : cell 137 t (x+1) 1 with
    | false => rfl
    | true =>
      have bad := (dom t (x+1) 1 (by omega) he).1
      rw [show x+1+1=x+2 by ring,east] at bad
      contradiction
  change (137:ℕ).testBit ((cell 137 t x 1).toNat+2*((cell 137 t (x+1) 1).toNat+
    (cell 137 t (x-1) 1).toNat+(cell 137 t x 2).toNat+(cell 137 t x 0).toNat))=true
  rw [hm,off,pair,upper]
  cases cell 137 t x 0 <;> decide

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

theorem line_sum {G : Type*} [AddCommGroup G] (f : ℤ → G) (p : ℤ) (m : ℕ) :
    ∑ i ∈ range m, (f (p+i+1)-f (p+i)) = f (p+m)-f p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,← add_assoc]
    abel

theorem rectangle_sum {G : Type*} [AddCommGroup G] (F : ℤ → ℤ → G) (p q : ℤ) (m n : ℕ) :
    ∑ i ∈ range m, ∑ j ∈ range n,
      ((F (p+i+1) (q+j+1)-F (p+i) (q+j+1))-(F (p+i+1) (q+j)-F (p+i) (q+j))) =
    (F (p+m) (q+n)-F p (q+n))-(F (p+m) q-F p q) := by
  calc
    _ = ∑ i ∈ range m, ((F (p+i+1) (q+n)-F (p+i) (q+n))-(F (p+i+1) q-F (p+i) q)) := by
      apply sum_congr rfl
      intro i _
      exact line_sum (fun y => F (p+i+1) y-F (p+i) y) q n
    _ = ∑ i ∈ range m, ((F (p+i+1) (q+n)-F (p+i+1) q)-(F (p+i) (q+n)-F (p+i) q)) := by
      apply sum_congr rfl
      intros
      abel
    _ = (F (p+m) (q+n)-F (p+m) q)-(F p (q+n)-F p q) :=
      line_sum (fun x => F x (q+n)-F x q) p m
    _ = _ := by abel

theorem local_flux (t : ℕ) (p q : ℤ) :
    let v (b : Bool) : ZMod 2 := b.toNat
    let F (a b : ℤ) := v (cell 137 t (a+b-1) (a-b))
    v (cell 137 (t+1) (p+q) (p-q)) + v (cell 137 t (p+q) (p-q)) + 1 =
      (F (p+1) (q+1)-F p (q+1))-(F (p+1) q-F p q) := by
  intro v F
  rw [even_update t (p+q) (p-q) (by omega)]
  dsimp only [F]
  rw [show p+1+(q+1)-1=p+q+1 by ring,show p+1-(q+1)=p-q by ring,
    show p+(q+1)-1=p+q by ring,show p-(q+1)=p-q-1 by ring,
    show p+1+q-1=p+q by ring,show p+1-q=p-q+1 by ring]
  have algebra (c e w n s : Bool) :
      v ((!c) ^^ e ^^ w ^^ n ^^ s) + v c + 1 = (v e-v s)-(v n-v w) := by
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide
  exact algebra _ _ _ _ _

theorem rectangle_flux (t : ℕ) (p q : ℤ) (m n : ℕ) :
    let E (s : ℕ) (a b : ℤ) : ZMod 2 := (cell 137 s (a+b) (a-b)).toNat
    let O (a b : ℤ) : ZMod 2 := (cell 137 t (a+b-1) (a-b)).toNat
    ∑ i ∈ range m, ∑ j ∈ range n, (E (t+1) (p+i) (q+j) + E t (p+i) (q+j) + 1) =
      (O (p+m) (q+n)-O p (q+n))-(O (p+m) q-O p q) := by
  intro E O
  rw [← rectangle_sum O p q m n]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact local_flux t (p+i) (q+j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem light_certificate :
    (∀ t u : ℕ, 15≤u → 24≤t → u+3≤t → ∃ s : ℕ, 24≤ s ∧ u+3≤ s ∧ s<2^(u+3) ∧
      s%8=t%8 ∧ cell 137 t ((t:ℤ)-u) 1=cell 137 s ((s:ℤ)-u) 1) ∧
    (∀ t u r : ℕ, 24≤t → t%2=1 → 15≤u → u≤511 → u+3≤t →
      r∈([2,4,12,20,22]:List ℕ) → (9*(t:ℤ)-u+1)%24=r →
      let x := (t:ℤ)-u
      if r=2 then cell 137 (t-1) x 2=true ∧ cell 137 (t-1) (x-1) 1=cell 137 (t-1) x 0
      else cell 137 (t-1) x 1=false) := by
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
  let phaseTest (W s z : ℕ) : Bool :=
    let t := s+1
    let stride := 2*W+5
    let C := W+2
    if 24 ≤ t ∧ t%2=1 then ([2,4,12,20,22] : List ℕ).all (fun r =>
      (List.range (W/24+1)).all (fun j =>
        let u := 15+(9*t+34-r)%24+24*j
        if u ≤ W ∧ u+3 ≤ t then
          if r=2 then z.testBit (stride*(u-1)+C+2) &&
            decide (z.testBit (stride*u+C+1) = z.testBit (stride*(u-1)+C))
          else !z.testBit (stride*(u-1)+C+1)
        else true))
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
  have checked_cycle : (tracker 511 1027).1=(tracker 511 515).1 ∧
      (tracker 511 1027).2=true := by decide +kernel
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
  have phase_member (s u r z : ℕ) (ht : 24 ≤ s+1) (odd : (s+1)%2=1)
      (lo : 15≤u) (hi : u≤511) (hx : u+3 ≤ s+1) (mem : r ∈ ([2,4,12,20,22]:List ℕ))
      (hr : (9*((s+1:ℕ):ℤ)-u+1)%24 = r) (safe : phaseTest 511 s z = true) :
      if r=2 then z.testBit (1027*(u-1)+513+2)=true ∧
        z.testBit (1027*u+513+1)=z.testBit (1027*(u-1)+513)
      else z.testBit (1027*(u-1)+513+1)=false := by
    have hrle : r≤22 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; omega
    let j := (u-(15+(9*(s+1)+34-r)%24))/24
    have base : u = 15+(9*(s+1)+34-r)%24+24*j := by dsimp [j]; omega
    have hj : j<511/24+1 := by dsimp only [j]; omega
    unfold phaseTest at safe
    simp only [if_pos (show 24 ≤ s+1 ∧ (s+1)%2=1 from ⟨ht,odd⟩)] at safe
    have ok := (List.all_eq_true.mp ((List.all_eq_true.mp safe) r mem)) j (List.mem_range.mpr hj)
    let a : ℕ := 15 + (9*(s+1)+34-r)%24 + 24*j
    have ha : u=a := base
    change (if a ≤ 511 ∧ a + 3 ≤ s + 1 then
      if r=2 then z.testBit (1027*(a-1)+513+2) &&
        decide (z.testBit (1027*a+513+1) = z.testBit (1027*(a-1)+513))
      else !z.testBit (1027*(a-1)+513+1)
      else true) = true at ok
    rw [← ha,if_pos (show u≤511 ∧ u+3≤ s+1 from ⟨hi,hx⟩)] at ok
    by_cases h : r=2 <;> simpa [h] using ok
  have row_bit (s k b : ℕ) (even : s%2=0) (hk : k≤511) (hb : b≤2) :
      cell 137 s ((s:ℤ)-k) (b:ℤ) = (packet 511 s).testBit (1027*k+513+b) := by
    have e := packet_correct 511 s (k:ℤ) (b:ℤ) (by rw [abs_of_nonneg (by positivity)]; omega)
    have hi : index 511 (k:ℤ) (b:ℤ) = ((1027*k+513+b:ℕ):ℤ) := by
      unfold index
      push_cast
      ring
    have read (z i : ℕ) : readBit z (i:ℤ) = z.testBit i := by
      unfold readBit
      rw [if_pos (show (0:ℤ) ≤ (i:ℤ) by exact_mod_cast Nat.zero_le i)]
      rfl
    rw [hi,read,show bg s=false by simp [bg,even],Bool.xor_false] at e
    exact e
  have fine_guard (t u r : ℕ) (ht : 24≤t) (odd : t%2=1) (lo : 15≤u) (hi : u≤511)
      (hx : u+3≤t) (mem : r∈([2,4,12,20,22]:List ℕ)) (hr : (9*(t:ℤ)-u+1)%24=r) :
      let x := (t:ℤ)-u
      if r=2 then cell 137 (t-1) x 2=true ∧ cell 137 (t-1) (x-1) 1=cell 137 (t-1) x 0
      else cell 137 (t-1) x 1=false := by
    intro x
    let s := t-1
    let j := if s<515 then s else 515+(s-515)%512
    have srel : t=s+1 := by dsimp [s]; omega
    have same : packet 511 s = packet 511 j := by
      by_cases hs : s<515
      · simp only [j,if_pos hs]
      · simp only [j,if_neg hs]
        exact cycle_phase (packet 511) 515 512 packet_period s (by omega)
    have jhi : j<1027 := by dsimp [j]; split <;> omega
    have js : 24≤j+1 ∧ (j+1)%2=1 ∧ u+3≤j+1 ∧ (9*((j+1:ℕ):ℤ)-u+1)%24=r := by
      dsimp only [j]; split <;> omega
    have bit := phase_member j u r (packet 511 j) js.1 js.2.1 lo hi js.2.2.1 mem js.2.2.2
      (track_safe 511 1027 checked_cycle.2 j jhi)
    rw [← same] at bit
    have se : s%2=0 := by omega
    have xeq : x=(s:ℤ)-(u-1:ℕ) := by dsimp [x]; omega
    have weq : x-1=(s:ℤ)-u := by dsimp [x]; omega
    have center (b : ℕ) (hb : b≤2) : cell 137 s x b =
        (packet 511 s).testBit (1027*(u-1)+513+b) := by
      rw [xeq]; exact row_bit s (u-1) b se (by omega) hb
    have west : cell 137 s (x-1) 1=(packet 511 s).testBit (1027*u+513+1) := by
      rw [weq]; exact row_bit s u 1 se hi (by decide)
    change (if r=2 then cell 137 s x 2=true ∧ cell 137 s (x-1) 1=cell 137 s x 0
      else cell 137 s x 1=false)
    rw [show cell 137 s x 2 = _ from center 2 (by decide),
      show cell 137 s x 0 = _ from center 0 (by decide),
      show cell 137 s x 1 = _ from center 1 (by decide),west]
    exact bit
  have representative (t u : ℕ) (hu : 15≤u) (ht : 24≤t) (hx : u+3≤t) :
      ∃ s : ℕ, 24 ≤ s ∧ u+3 ≤ s ∧ s < 2^(u+3) ∧ s%8=t%8 ∧ front t u 1=front s u 1 := by
    let P := 2^(u+2)
    have pos : 0<P := by dsimp [P]; positivity
    have cap : u+3≤P := Nat.lt_two_pow_self
    have late : 24 ≤ P := calc
      24 ≤ (2:ℕ)^5 := by decide
      _ ≤ 2^(u+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have double : 2^(u+3) = 2*P := by dsimp [P]; rw [pow_succ]; omega
    by_cases small : t<P
    · exact ⟨t,ht,hx,by omega,rfl,rfl⟩
    · let r := (t-P)%P
      have rlt : r<P := Nat.mod_lt _ pos
      have div8 : 8 ∣ P := by
        refine ⟨2^(u-1),?_⟩
        dsimp only [P]
        rw [show u+2=3+(u-1) by omega,pow_add]
        norm_num
      have rem : r%8=(t-P)%8 := Nat.mod_mod_of_dvd _ div8
      have rem' : (P+r)%8=t%8 := by obtain ⟨k,h⟩ := div8; omega
      exact ⟨P+r,by omega,by omega,by omega,rem',cycle_phase (fun i => front i u 1) P P
        (front_period u 1) t (by omega)⟩
  exact ⟨representative,fine_guard⟩

def H1 : Prop := ∀ t u : ℕ, 512 ≤ u → u+3 ≤ t → t%2=1 → t < 2^(u+5) →
    (((t:ℤ)-u)%8=3 ∨ (9*(t:ℤ)-u+1)%24=22) →
    cell 137 (t-1) ((t:ℤ)-u) 1=false

def H2 : Prop := ∀ t u : ℕ, 512 ≤ u → u+3 ≤ t → t%2=1 → t < 2^(u+3) →
    (9*(t:ℤ)-u+1)%24=2 →
    cell 137 (t-1) ((t:ℤ)-u) 2=true ∧
    cell 137 (t-1) (((t:ℤ)-u)-1) 1=cell 137 (t-1) ((t:ℤ)-u) 0

theorem main : H1 → H2 → OMA.R_oeis_a279143_R1.H2 := by
  let front (t : ℕ) (u y : ℤ) := cell 137 t ((t:ℤ)-u) y
  have representative := light_certificate.1
  have fine_guard := light_certificate.2
  intro births pulse t x ht hx inside odd cases_
  let u := ((t:ℤ)-x).toNat
  have hu : (u:ℤ)=(t:ℤ)-x := by dsimp only [u]; omega
  have ulo : 15≤u := by omega
  obtain ⟨s,st,sx,lim,ph,same⟩ := representative t u ulo ht (by omega)
  have so : s%2=1 := by omega
  let a := (s:ℤ)-u
  have good : a%8=3 ∨ (9*(s:ℤ)-u+1)%24=2 ∨ (9*(s:ℤ)-u+1)%24=22 := by
    dsimp only [a]
    omega
  have ao : a%2=1 := by dsimp only [a] at *; omega
  have pos : (s-1)+1=s := by omega
  have primary (v : ℕ) (vl : 15≤v) (vx : v+3≤ s)
      (bound : s<2^(v+5)) (eligible : ((s:ℤ)-v)%8=3 ∨ (9*(s:ℤ)-v+1)%24=22) :
      cell 137 (s-1) ((s:ℤ)-v) 1=false := by
    by_cases small : v≤511
    · let r := ((9*(s:ℤ)-v+1)%24).toNat
      have hr : (9*(s:ℤ)-v+1)%24=r := by dsimp [r]; omega
      have which : r=4 ∨ r=12 ∨ r=20 ∨ r=22 := by omega
      have mem : r∈([2,4,12,20,22]:List ℕ) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
      have h := fine_guard s v r st so vl small vx mem hr
      simpa only [if_neg (show ¬ r=2 by omega)] using h
    · exact births s v (by omega) vx so bound eligible
  suffices lit : cell 137 s a 1=true by
    have ans : front t u 1=true := same.trans lit
    simpa only [front,hu,sub_sub_cancel] using ans
  by_cases exc : (9*(s:ℤ)-u+1)%24=2
  · have guard : cell 137 (s-1) a 2=true ∧ cell 137 (s-1) (a-1) 1=cell 137 (s-1) a 0 := by
      by_cases small : u≤511
      · simpa [a] using (fine_guard s u 2 st so ulo small sx (by decide) exc)
      · exact pulse s u (by omega) sx so lim exc
    have gap : 15≤u-2 := by omega
    have plus : (s:ℤ)-(u-2:ℕ)=a+2 := by dsimp only [a]; omega
    have e := primary (u-2) gap (by omega) (by rwa [show u-2+5=u+3 by omega])
      (Or.inl (by omega))
    rw [plus] at e
    exact pos ▸ survivor (s-1) a ao e guard.1 guard.2
  · have eligibility : a%8=3 ∨ (9*(s:ℤ)-u+1)%24=22 := by rcases good with h|h|h <;> tauto
    have bound : s<2^(u+5) := lt_of_lt_of_le lim (Nat.pow_le_pow_right (by decide) (by omega))
    have prev := primary u ulo sx bound eligibility
    exact pos ▸ even_dark_birth (s-1) a 1 (by omega) prev

end OMA.R_oeis_a279143_R1_H2_R1
