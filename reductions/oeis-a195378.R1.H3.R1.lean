import OMAReductions.R_oeis_a195378_R1

-- Credit: @Deldor14; parent reduction by @goldjoshua81-dev.
namespace OMA.R_oeis_a195378_R1_H3_R1
private theorem decimal_period (w n j : ℕ) :
    Nat.fib (n+j*(60*10^w)) % (10*10^w) = Nat.fib n % (10*10^w) := by
  let q : (Matrix (Fin 2) (Fin 2) ℤ) := !![0,1;1,1]

  have matrix_fib (n : ℕ) :
      q^(n+1) = !![(Nat.fib n : ℤ), Nat.fib (n+1); Nat.fib (n+1), Nat.fib (n+2)] := by
    induction n with
    | zero => norm_num [q]
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [q,Matrix.mul_apply,Fin.sum_univ_two,Nat.fib_add_two]

  let high (X : (Matrix (Fin 2) (Fin 2) ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ) :=
    45 + 120*X + 210*X^2 + 252*X^3 + 210*X^4 + 120*X^5 + 45*X^6 + 10*X^7 + X^8

  have tenth (X : (Matrix (Fin 2) (Fin 2) ℤ)) :
      (1+X)^10 = 1 + (10:ℕ) • X + X^2*high X := by
    simp only [high]
    noncomm_ring

  /- A congruence to the identity modulo a multiple of ten lifts by a
  factor of ten when the exponent is multiplied by ten. -/
  have lift {T v : ℕ} (A : (Matrix (Fin 2) (Fin 2) ℤ)) (h : q^T = 1 + (10*v) • A) :
      ∃ B : (Matrix (Fin 2) (Fin 2) ℤ), q^(T*10) = 1 + (10*(10*v)) • B := by
    let X := (10*v) • A
    refine ⟨A + v • (A^2*high X), ?_⟩
    rw [pow_mul,h,tenth]
    simp only [X, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    rw [add_assoc, show (10*v)*(10*v) = 10*(10*v)*v by ring]

  have base : ∃ A : (Matrix (Fin 2) (Fin 2) ℤ), q^60 = 1 + (10:ℕ) • A := by
    refine ⟨!![95672202604,154800875592;154800875592,250473078196],?_⟩
    rw [show 60=59+1 by decide, matrix_fib]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

  have power_identity (w : ℕ) :
      ∃ A : (Matrix (Fin 2) (Fin 2) ℤ), q^(60*10^w) = 1 + (10*10^w) • A := by
    induction w with
    | zero => simpa using base
    | succ w ih =>
      obtain ⟨A,hA⟩ := ih
      obtain ⟨B,hB⟩ := lift A hA
      refine ⟨B,?_⟩
      simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hB

  have read00 (n : ℕ) : (q^(n+1)) 0 0 = (Nat.fib n : ℤ) := by
    rw [matrix_fib]
    rfl

  have single_shift (w n : ℕ) :
      Nat.fib (n+60*10^w) % (10*10^w) = Nat.fib n % (10*10^w) := by
    let T := 60*10^w
    let m := 10*10^w
    obtain ⟨A,hA⟩ := power_identity w
    have shift : q^(n+T+1) = q^(n+1) + m • (A*q^(n+1)) := by
      rw [show n+T+1=T+(n+1) by omega, pow_add, hA, add_mul,one_mul,Matrix.smul_mul]
    have e := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M 0 0) shift
    change (q^(n+T+1)) 0 0 = (q^(n+1)) 0 0 + m • (A*q^(n+1)) 0 0 at e
    rw [read00,read00,nsmul_eq_mul] at e
    apply (ZMod.natCast_eq_natCast_iff' _ _ m).mp
    have z := congrArg (Int.castRingHom (ZMod m)) e
    simpa using z
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, single_shift, ih]

private theorem mem_digits_ofDigits {b d : ℕ} (hb : 1 < b) (L : List ℕ)
    (legal : ∀ a ∈ L, a < b) (hd : d ∈ Nat.digits b (Nat.ofDigits b L)) : d ∈ L := by
  induction L with
  | nil => simp at hd
  | cons a t ih =>
    have ha := legal a List.mem_cons_self
    have ht : ∀ x ∈ t, x < b := fun x hx => legal x (by simp [hx])
    rw [Nat.ofDigits_cons] at hd
    by_cases h : a ≠ 0 ∨ Nat.ofDigits b t ≠ 0
    · rw [Nat.digits_add b hb a _ ha h] at hd
      rcases List.mem_cons.mp hd with e | e
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons.mpr (.inr (ih ht e))
    · push Not at h
      simp [h.1,h.2] at hd

/-- Each digit of the unpadded suffix is an actual digit of the number. -/
theorem mem_digits_of_mem_suffix {b d n : ℕ} (hb : 1 < b) (w : ℕ)
    (hd : d ∈ Nat.digits b (n % b^w)) : d ∈ Nat.digits b n := by
  rw [Nat.self_mod_pow_eq_ofDigits_take w n hb] at hd
  exact List.mem_of_mem_take (mem_digits_ofDigits hb _ (fun _ hx =>
    Nat.digits_lt_base hb (List.mem_of_mem_take hx)) hd)



private theorem quotient_digit {x d : ℕ} (w : ℕ) (h : d ∈ Nat.digits 10 (x/10^w)) :
    d ∈ Nat.digits 10 x := by
  induction w generalizing x with
  | zero => simpa using h
  | succ w ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    have mem := ih h
    by_cases hz : x=0
    · simp [hz] at mem
    · rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<x)]
      exact .tail _ mem

theorem leading_padding_zero {x w : ℕ} (hx : 10^(w+1) ≤ x)
    (short : x % (10*10^w) < 10^w) : 0 ∈ Nat.digits 10 x := by
  apply quotient_digit w
  have pos : 0<x/10^w := Nat.div_pos (by have := Nat.pow_le_pow_right (by decide : 0<10)
                                              (Nat.le_succ w); omega) (by positivity)
  have dig : x / 10^w % 10 = 0 := by
    rw [← Nat.mod_mul_left_div_self]
    exact Nat.div_eq_of_lt short
  rw [Nat.digits_def' (by decide : 1<10) pos, dig]
  simp


private theorem block_of_certificate (h r : ℕ) (small : r+128*2^h≤2^20) :
  let M : ℕ := 10^160
  let dbl (m : ℕ) (odd : Bool) (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
    if odd then (p.2^2+p.1^2,p.2*(2*p.1+p.2)) else (p.1*(2*p.2-p.1),p.2^2+p.1^2)
  let fast (m f n : ℕ) :=
    Nat.rec (motive:=fun _ => ℕ → ZMod m × ZMod m) (fun _ => (0,1))
      (fun _ prev x => dbl m (x%2==1) (prev (x/2))) f n
  let fill (fuel seen n : ℕ) := Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun s _ => s)
      (fun _ prev s x => if s=1023 then s else if x=0 then s else
         prev (s ||| 2^(x%10)) (x/10)) fuel seen n
  let allDigits (n : ℕ) := fill 160 0 n == 1023
  let scan (f a b : ℕ) := Nat.rec (motive:=fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun _ prev x y => allDigits x && prev y ((x+y)%M)) f a b
  let block (r len : ℕ) : Bool :=
    let p := fast M 20 r
    scan len p.1.val p.2.val
  let tree (h r : ℕ) := Nat.rec (motive:=fun _ => ℕ → Bool) (fun a => block a 128)
      (fun e prev a => prev a && prev (a+128*2^e)) h r
  tree h r = true → ∀ n : ℕ, r≤n → n<r+128*2^h →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % M) := by
  intro M dbl fast fill allDigits scan block tree
  have fast0 (m n : ℕ) : fast m 0 n=(0,1) := rfl
  have fastS (m f n : ℕ) : fast m (f+1) n=dbl m (n%2==1) (fast m f (n/2)) := rfl

  have fast_sound (m f n : ℕ) (h : n<2^f) :
      fast m f n = ((Nat.fib n : ZMod m),(Nat.fib (n+1) : ZMod m)) := by
    induction f generalizing n with
    | zero =>
      have : n=0 := by simpa using h
      simp [this,fast0]
    | succ f ih =>
      rw [pow_succ] at h
      rw [fastS,ih (n/2) (by omega)]
      let t := n/2
      have le : Nat.fib t ≤ 2*Nat.fib (t+1) := by
        have := Nat.fib_le_fib_succ (n:=t)
        omega
      by_cases odd : n%2=1
      · have eq : n=2*t+1 := by dsimp [t]; omega
        simp only [odd,beq_self_eq_true,dbl,ite_true]
        change _ = ((Nat.fib n : ZMod m), (Nat.fib (n+1) : ZMod m))
        conv_rhs => rw [eq, Nat.fib_two_mul_add_one, Nat.fib_two_mul_add_two]
        push_cast
        rfl
      · have eq : n=2*t := by dsimp [t]; omega
        simp only [show (n%2==1)=false by simpa using odd,dbl]
        change _ = ((Nat.fib n : ZMod m), (Nat.fib (n+1) : ZMod m))
        conv_rhs => rw [eq, Nat.fib_two_mul, Nat.fib_two_mul_add_one]
        push_cast [le]
        rfl

  have fill0 (s n : ℕ) : fill 0 s n=s := rfl
  have fillS (f s n : ℕ) : fill (f+1) s n =
      (if s=1023 then s else if n=0 then s else fill f (s ||| 2^(n%10)) (n/10)) := rfl
  have sound (f s n d : ℕ) (bit : (fill f s n).testBit d=true) :
      s.testBit d=true ∨ d∈Nat.digits 10 n := by
    induction f generalizing s n with
    | zero => exact Or.inl (by rwa [fill0] at bit)
    | succ f ih =>
      by_cases done : s=1023
      · exact Or.inl (by simpa only [fillS,if_pos done] using bit)
      by_cases empty : n=0
      · exact Or.inl (by simpa only [fillS,if_neg done,if_pos empty] using bit)
      simp only [fillS,if_neg done,if_neg empty] at bit
      rcases ih _ _ bit with old | past
      · rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at old
        rcases old with early | eq
        · exact Or.inl early
        · right
          rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<n)]
          exact List.mem_cons.mpr (Or.inl (of_decide_eq_true eq).symm)
      · right
        rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<n)]
        exact .tail _ past
  have full_sound {n d : ℕ} (yes : allDigits n=true) (low : d<10) : d∈Nat.digits 10 n := by
    have value : fill 160 0 n=1023 := beq_iff_eq.mp yes
    have bit : (fill 160 0 n).testBit d=true := by
      rw [value,show (1023:ℕ)=2^10-1 by decide,Nat.testBit_two_pow_sub_one]
      simp [low]
    simpa using sound 160 0 n d bit

  have scanS (f a b : ℕ) : scan (f+1) a b = (allDigits a && scan f b ((a+b)%M)) := rfl

  have scan_sound (len r : ℕ)
      (h : scan len (Nat.fib r % M) (Nat.fib (r+1) % M)=true) :
      ∀ n, r≤n → n<r+len → ∀ d<10, d∈Nat.digits 10 (Nat.fib n % M) := by
    induction len generalizing r with
    | zero => omega
    | succ f ih =>
      simp only [scanS,Bool.and_eq_true] at h
      intro n hlo hhi d hd
      by_cases eq : n=r
      · subst n
        exact full_sound h.1 hd
      · apply ih (r+1) _ n (by omega) (by omega) d hd
        rw [Nat.fib_add_two, Nat.add_mod (Nat.fib r) (Nat.fib (r+1)) M]
        exact h.2

  have block_sound (r len : ℕ) (small : r<2^20) (h : block r len=true) :
      ∀ n, r≤n → n<r+len → ∀ d<10, d∈Nat.digits 10 (Nat.fib n % M) := by
    simp only [block,fast_sound M 20 r small,ZMod.val_natCast] at h
    exact scan_sound len r h

  have treeS (h r : ℕ) : tree (h+1) r=(tree h r && tree h (r+128*2^h)) := rfl

  have tree_sound (h r : ℕ) (small : r+128*2^h≤2^20) (cert : tree h r=true) :
      ∀ n, r≤n → n<r+128*2^h → ∀ d<10, d∈Nat.digits 10 (Nat.fib n % M) := by
    induction h generalizing r with
    | zero =>
      simp only [pow_zero,mul_one] at small ⊢
      exact block_sound r 128 (by omega) cert
    | succ h ih =>
      simp only [treeS,Bool.and_eq_true] at cert
      rw [pow_succ,← Nat.mul_assoc] at small ⊢
      intro n hlo hhi d hd
      by_cases left : n<r+128*2^h
      · exact ih r (by omega) cert.1 n hlo left d hd
      · exact ih (r+128*2^h) (by omega) cert.2 n (by omega) (by omega) d hd

  exact tree_sound h r small

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_5001 : ∀ n : ℕ, 5001≤n → n<9097 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 5001 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_9097 : ∀ n : ℕ, 9097≤n → n<13193 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 9097 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_13193 : ∀ n : ℕ, 13193≤n → n<17289 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 13193 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_17289 : ∀ n : ℕ, 17289≤n → n<21385 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 17289 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_21385 : ∀ n : ℕ, 21385≤n → n<25481 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 21385 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_25481 : ∀ n : ℕ, 25481≤n → n<29577 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 25481 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_29577 : ∀ n : ℕ, 29577≤n → n<33673 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 29577 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_33673 : ∀ n : ℕ, 33673≤n → n<37769 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 33673 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_37769 : ∀ n : ℕ, 37769≤n → n<41865 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 37769 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_41865 : ∀ n : ℕ, 41865≤n → n<45961 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 41865 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_45961 : ∀ n : ℕ, 45961≤n → n<50057 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 45961 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_50057 : ∀ n : ℕ, 50057≤n → n<54153 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 50057 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_54153 : ∀ n : ℕ, 54153≤n → n<58249 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 54153 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_58249 : ∀ n : ℕ, 58249≤n → n<62345 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 58249 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_62345 : ∀ n : ℕ, 62345≤n → n<66441 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 62345 (by decide)
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem window_66441 : ∀ n : ℕ, 66441≤n → n<70537 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  apply block_of_certificate 5 66441 (by decide)
  decide +kernel

private theorem covered : ∀ n : ℕ, 5001 ≤ n → n ≤ 70536 →
    ∀ d<10, d∈Nat.digits 10 (Nat.fib n % 10^160) := by
  intro n lo hi
  by_cases cut : n < 37769
  · by_cases cut : n < 21385
    · by_cases cut : n < 13193
      · by_cases cut : n < 9097
        · exact window_5001 n (by omega) (by omega)
        · exact window_9097 n (by omega) (by omega)
      · by_cases cut : n < 17289
        · exact window_13193 n (by omega) (by omega)
        · exact window_17289 n (by omega) (by omega)
    · by_cases cut : n < 29577
      · by_cases cut : n < 25481
        · exact window_21385 n (by omega) (by omega)
        · exact window_25481 n (by omega) (by omega)
      · by_cases cut : n < 33673
        · exact window_29577 n (by omega) (by omega)
        · exact window_33673 n (by omega) (by omega)
  · by_cases cut : n < 54153
    · by_cases cut : n < 45961
      · by_cases cut : n < 41865
        · exact window_37769 n (by omega) (by omega)
        · exact window_41865 n (by omega) (by omega)
      · by_cases cut : n < 50057
        · exact window_45961 n (by omega) (by omega)
        · exact window_50057 n (by omega) (by omega)
    · by_cases cut : n < 62345
      · by_cases cut : n < 58249
        · exact window_54153 n (by omega) (by omega)
        · exact window_58249 n (by omega) (by omega)
      · by_cases cut : n < 66441
        · exact window_62345 n (by omega) (by omega)
        · exact window_66441 n (by omega) (by omega)

/-- Zero only needs the upper block when the full-width suffix omits zero.
If the suffix is short, an actual padding zero is already present. -/
def H1 : Prop := ∀ n : ℕ, 5000 < n →
    let r := n % (60*10^159)
    let s := Nat.fib r % 10^160
    ¬ (5001 ≤ r ∧ r ≤ 70536) → 10^159 ≤ s → 0 ∉ Nat.digits 10 s →
    0 ∈ Nat.digits 10 (Nat.fib n / 10^160)

/-- For each nonzero digit, restrict to residue classes whose suffix omits it.
The completely verified index interval is discarded on every period. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n →
    let r := n % (60*10^159)
    let s := Nat.fib r % 10^160
    ¬ (5001 ≤ r ∧ r ≤ 70536) → ∀ d : ℕ, 0<d → d<10 → d ∉ Nat.digits 10 s →
      d ∈ Nat.digits 10 (Nat.fib n / 10^160)

theorem main : H1 → H2 → OMA.R_oeis_a195378_R1.H3 := by
  let period := 60*10^159
  let modulus : ℕ := 10^160
  let suffix (n : ℕ) := Nat.fib (n%period) % modulus
  have suffix_eq (n : ℕ) : suffix n = Nat.fib n % modulus := by
    have h := decimal_period 159 (n%period) (n/period)
    have heq : n%period+(n/period)*period=n := by
      rw [Nat.mul_comm (n/period) period,Nat.mod_add_div]
    change Nat.fib (n%period+(n/period)*period) % modulus = suffix n at h
    rwa [heq,eq_comm] at h
  intro hzero hnonzero n hn d hd
  by_cases window : 5001 ≤ n%period ∧ n%period ≤ 70536
  · apply mem_digits_of_mem_suffix (by decide : 1<10) 160
    change d ∈ Nat.digits 10 (Nat.fib n % modulus)
    rw [← suffix_eq]
    exact covered _ window.1 window.2 d hd
  by_cases low : d ∈ Nat.digits 10 (suffix n)
  · apply mem_digits_of_mem_suffix (by decide : 1<10) 160
    rwa [suffix_eq] at low
  by_cases zero : d=0
  · subst d
    by_cases full : 10^159 ≤ suffix n
    · exact quotient_digit 160 (hzero n hn window full low)
    · apply leading_padding_zero (w:=159)
      · exact le_trans (show 10^160 ≤ Nat.fib 800 by norm_num) (Nat.fib_mono (by omega))
      · change Nat.fib n % modulus < 10^159
        rw [← suffix_eq]
        omega
  · exact quotient_digit 160 (hnonzero n hn window d (by omega) hd low)

end OMA.R_oeis_a195378_R1_H3_R1
