import OMAStatements.S_oeis_a259503

-- Credit: @NONO6202
-- OEIS A259503. The bound 133 is attained at (i,j) = (15,7).
-- The restriction on j and the Cassini argument reuse our A259503.R1.
-- See the LeftToSolve notes for the modular sieve and Jacobi descent.
open Nat OMA.S_oeis_a259503
namespace FL

-- Fast doubling and the certified sieve on index pairs.
def fp : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | t+1, n =>
    let (a,b) := fp t (n/2)
    let c := a*(2*b-a)
    let d := b*b+a*a
    if n%2 = 0 then (c,d) else (d,c+d)
lemma fp_ok (t n : ℕ) (h : n < 2^t) : fp t n = (fib n, fib (n+1)) := by
  induction t generalizing n with
  | zero =>
    rw [pow_zero] at h
    have : n = 0 := by omega
    subst n
    rfl
  | succ t ih =>
    rw [pow_succ] at h
    rw [fp, ih (n/2) (by omega)]
    dsimp only
    split
    · have eq : 2*(n/2) = n := by omega
      rw [← sq, ← sq, ← fib_two_mul, ← fib_two_mul_add_one, eq]
    · have eq : 2*(n/2)+1 = n := by omega
      rw [← sq, ← sq, ← fib_two_mul, ← fib_two_mul_add_one, ← fib_add_two, eq, show 2*(n/2)+2=n+1 by omega]
def mask : ℕ → ℕ → ℕ
  | _,0 => 0
  | p,k+1 => (mask p k) ||| (1 <<< (k*k%p))
def pass (p t i j : ℕ) : Bool :=
  let a := (fp 10 (i%t)).1
  let (b,c) := fp 10 (j%t)
  (mask p p).testBit ((a*(2*c-b)+p-1)%p)
def periodOK (p t : ℕ) : Bool :=
  let (a,b) := fp 10 t
  1 < p && 0 < t && t < 1024 && a%p == 0 && b%p == 1
def expand (z : Bool) (M h : ℕ) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  (List.range h).flatMap fun r =>
    (List.range (if z then 1 else h)).map fun s => (x.1+M*r,x.2+M*s)
def advance (z : Bool) (M h p t : ℕ) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (S.flatMap (expand z M h)).filter fun x => pass p t x.1 x.2
lemma lucas_fib (n : ℕ) : lucas n + fib n = 2 * fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    rw [lucas, fib_add_two (n := n+1), fib_add_two (n := n)]
    have c : fib (n+1+1) = fib n + fib (n+1) := fib_add_two
    omega

lemma mask_ok (p m k : ℕ) (h : k < m) : (mask p m).testBit (k*k%p) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : k = m
    · subst k
      right
      rw [Nat.testBit_shiftLeft, Nat.sub_self]
      simp
    · exact Or.inl (ih (by omega))

lemma perFib {p t : ℕ} (ok : periodOK p t = true) (n : ℕ) :
    fib n ≡ fib (n%t) [MOD p] ∧ lucas n ≡ lucas (n%t) [MOD p] := by
  simp only [periodOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hp,ht⟩,hs⟩,ha⟩,hb⟩ := ok
  rw [fp_ok 10 t hs] at ha hb
  change fib t % p = 0 at ha
  change fib (t+1) % p = 1 at hb
  have step (k : ℕ) : fib (k+t) ≡ fib k [MOD p] := by
    induction k using Nat.twoStepInduction with
    | zero => simpa [Nat.ModEq] using ha
    | one => simpa [Nat.ModEq, Nat.add_comm 1 t, Nat.mod_eq_of_lt hp] using hb
    | more k a b =>
      rw [show k+2+t = (k+t)+2 by omega, fib_add_two, fib_add_two,
        show k+t+1 = k+1+t by omega]
      exact a.add b
  have loop (r k : ℕ) : fib (r+t*k) ≡ fib r [MOD p] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (step _).trans ih
  have a := loop (n%t) (n/t)
  rw [Nat.mod_add_div] at a
  have b := loop (n%t+1) (n/t)
  rw [show n%t+1+t*(n/t) = n+1 by have := Nat.mod_add_div n t; omega] at b
  refine ⟨a, ?_⟩
  have ab := b.mul_left 2
  rw [← lucas_fib, ← lucas_fib] at ab
  exact Nat.ModEq.add_right_cancel a ab

lemma pass_ok {p t i j k : ℕ} (ok : periodOK p t = true)
    (eq : k^2+1 = fib i * lucas j) : pass p t i j = true := by
  have h := ok
  simp only [periodOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp,ht⟩,hs⟩,_⟩,_⟩ := h
  have g := (perFib ok i).1.mul (perFib ok j).2
  rw [← eq] at g
  have h1 : fib (i%t) * lucas (j%t) + p - 1 = fib (i%t) * lucas (j%t) + (p-1) := by omega
  have e := g.add_right (p-1)
  rw [show k^2+1+(p-1)=k*k+p by rw [sq];omega] at e
  change (k*k+p)%p = _ at e
  rw [Nat.add_mod_right] at e
  unfold pass
  rw [fp_ok 10 (i%t) ((Nat.mod_lt _ ht).trans hs), fp_ok 10 (j%t) ((Nat.mod_lt _ ht).trans hs)]
  dsimp only
  rw [← lucas_fib, Nat.add_sub_cancel, h1, ← e, Nat.mul_mod k k p]
  exact mask_ok p p (k%p) (Nat.mod_lt _ (by omega))

abbrev Steps := List (ℕ × ℕ × ℕ)
def valid : ℕ → Steps → Bool
  | M,[] => M == 40320
  | M,(h,p,t)::rest =>
    0 < h && periodOK p t && (M*h)%t == 0 && valid (M*h) rest
def sieve (z : Bool) : ℕ → Steps → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _,[],S => S
  | M,(h,p,t)::rest,S => sieve z (M*h) rest (advance z M h p t S)
lemma sieve_ok (z : Bool) (i j k : ℕ) (hj : z = true → j = 0)
    (eq : k^2 + 1 = fib i * lucas j) (M : ℕ) (steps : Steps) (S : List (ℕ × ℕ))
    (ok : valid M steps = true) (h : (i%M,j%M) ∈ S) :
    (i%40320,j%40320) ∈ sieve z M steps S := by
  induction steps generalizing M S with
  | nil =>
    simp [valid] at ok
    subst M
    exact h
  | cons r rest ih =>
    obtain ⟨b,p,t⟩ := r
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨hb,hp⟩,hd⟩,hr⟩ := ok
    rw [sieve]
    apply ih _ _ hr
    refine List.mem_filter.mpr ⟨?_,?_⟩
    · refine List.mem_flatMap.mpr ⟨_,h,?_⟩
      unfold expand
      refine List.mem_flatMap.mpr ⟨i/M%b,List.mem_range.mpr (Nat.mod_lt _ hb),?_⟩
      refine List.mem_map.mpr ⟨j/M%b,List.mem_range.mpr ?_,?_⟩
      · split
        · rename_i hz
          simp [hj hz]
        · exact Nat.mod_lt _ hb
      · rw [Nat.mod_mul (x:=i) (a:=M), Nat.mod_mul (x:=j) (a:=M)]
    · have d := Nat.dvd_of_mod_eq_zero hd
      simpa only [pass,Nat.mod_mod_of_dvd _ d] using pass_ok hp eq

def initial (z : Bool) : List (ℕ × ℕ) :=
  (List.range 6).map fun i => (i,if z then 0 else 1)
def bases (z : Bool) : List (ℕ × ℕ) :=
  if z then [(1,0),(2,0),(5,0),(7,0)]
  else [(1,1),(2,1),(3,1),(5,1),(5,7),(15,7)]
def signedBase (z : Bool) (x : ℕ × ℕ) : Bool :=
  (bases z).any fun b =>
    (x.2%10080 == b.2) && (x.1%10080 == b.1 ||
       (x.1%2 == 1 && x.1%10080 + b.1 == 10080))
def tests : Steps := [
  (2,8,12),(2,3,8),(1,9,24),(1,16,24),(2,7,16),
  (1,23,48),(2,47,32),(1,64,96),(1,1103,96),(2,128,192),
  (1,769,192),(1,2207,64),(1,3167,192),(2,256,384),(1,1087,128),
  (1,4481,128),(3,17,36),(1,19,18),(1,27,72),(1,107,72),
  (5,5,20),(1,11,10),(1,31,30),(1,41,40),(1,61,60),
  (1,181,90),(1,241,240),(1,541,90),(1,641,640),(1,1601,160),
  (1,3041,160),(1,8641,720),(7,13,28),(1,29,14),(1,49,112),
  (1,71,70),(1,83,168),(1,167,336),(1,211,42),(1,223,448),
  (1,449,448),(1,631,630),(1,2689,896),(1,281,56)]

-- Exclude Lucas indices other than zero or one modulo six.
lemma recV (n : ℕ) : lucas (2*(n+2)) + lucas (2*n) = 3 * lucas (2*(n+1)) := by
  rw [show 2*(n+2) = 2*n+2+2 by ring, show 2*(n+1) = 2*n+2 by ring,
    lucas, lucas, lucas]
  omega

lemma shift (d n : ℕ) : lucas (2*(n+2*d)) + lucas (2*n) = lucas (2*(n+d))*lucas (2*d) := by
  induction d using Nat.twoStepInduction generalizing n with
  | zero => simp [show lucas 0 = 2 by rfl]; ring
  | one => simpa [show lucas (2*1) = 3 by rfl, mul_comm] using recV n
  | more d ih ih' =>
    have a := ih (n+2)
    have b := ih' (n+1)
    have e := recV (n+2*d+2)
    have h := recV d
    have u := recV n
    have hh := congrArg (· * lucas (2*(2+n+d))) h
    ring_nf at a b e u hh ⊢
    nlinarith only [a,b,e,u,hh]

lemma doubleV (d : ℕ) : lucas (2*(2*d)) + 2 = (lucas (2*d))^2 := by
  simpa [show lucas 0 = 2 by rfl, sq] using shift d 0

lemma dyadic (s : ℕ) : lucas (2*(2^s)) % 4 = 3 ∧ (s = 0 ∨ lucas (2*(2^s)) % 3 ≠ 0) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ']
    have h := doubleV (2^s)
    have eq4 := congrArg (· % 4) h
    have eq3 := congrArg (· % 3) h
    rw [Nat.pow_mod, ih.1] at eq4
    rw [Nat.pow_mod] at eq3
    have hh := Nat.mod_lt (lucas (2*(2^s))) (by decide : 0 < 3)
    interval_cases t : lucas (2*(2^s)) % 3 <;> norm_num at eq3 eq4 <;> omega

lemma odd_dvd (d t : ℕ) : lucas (2*d) ∣ lucas (2*((2*t+1)*d)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show (2*(t+1)+1)*d = (2*t+1)*d+2*d by ring]
    apply (Nat.dvd_add_iff_left ih).mpr
    rw [shift]
    exact dvd_mul_left _ _

lemma obstruction {M x y : ℕ} (hM : M%4 = 3) (hy : y.Coprime M)
    (dvd : M ∣ 2*x^2+2*y^2) : False := by
  have h2 : IsUnit (2 : ZMod M) := by
    simpa using (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have h : (2 : ZMod M)*x^2+2*y^2 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2*x^2+2*y^2) M).mpr dvd
  have e : (x : ZMod M)^2 = -(y : ZMod M)^2 := by
    apply h2.mul_left_cancel
    linear_combination h
  obtain ⟨z,hz⟩ := ((ZMod.isUnit_iff_coprime y M).mpr hy).exists_right_inv
  have hs : IsSquare (-1 : ZMod M) := by
    refine ⟨x*z, ?_⟩
    rw [← sq, mul_pow, e, neg_mul, ← mul_pow, hz, one_pow]
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hs
  have r (a : ℕ) : a^2%4 = 0 ∨ a^2%4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases a%4 <;> decide
  have := r a
  have := r b
  omega

lemma dyadic_dvd (n : ℕ) (hn : n ≠ 0) :
    ∃ M, M ∣ lucas (2*n) ∧ M%4 = 3 ∧ (2 ∣ n → (3 : ℕ).Coprime M) := by
  obtain ⟨s,t,⟨u,hu⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨r,hs⟩ := dyadic s
  refine ⟨lucas (2*(2^s)), ?_, r, ?_⟩
  · rw [he,hu,mul_comm (2^s) (2*u+1)]; exact odd_dvd _ _
  intro h
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  rcases hs with rfl|hs
  · simp at he; omega
  · omega

lemma index {i j k : ℕ} (eq : k^2+1 = fib i * lucas j) : j = 0 ∨ j%6 = 1 := by
  by_cases zero : j = 0
  · exact Or.inl zero
  right
  have dv : lucas j ∣ k^2+1 := by rw [eq]; exact dvd_mul_left _ _
  have exclude (M : ℕ) (d : M ∣ lucas j) (r : M%4 = 3) : False := by
    apply obstruction (x := k) (y := 1) r (by simp)
    rw [one_pow, ← mul_add]
    exact dvd_mul_of_dvd_right (d.trans dv) _
  by_cases even : 2 ∣ j
  · obtain ⟨u,rfl⟩ := even
    obtain ⟨M,d,r,_⟩ := dyadic_dvd u (by omega)
    exact (exclude M d r).elim
  have per6 (n : ℕ) : lucas (n+6)%4 = lucas n%4 := by
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n a b =>
      change (lucas (n+1+6) + lucas (n+6))%4 = (lucas (n+1) + lucas n)%4
      rw [Nat.add_mod, a, b, ← Nat.add_mod]
  have perL (n : ℕ) : lucas n%4 = lucas (n%6)%4 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 6
      · rw [Nat.mod_eq_of_lt h]
      obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
      rw [per6, ih m (by omega), show (m+6)%6=m%6 by omega]
  rcases (show j%6=1 ∨ j%6=3 ∨ j%6=5 by omega) with a|a|a
  · exact a
  · have v : 4 ∣ lucas j := Nat.dvd_of_mod_eq_zero (by rw [perL j,a]; decide)
    have z := Nat.mod_eq_zero_of_dvd (v.trans dv)
    rw [Nat.add_mod,Nat.pow_mod] at z
    have := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases k%4 <;> norm_num at z
  · exact (exclude _ (dvd_refl _) (by rw [perL j,a]; decide)).elim

-- Binary Jacobi evaluation and periodic certificates.
def js : ℕ → ℕ → ℕ → ℤ
  | 0,_,_ => 0
  | s+1,a,b =>
    if a = 0 then (if b = 1 then 1 else 0)
    else if a = 1 then 1
    else if a%2 = 0 then
      let r := js s (a/2) b
      if b%8 = 3 ∨ b%8 = 5 then -r else r
    else
      let r := js s (b%a) a
      if a%4 = 3 ∧ b%4 = 3 then -r else r

lemma js_ok (s a b : ℕ) (hb : b%2 = 1) (nz : js s a b ≠ 0) :
    js s a b = jacobiSym a b := by
  induction s generalizing a b with
  | zero => exact (nz rfl).elim
  | succ s ih =>
    rw [js] at nz ⊢
    split
    · rename_i h
      subst a
      split
      · rename_i h; subst b; simp
      · simp_all
    · rename_i h0
      rw [if_neg h0] at nz
      split
      · rename_i h; subst a; simp
      · rename_i h1
        rw [if_neg h1] at nz
        split
        · rename_i h
          rw [if_pos h] at nz
          have e : js s (a/2) b ≠ 0 := by intro hz; simp [hz] at nz
          dsimp only
          rw [ih _ _ hb e, ← jacobiSym.even_odd (a := (a:ℤ)) (by omega) hb]
          have hh : ((a/2 : ℕ) : ℤ) = (a:ℤ)/2 := by omega
          rw [hh]
        · rename_i h
          rw [if_neg h] at nz
          have e : js s (b%a) a ≠ 0 := by intro hz; simp [hz] at nz
          have ha : a%2 = 1 := by omega
          dsimp only
          rw [ih _ _ ha e, ← jacobiSym.quadratic_reciprocity_if ha hb,
            Int.natCast_emod, ← jacobiSym.mod_left]
def jtest (a : ℤ) (b : ℕ) : ℤ := js 80 (a%b).toNat b
lemma jtest_ok (a : ℤ) (b : ℕ) (hb : b%2 = 1) (nz : jtest a b ≠ 0) :
    jtest a b = jacobiSym a b := by
  unfold jtest at *
  rw [js_ok _ _ _ hb nz, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← jacobiSym.mod_left]

lemma jcongr (a : ℤ) (b c : ℕ) (hb : b%2 = 1) (hc : c%2 = 1)
    (e : b ≡ c [MOD 4*a.natAbs]) : jacobiSym a b = jacobiSym a c := by
  rw [jacobiSym.mod_right a (Nat.odd_iff.mpr hb), jacobiSym.mod_right a (Nat.odd_iff.mpr hc),
      show b%(4*a.natAbs) = c%(4*a.natAbs) from e]
def scan {α : Type} (step : α → α) (test : α → Bool) : ℕ → α → Bool
  | 0,_ => true
  | n+1,x => test x && scan step test n (step x)
def adv {α : Type} (step : α → α) : ℕ → α → α
  | 0,x => x
  | n+1,x => adv step n (step x)
def cert {α : Type} [DecidableEq α] (step : α → α) (test : α → Bool)
    (st : α) (a b : ℕ) : Bool :=
  0 < b && decide (adv step (a+b) st = adv step a st) && scan step test (a+b) st
lemma cert_spec {α : Type} [DecidableEq α] {step : α → α} {test : α → Bool}
    {a b : ℕ} (S : ℕ → α) (hs : ∀ n, S (n+1) = step (S n))
    (ok : cert step test (S 0) a b = true) (n : ℕ) : test (S n) = true := by
  have run (d r : ℕ) : adv step d (S r) = S (r+d) := by
    induction d generalizing r with
    | zero => rfl
    | succ d ih =>
      rw [adv, ← hs, ih, show r+1+d=r+(d+1) by omega]
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, run, Nat.zero_add] at ok
  obtain ⟨⟨hb,loop⟩,verified⟩ := ok
  have good (d r t : ℕ) (h : scan step test d (S r) = true)
      (lt : t < d) : test (S (r+t)) = true := by
    induction d generalizing r t with
    | zero => omega
    | succ d ih =>
      simp only [scan,Bool.and_eq_true,← hs] at h
      cases t with
      | zero => exact h.1
      | succ t =>
        rw [show r+(t+1)=r+1+t by omega]
        exact ih _ _ h.2 (by omega)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < a+b
    · simpa using good (a+b) 0 n verified h
    have e := congrArg (adv step (n-(a+b))) loop
    rw [run,run,show a+b+(n-(a+b))=n by omega] at e
    rw [e]
    apply ih
    omega

-- Constant obstructions for the two possible parities of the offsets.
def multiples : List ℕ := [1,3,5,7,9,15,21,35,45,63,105,315]
lemma mult_ok (m : ℕ) (hm : m ∈ multiples) :
    m ∣ 315 ∧ m ≤ 315 ∧ 0 < m := by
  have e : ∀ x ∈ multiples, x ∣ 315 ∧ x ≤ 315 ∧ 0 < x := by decide +kernel
  exact e m hm

def lc (n : ℕ) : ℕ :=
  let (a,b) := fp 14 n
  2*b-a
lemma lc_ok (n : ℕ) (h : n < 16384) : lc n = lucas n := by
  unfold lc
  rw [fp_ok 14 n h]
  dsimp only
  rw [← lucas_fib, Nat.add_sub_cancel]

def nextL (M a : ℕ) := (a*a+M-2)%M
lemma nextL_ok {M n : ℕ} (hm : 2 ≤ M) (hn : 2 ∣ n) :
    lucas (2*n)%M = nextL M (lucas n%M) := by
  obtain ⟨d,rfl⟩ := hn
  have e := doubleV d
  have a := congrArg (· % M) (show lucas (2*(2*d)) + M =
      lucas (2*d)*lucas (2*d)+(M-2) by rw [← sq, ← e];omega)
  rw [Nat.add_mod_right, Nat.add_mod, Nat.mul_mod, ← Nat.add_mod_mod, Nat.add_mod] at a
  unfold nextL
  rw [show lucas (2*d)%M*(lucas (2*d)%M)+M-2 =
    lucas (2*d)%M*(lucas (2*d)%M)+(M-2) by omega]
  rw [Nat.add_mod]
  simpa only [Nat.mod_mod] using a

def testL (q : ℤ) (x : ℕ) : Bool :=
  (x%2 == 1 && jtest q x == -1) || (x%4 == 2 && jtest q (x/2) == -1)
lemma testL_ok {q : ℤ} {v : ℕ} (h : testL q (v%(16*q.natAbs)) = true) :
    ∃ p : ℕ, p ∣ v ∧ p%2=1 ∧ jacobiSym q p = -1 := by
  have mod4 : v%(16*q.natAbs)%4 = v%4 :=
    Nat.mod_mod_of_dvd _ (by exact ⟨4*q.natAbs,by ring⟩)
  have mod2 : v%(16*q.natAbs)%2 = v%2 :=
    Nat.mod_mod_of_dvd _ (by exact ⟨8*q.natAbs,by ring⟩)
  simp only [testL, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · refine ⟨v,dvd_refl _, by omega, ?_⟩
    rw [jcongr q v (v%(16*q.natAbs)) (by omega) h1 ?_, ← jtest_ok _ _ h1 (by omega)]
    · exact h2
    · exact (Nat.mod_mod_of_dvd _ (show 4*q.natAbs ∣ 16*q.natAbs from
        ⟨4,by ring⟩)).symm
  · have hh : v%(16*q.natAbs)/2%2=1 := by omega
    refine ⟨v/2,⟨2,by omega⟩, by omega, ?_⟩
    rw [jcongr q (v/2) (v%(16*q.natAbs)/2) (by omega) hh ?_,
        ← jtest_ok _ _ hh (by omega)]
    · exact h2
    · rw [show 16*q.natAbs = 2*(8*q.natAbs) by ring, Nat.mod_mul_right_div_self]
      exact (Nat.mod_mod_of_dvd _ (show 4*q.natAbs ∣ 8*q.natAbs from
        ⟨2,by ring⟩)).symm

def cStart (q : ℤ) (r : ℕ) :=
  multiples.map fun m => lc (m*r) % (16*q.natAbs)
def cCert (q : ℤ) (r a b : ℕ) : Bool :=
  cert (List.map (nextL (16*q.natAbs))) (List.any · (testL q)) (cStart q r) a b

def Denies (q : ℤ) (r : ℕ) : Prop :=
  ∀ t : ℕ, ∃ m p : ℕ, m ∣ 315 ∧ p ∣ lucas (m*r*2^t) ∧ p%2 = 1 ∧ jacobiSym q p = -1
lemma constant_spec {q : ℤ} {r a b : ℕ} (hn : q ≠ 0) (hr : 2 ∣ r) (hR : r ≤ 32)
    (h : cCert q r a b = true) : Denies q r := by
  let C (t : ℕ) := multiples.map fun m => lucas (m*r*2^t)%(16*q.natAbs)
  have init : C 0 = cStart q r := by
    apply List.map_congr_left
    intro m hm
    have e := (mult_ok m hm).2.1
    have hmr : m*r ≤ 315*32 := Nat.mul_le_mul e hR
    simp only [pow_zero, mul_one, lc_ok (m*r) (by omega)]
  have transition (n : ℕ) : C (n+1) = (C n).map (nextL (16*q.natAbs)) := by
    unfold C
    rw [List.map_map]
    apply List.map_congr_left
    intro m _
    simp only [Function.comp_apply]
    rw [show m*r*2^(n+1) = 2*(m*r*2^n) by ring, nextL_ok (by omega)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _)]
  unfold cCert at h
  rw [← init] at h
  intro t
  obtain ⟨x,hx,hX⟩ := List.any_eq_true.mp (cert_spec C transition h t)
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
  obtain ⟨p,hp,hp1,hp2⟩ := testL_ok hX
  exact ⟨m,p,(mult_ok m hm).1,hp,hp1,hp2⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg17691_16 : Denies (-17691) 16 :=
  constant_spec (a:=0) (b:=491) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg146_16 : Denies (-146) 16 :=
  constant_spec (a:=0) (b:=18) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg11_16 : Denies (-11) 16 :=
  constant_spec (a:=0) (b:=2) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg27_16 : Denies (-27) 16 :=
  constant_spec (a:=0) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg6_16 : Denies (-6) 16 :=
  constant_spec (a:=0) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg3_16 : Denies (-3) 16 :=
  constant_spec (a:=0) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg2_16 : Denies (-2) 16 :=
  constant_spec (a:=0) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg17733_32 : Denies (-17733) 32 :=
  constant_spec (a:=0) (b:=7) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg144_32 : Denies (-144) 32 :=
  constant_spec (a:=2) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg12_32 : Denies (-12) 32 :=
  constant_spec (a:=0) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg4_32 : Denies (-4) 32 :=
  constant_spec (a:=0) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma neg2_32 : Denies (-2) 32 :=
  constant_spec (a:=0) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma pos10_32 : Denies (10) 32 :=
  constant_spec (a:=0) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma pos142_32 : Denies (142) 32 :=
  constant_spec (a:=0) (b:=12) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma pos17731_32 : Denies (17731) 32 :=
  constant_spec (a:=0) (b:=18) (by decide) (by decide) (by decide) (by decide +kernel)

lemma cass (n : ℕ) : (n%2 = 0 ∧ fib (n+1)^2 = fib n*fib (n+2)+1) ∨
    (n%2 = 1 ∧ fib n*fib (n+2) = fib (n+1)^2+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a := fib_add_two (n := n)
    have b := fib_add_two (n := n+1)
    rcases ih with ⟨r,e⟩ | ⟨r,e⟩
    · right; refine ⟨by omega, ?_⟩; rw [b]; rw [a] at e ⊢; nlinarith
    · left; refine ⟨by omega, ?_⟩; rw [b]; rw [a] at e ⊢; nlinarith

-- Signed indices permit the reflection of odd Fibonacci indices.
def V (j : ℤ) : ℤ := 2*Int.fib (j+1)-Int.fib j
lemma jf (j : ℤ) : Int.fib (j-1) = Int.fib (j+1) - Int.fib j := by
  have h := Int.fib_add_two (j-1)
  rw [show j-1+2=j+1 by omega,show j-1+1=j by omega] at h
  omega
lemma fsum (i j : ℤ) :
    2 * Int.fib (i+j) = Int.fib i * V j + V i * Int.fib j := by
  rw [Int.fib_add,jf]
  unfold V
  ring
lemma fpm (i j : ℤ) :
    Int.fib (i+j) + (if Even j then Int.fib (i-j) else -Int.fib (i-j)) =
      Int.fib i * V j := by
  rw [sub_eq_add_neg, Int.fib_add i j, Int.fib_add i (-j), Int.fib_neg,
      show -j+1=-(j-1) by omega, Int.fib_neg, jf j]
  unfold V
  by_cases hj : Even j
  · have hh : ¬Even (j-1) := by rw [Int.even_iff] at *;omega
    rw [if_pos hj,if_neg hh,if_pos hj]
    ring
  · have hh : Even (j-1) := by rw [Int.even_iff] at *;omega
    rw [if_neg hj,if_pos hh,if_neg hj]
    ring

def ff (p : ℕ) (i : ℤ) : ZMod p := (Int.fib i : ZMod p)
def vv (p : ℕ) (i : ℤ) : ZMod p := (V i : ZMod p)
lemma shiftF (p : ℕ) (w n : ℤ) (he : Even n) (h : vv p n = 0) :
    ff p (w+2*n) = -ff p w := by
  have e := fpm (w+n) n
  rw [if_pos he,add_sub_cancel_right,show w+n+n=w+2*n by ring] at e
  apply eq_neg_of_add_eq_zero_left
  unfold ff
  unfold vv at h
  rw [← Int.cast_add,e,Int.cast_mul,h,mul_zero]
lemma manyF (p : ℕ) (w n t : ℤ) (he : Even n) (h : vv p n = 0) :
    ff p (w+2*n*t) = if t%2=0 then ff p w else -ff p w := by
  induction t using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show w+2*n*(↑k+1)=w+2*n*↑k+2*n by ring,shiftF p _ _ he h,ih]
    split <;> split <;> first | omega | rfl | simp
  | pred k ih =>
    have a := shiftF p (w+2*n*(-(k:ℤ)-1)) n he h
    rw [show w+2*n*(-(k:ℤ)-1)+2*n=w+2*n*(-(k:ℤ)) by ring,ih] at a
    rw [show ff p (w+2*n*(-(k:ℤ)-1)) = -(if (-(k:ℤ))%2=0 then ff p w else -ff p w) by rw [a,neg_neg]]
    split <;> split <;> first | omega | rfl | simp
lemma manyV (p : ℕ) (w n t : ℤ) (he : Even n) (h : vv p n = 0) :
    vv p (w+2*n*t) = if t%2=0 then vv p w else -vv p w := by
  have e (x : ℤ) : vv p x = 2 * ff p (x+1) - ff p x := by
    simp [vv,V,ff]
  rw [e,show w+2*n*t+1=w+1+2*n*t by ring,manyF p _ _ _ he h,manyF p _ _ _ he h,e w]
  split <;> ring

-- Transfer a Jacobi symbol from a moving linear form to a bounded numerator.
lemma char_eq {n : ℕ} {a b : ℤ} (h : (a : ZMod n) = (b : ZMod n)) :
    jacobiSym a n = jacobiSym b n :=
  jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' a b n).mp h)
lemma transfer {W P : ℕ} {X Y d c e p q : ℤ}
    (hw : Odd W) (bez : p*c+q*e=1) (norm : d^2*(X^2-5*Y^2)=4)
    (pell : 2*(P:ℤ)=d*(X^2+5*Y^2)) (zero : (W:ℤ) ∣ c*X+e*Y) :
    jacobiSym P W = jacobiSym (2*d*(5*c^2+e^2)) W := by
  let h := p*Y-q*X
  have z : (↑(c*X+e*Y) : ZMod W) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zero
  have x : (X : ZMod W) = ↑(-e*h) := by
    have a : X = -e*h + p*(c*X+e*Y) := by unfold h;linear_combination -X*bez
    calc
      _ = ↑(-e*h + p*(c*X+e*Y)) := congrArg (Int.cast (R:=ZMod W)) a
      _ = _ := by rw [Int.cast_add,Int.cast_mul p,z,mul_zero,add_zero]
  have y : (Y : ZMod W) = ↑(c*h) := by
    have a : Y = c*h + q*(c*X+e*Y) := by unfold h;linear_combination -Y*bez
    calc
      _ = ↑(c*h + q*(c*X+e*Y)) := congrArg (Int.cast (R:=ZMod W)) a
      _ = _ := by rw [Int.cast_add,Int.cast_mul q,z,mul_zero,add_zero]
  have one : jacobiSym 4 W = jacobiSym (d^2*(e^2-5*c^2)*h^2) W := by
    apply char_eq
    rw [← norm]
    push_cast
    rw [x,y]
    push_cast
    ring
  have two : jacobiSym (4*(P:ℤ)) W = jacobiSym (2*d*(5*c^2+e^2)*h^2) W := by
    apply char_eq
    rw [show 4*(P:ℤ)=2*(d*(X^2+5*Y^2)) by linarith]
    push_cast
    rw [x,y]
    push_cast
    ring
  rw [jacobiSym.at_four hw, jacobiSym.mul_left, jacobiSym.pow_left] at one
  rw [jacobiSym.mul_left, jacobiSym.at_four hw, one_mul, jacobiSym.mul_left,
      jacobiSym.pow_left] at two
  have hsq : jacobiSym h W ^ 2 = 1 := by
    rcases jacobiSym.trichotomy h W with a|a|a <;> rw [a] at one ⊢ <;> norm_num at *
  rwa [hsq,mul_one] at two
def smallJ (q : ℤ) (w : ℕ) (M : ℕ) : ℤ :=
  if w%2=1 ∧ M%(4*q.natAbs)=0 then jtest q w else 0

lemma smallJ_ok {q : ℤ} {w M v : ℕ} (hv : v ≡ w [MOD M])
    (nz : smallJ q w M ≠ 0) : smallJ q w M = jacobiSym q v := by
  unfold smallJ at *
  split <;> rename_i h
  · rw [if_pos h] at nz
    obtain ⟨ho,hM⟩ := h
    have d := Nat.dvd_of_mod_eq_zero hM
    have odd : v%2=1 := Eq.trans (hv.of_dvd (show 2 ∣ M from
      dvd_trans (by exact ⟨2*q.natAbs,by ring⟩) d) : v%2=w%2) ho
    rw [jtest_ok _ _ ho nz,jcongr q v w odd ho (hv.of_dvd d)]
  · simp [h] at nz

def low (x : ℕ) := if x%2=1 then 1 else if x%4=2 then 2 else if x%8=4 then 4 else 8
def rchar (P x M : ℕ) (D : ℤ) : ℤ :=
  let t := low x
  let w := x / t
  if x%t=0 ∧ M%(4*t)=0 ∧ M%4=0 ∧ w%2=1 then
    smallJ t P M * (if w%4=3 ∧ P%4=3 then -smallJ D w (M/t) else smallJ D w (M/t))
  else 0

lemma div_congr {a b M t : ℕ} (h : a ≡ b [MOD M]) (hd : t ∣ M) :
    a/t ≡ b/t [MOD M/t] := by
  obtain ⟨w,rfl⟩ := hd
  by_cases z : t = 0
  · subst t; simp [Nat.ModEq]
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < t)]
  change a/t%w=b/t%w
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  exact congrArg (· / t) (show a%(t*w)=b%(t*w) from h)

lemma rchar_ok {W P M x p : ℕ} {D : ℤ}
    (hP : P ≡ p [MOD M]) (ho : P%2=1) (hx : W ≡ x [MOD M])
    (transferW : ∀ w : ℕ, Odd w → w ∣ W → jacobiSym P w = jacobiSym D w)
    (nz : rchar p x M D ≠ 0) : rchar p x M D = jacobiSym W P := by
  let t := low x
  have tp : 0 < t := by unfold t low; split_ifs <;> decide
  unfold rchar at *
  dsimp only at nz ⊢
  split <;> rename_i h
  · rw [if_pos h] at nz
    obtain ⟨ht,hd,h4,ow⟩ := h
    have d : 4*t ∣ M := Nat.dvd_of_mod_eq_zero hd
    have dt : t ∣ M := (dvd_mul_left t 4).trans d
    have e : t ∣ W := Nat.dvd_of_mod_eq_zero (Eq.trans (hx.of_dvd dt : W%t = x%t) ht)
    have v := div_congr hx dt
    have d4 : 4 ∣ M/t := by
      obtain ⟨a,ha⟩ := d
      refine ⟨a,?_⟩
      rw [ha,show 4*t*a=t*(4*a) by ring,Nat.mul_div_cancel_left _ tp]
    have hv : W/t%4=x/t%4 := v.of_dvd d4
    have op : W/t%2=1 := Eq.trans (v.of_dvd ((by decide : 2 ∣ 4).trans d4) : W/t%2=x/t%2) ow
    have ep : P%4=p%4 := hP.of_dvd (Nat.dvd_of_mod_eq_zero h4)
    have nj : smallJ D (x/t) (M/t) ≠ 0 := by
      intro eq
      change smallJ D (x/low x) (M/low x) = 0 at eq
      simp [eq] at nz
    have n2 := left_ne_zero_of_mul nz
    have goal := transferW (W/t) (Nat.odd_iff.mpr op) (Nat.div_dvd_of_dvd e)
    have q := jacobiSym.quadratic_reciprocity_if op ho
    rw [goal,hv,ep] at q
    have eq : jacobiSym (W:ℤ) P = jacobiSym (t:ℤ) P * jacobiSym ((W/t:ℕ):ℤ) P := by
      rw [← jacobiSym.mul_left,← Nat.cast_mul,Nat.mul_div_cancel' e]
    rw [eq, ← q, smallJ_ok hP n2,smallJ_ok v nj]
  · simp [h] at nz

def JM : ℕ := 1595677440
def linEval (d : ℕ) (c e : ℤ) (x y p : ℕ) :=
  rchar p (((c*x+e*y) % (JM:ℤ)).toNat) JM (2*d*(5*c^2+e^2))

lemma linEval_ok {X Y P d x y p : ℕ} {c e u v : ℤ}
    (norm : (d:ℤ)^2*((X:ℤ)^2-5*(Y:ℤ)^2)=4)
    (pell : 2*(P:ℤ)=(d:ℤ)*((X:ℤ)^2+5*(Y:ℤ)^2))
    (bounds : 2*Y < X ∧ 2*X < 5*Y) (odd : P%2 = 1)
    (hx : X ≡ x [MOD JM]) (hy : Y ≡ y [MOD JM]) (hp : P ≡ p [MOD JM])
    (bez : u*c+v*e=1) (pos : 0 < 2*c+e ∧ 0 < 5*c+2*e)
    (nz : linEval d c e x y p ≠ 0) :
    linEval d c e x y p = jacobiSym (c*X+e*Y) P := by
  have h₁ : (0:ℤ) < X-2*(Y:ℤ) := by omega
  have h₂ : (0:ℤ) < 5*(Y:ℤ)-2*(X:ℤ) := by omega
  have hz : 0 ≤ c*X+e*Y := by
    nlinarith only [mul_pos pos.2 h₁,mul_pos pos.1 h₂]
  let W := (c*X+e*Y).toNat
  have hw : (W:ℤ)=c*X+e*Y := Int.toNat_of_nonneg hz
  have he : W ≡ ((c*x+e*y)%(JM:ℤ)).toNat [MOD JM] := by
    apply Int.natCast_modEq_iff.mp
    rw [hw, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (JM:ℤ) ≠ 0))]
    have h := ((Int.natCast_modEq_iff.mpr hx).mul_left c).add
      ((Int.natCast_modEq_iff.mpr hy).mul_left e)
    unfold Int.ModEq at *
    rwa [Int.emod_emod]
  rw [← hw]
  apply rchar_ok hp odd he _ nz
  intro w ow dw
  have dvd : (w:ℤ) ∣ c*X+e*Y := by rw [← hw]; exact_mod_cast dw
  exact transfer ow bez norm pell dvd

abbrev Coef := ℤ × ℤ × ℤ × ℤ × ℤ
def coeffs : List Coef :=
  [(-1,4,3,1,-1),(-1,4,-3,1,1),(-1,3,1,0,1),(-1,3,-1,0,-1),
   (-1,2,7,-3,1),(-2,1,1,0,1),(-2,1,-1,0,-1),(1,-2,7,3,1),
   (-7,0,1,0,1),(-2,0,1,0,1),(2,0,1,0,1),(7,0,1,0,1),
   (1,1,-1,0,-1),(1,1,1,0,1),(1,2,-3,-1,-1),(1,2,3,-1,1)]
def charBad (d x y p : ℕ) (a b : ℤ) : Bool :=
  coeffs.any fun (g,c,e,u,v) =>
    g*c == a && g*e == b && u*c+v*e == 1 && 0 < 2*c+e && 0 < 5*c+2*e &&
    smallJ g p JM * linEval d 1 0 x y p * linEval d c e x y p == -1
lemma charBad_ok {X Y P d x y p : ℕ} {a b : ℤ}
    (norm : (d:ℤ)^2*((X:ℤ)^2-5*(Y:ℤ)^2)=4)
    (pell : 2*(P:ℤ)=(d:ℤ)*((X:ℤ)^2+5*(Y:ℤ)^2))
    (bounds : 2*Y < X ∧ 2*X < 5*Y) (odd : P%2 = 1)
    (hx : X ≡ x [MOD JM]) (hy : Y ≡ y [MOD JM]) (hp : P ≡ p [MOD JM])
    (bad : charBad d x y p a b = true) :
    jacobiSym ((X:ℤ)*(a*X+b*Y)) P = -1 := by
  obtain ⟨⟨g,c,e,u,v⟩,_,h⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,bez⟩,p₁⟩,p₂⟩,h⟩ := h
  have nz : smallJ g p JM * linEval d 1 0 x y p * linEval d c e x y p ≠ 0 := by omega
  have ng := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have nx := right_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have ny := right_ne_zero_of_mul nz
  rw [smallJ_ok hp ng, linEval_ok norm pell bounds odd hx hy hp
      (u:=1) (v:=0) (by decide) (by decide) nx,
      linEval_ok norm pell bounds odd hx hy hp bez ⟨p₁,p₂⟩ ny,
      ← jacobiSym.mul_left, ← jacobiSym.mul_left] at h
  convert h using 2
  ring

-- The exceptional cases use the doubled Lucas index and five multipliers.
abbrev Cell := ℕ × ℕ × ℕ
def slots : List ℕ := [1,5,7,35,3]
def tile (w : ℕ) (k : ℤ) : ℤ × ℤ :=
  if k%8 = 0 then (Nat.fib w,0)
  else if k%8 = 2 then (0,lucas w)
  else if k%8 = 4 then (-(Nat.fib w:ℤ),0)
  else (0,-(lucas w:ℤ))
def parts (i m : ℕ) (u v : ℤ) : ℤ × ℤ :=
  let r : ℤ := (315/m : ℕ)
  let f := tile (i+1) (r*(u+v))
  let g := tile (i-1) (r*(u-v))
  (f.1-g.1-1, f.2-g.2)
def linStart : List Cell :=
  slots.map fun m => (m,lc (m*32)%(2*JM),(fp 14 (m*32)).1%(2*JM))
def linStep (z : Cell) : Cell :=
  (z.1,nextL (2*JM) z.2.1,z.2.1*z.2.2%(2*JM))
def spot (i : ℕ) (u v : ℤ) (z : Cell) : Bool :=
  let (m,A,B) := z
  let d := if A%2=0 then 2 else 1
  let p := nextL (2*JM) A / d
  let (a,b) := parts i m u v
  B%d==0 && p%2==1 && charBad d (A/d) (B/d) p a b
def linCert (i : ℕ) (u v : ℤ) : Bool :=
  cert (List.map linStep) (List.any · (spot i u v)) linStart 3 60

lemma slot_ok (m : ℕ) (hm : m ∈ slots) : m ∣ 315 ∧ 0 < m ∧ m ≤ 35 := by
  have h : ∀ m ∈ slots, m ∣ 315 ∧ 0 < m ∧ m ≤ 35 := by decide +kernel
  exact h m hm
lemma doubleF (n : ℕ) : fib (2*n) = lucas n * fib n := by
  rw [fib_two_mul, ← lucas_fib, Nat.add_sub_cancel, mul_comm]
def cell (n m : ℕ) : Cell := (m,lucas n%(2*JM),fib n%(2*JM))
lemma hits {i t : ℕ} {u v : ℤ} (h : linCert i u v = true) :
    ∃ m ∈ slots, spot i u v (cell (m*32*2^t) m) = true := by
  let C (t : ℕ) := slots.map fun m => cell (m*32*2^t) m
  have init : C 0 = linStart := by
    apply List.map_congr_left
    intro m hm
    have e := (slot_ok m hm).2.2
    simp only [pow_zero, mul_one, cell, lc_ok (m*32) (by omega),
      fp_ok 14 (m*32) (by norm_num;omega)]
  have step (n : ℕ) : C (n+1) = (C n).map linStep := by
    unfold C
    rw [List.map_map]
    apply List.map_congr_left
    intro m _
    simp only [Function.comp_apply,cell,linStep]
    rw [show m*32*2^(n+1)=2*(m*32*2^n) by ring,
      nextL_ok (by decide) (by exact ⟨m*16*2^n,by ring⟩), doubleF,
      Nat.mul_mod (lucas _) (fib _) (2*JM)]
  unfold linCert at h
  rw [← init] at h
  simpa only [C,List.any_map,List.any_eq_true,Function.comp_apply] using cert_spec C step h t
lemma dmod (a d : ℕ) (hd : d=1 ∨ d=2) : a/d ≡ (a%(2*JM))/d [MOD JM] := by
  rcases hd with rfl|rfl
  · simp only [Nat.div_one,Nat.ModEq,Nat.mod_mod_of_dvd _ (show JM ∣ 2*JM by simp)]
  · rw [Nat.mod_mul_right_div_self]
    exact (Nat.mod_mod _ _).symm
lemma even_norm {n : ℕ} (hn : 2 ∣ n) : lucas n ^ 2 = 5 * fib n ^ 2 + 4 := by
  have l := lucas_fib n
  have m := congrArg (· ^ 2) l
  have a := congrArg (· * fib n) l
  rcases cass n with ⟨_,h⟩|⟨_,h⟩
  · rw [fib_add_two] at h; nlinarith
  · omega
lemma unpack {n m i : ℕ} {u v : ℤ} (hn : 2 ∣ n) (hl : 4 ≤ n)
    (h : spot i u v (cell n m) = true) :
    ∃ d X Y P : ℕ, (d=1 ∨ d=2) ∧ lucas n=d*X ∧ fib n=d*Y ∧
      lucas (2*n)=d*P ∧ P%2=1 ∧
      jacobiSym ((X:ℤ)*((parts i m u v).1*X+(parts i m u v).2*Y)) P = -1 := by
  let d := if lucas n%(2*JM)%2=0 then 2 else 1
  have hd : d=1 ∨ d=2 := by unfold d; split <;> simp
  let X := lucas n/d
  let Y := fib n/d
  let P := lucas (2*n)/d
  simp only [spot,cell,Bool.and_eq_true,beq_iff_eq, ← nextL_ok (M:=2*JM) (by decide) hn] at h
  change (fib n%(2*JM)%d=0 ∧ lucas (2*n)%(2*JM)/d%2=1) ∧
    charBad d (lucas n%(2*JM)/d) (fib n%(2*JM)/d) (lucas (2*n)%(2*JM)/d)
      (parts i m u v).1 (parts i m u v).2 = true at h
  have ev : lucas (2*n) + 2 = lucas n ^ 2 := by
    obtain ⟨w,hw⟩ := hn
    rw [hw]; exact doubleV w
  have da : lucas n=d*X := by
    unfold X d
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 2*JM by simp)]
    split <;> omega
  have db : fib n=d*Y := by
    have hb := h.1.1
    rw [Nat.mod_mod_of_dvd _ (show d ∣ 2*JM by rcases hd with e|e <;> simp [e])] at hb
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)).symm
  have dp : lucas (2*n)=d*P := by
    unfold P
    rcases hd with h1|h1
    · simp [h1]
    · rw [h1] at da ⊢
      rw [da, mul_pow] at ev
      omega
  have hp := dmod (lucas (2*n)) d hd
  have odd : P%2=1 := Eq.trans (hp.of_dvd (show 2 ∣ JM by decide)) h.1.2
  refine ⟨d,X,Y,P,hd,da,db,dp,odd,charBad_ok ?_ ?_ ?_ odd
    (dmod _ _ hd) (dmod _ _ hd) hp h.2⟩
  all_goals
    have norm := even_norm hn
    have lowB : 3 ≤ fib n := Nat.fib_mono hl
  · rw [da,db] at norm
    have e : ((d:ℤ)*X)^2=5*((d:ℤ)*Y)^2+4 := by exact_mod_cast norm
    linear_combination e
  · rw [dp,da] at ev
    rw [da,db] at norm
    have e : ((d:ℤ)*X)^2=5*((d:ℤ)*Y)^2+4 := by exact_mod_cast norm
    have f : (d:ℤ)*P+2=((d:ℤ)*X)^2 := by exact_mod_cast ev
    apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega)
    linear_combination 2*f+e
  · have a : 2*fib n < lucas n := by nlinarith
    have b : 2*lucas n < 5*fib n := by nlinarith
    rcases hd with e|e <;> rw [e] at da db <;> omega

lemma vnat (n : ℕ) : V n = lucas n := by
  unfold V
  rw [← Nat.cast_add_one, Int.fib_natCast, Int.fib_natCast]
  have h := lucas_fib n
  omega
lemma fnat (p n : ℕ) : ff p n = fib n := by simp [ff,Int.fib_natCast]
lemma vmod (p n : ℕ) : vv p n = lucas n := by simp [vv,vnat]
lemma vzero {p n : ℕ} (h : p ∣ lucas n) : vv p n = 0 := by
  rw [vmod]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h

-- A half shift interchanges Fibonacci and Lucas coefficients after scaling.
lemma twoF {n d X Y P : ℕ} (hn : 2 ∣ n) (hd : d=1 ∨ d=2)
    (ha : lucas n=d*X) (hb : fib n=d*Y) (hp : lucas (2*n)=d*P) (odd : P%2=1)
    (w : ℕ) : ff P (w+2*(n:ℤ))*X = vv P w*Y := by
  have unit : IsUnit (2 : ZMod P) := by
    simpa using (ZMod.isUnit_iff_coprime 2 P).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have ud : IsUnit (d : ZMod P) := by rcases hd with rfl|rfl <;> simp [unit]
  have h : vv P (2*(n:ℤ)) = 0 := by
    rw [← Nat.cast_ofNat (n:=2), ← Nat.cast_mul]
    exact vzero (by rw [hp];simp)
  have e : (lucas n : ZMod P)^2 = 2 := by
    have eq : lucas (2*n) + 2 = lucas n ^ 2 := by
      obtain ⟨r,hr⟩ := hn
      rw [hr];exact doubleV r
    rw [← Nat.cast_pow, ← eq,hp]; simp
  have f : ff P (2*(n:ℤ)) = (lucas n : ZMod P)*fib n := by
    rw [show 2*(n:ℤ) = ((2*n:ℕ):ℤ) by push_cast;ring,fnat,doubleF,Nat.cast_mul]
  have eq : 2*ff P (w+2*(n:ℤ)) = ff P w*vv P (2*n)+vv P w*ff P (2*n) := by
    unfold vv ff
    have hh := congrArg (fun z : ℤ => (z : ZMod P)) (fsum w (2*(n:ℤ)))
    simpa only [Int.cast_mul,Int.cast_ofNat,Int.cast_add] using hh
  rw [h,f,mul_zero,zero_add,hb,Nat.cast_mul] at eq
  have ax : (d : ZMod P)*X = lucas n := by rw [ha,Nat.cast_mul]
  apply unit.mul_left_cancel
  apply ud.mul_left_cancel
  calc
    _ = 2*ff P (w+2*(n:ℤ))*((d:ZMod P)*X) := by ring
    _ = vv P w*d*Y*(lucas n:ZMod P)^2 := by rw [eq,ax];ring
    _ = _ := by rw [e];ring
lemma tile_ok {n d X Y P : ℕ} (hn : 2 ∣ n) (hd : d=1 ∨ d=2)
    (ha : lucas n=d*X) (hb : fib n=d*Y) (hp : lucas (2*n)=d*P) (odd : P%2=1)
    (w : ℕ) (k : ℤ) (hk : k%2=0) :
    ff P (w+(n:ℤ)*k)*X = ((tile w k).1 : ZMod P)*X + ((tile w k).2 : ZMod P)*Y := by
  have h : vv P (2*(n:ℤ)) = 0 := by
    rw [show 2*(n:ℤ) = ((2*n:ℕ):ℤ) by push_cast;ring]
    exact vzero (by rw [hp];simp)
  have he : Even (2*(n:ℤ)) := even_two_mul _
  have b := twoF hn hd ha hb hp odd w
  rcases show k%8=0 ∨ k%8=2 ∨ k%8=4 ∨ k%8=6 by omega with r|r|r|r
  · rw [show (w:ℤ)+n*k=w+2*(2*(n:ℤ))*(k/4)  by
          have hk1 : k=4*(k/4) := by omega
          linear_combination (n:ℤ) * hk1,
        manyF _ _ _ _ he h,if_pos (by omega)]
    simp [tile,r,fnat]
  · rw [show (w:ℤ)+n*k=w+2*(n:ℤ)+2*(2*(n:ℤ))*(k/4)  by
          have hk1 : k=2+4*(k/4) := by omega
          linear_combination (n:ℤ) * hk1,
        manyF _ _ _ _ he h,if_pos (by omega),b]
    simp [tile,r,vmod]
  · rw [show (w:ℤ)+n*k=w+2*(2*(n:ℤ))*(k/4)  by
          have hk1 : k=4*(k/4) := by omega
          linear_combination (n:ℤ) * hk1,
        manyF _ _ _ _ he h,if_neg (by omega)]
    simp [tile,r,fnat]
  · rw [show (w:ℤ)+n*k=w+2*(n:ℤ)+2*(2*(n:ℤ))*(k/4)  by
          have hk1 : k=2+4*(k/4) := by omega
          linear_combination (n:ℤ) * hk1,
        manyF _ _ _ _ he h,if_neg (by omega),neg_mul,b]
    simp [tile,r,vmod]

def D (t : ℕ) : ℤ := 315*32*2^t
lemma dfac {m : ℕ} (hm : m ∣ 315) (t : ℕ) :
    D t = ((m*32*2^t:ℕ):ℤ)*((315/m:ℕ):ℤ) := by
  have e : (m:ℤ)*((315/m:ℕ):ℤ) = 315 := by exact_mod_cast Nat.mul_div_cancel' hm
  unfold D
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination (-32*(2:ℤ)^t) * e
lemma oddquot {m : ℕ} (hm : m ∣ 315) : ((315/m:ℕ):ℤ)%2=1 := by
  have h := congrArg (· % 2) (Nat.mul_div_cancel' hm)
  rw [Nat.mul_mod] at h
  by_cases a : 315/m%2=0
  · simp [a] at h
  omega
lemma diffs {i j k : ℤ} (eq : k^2+1=Int.fib i*V j) (hj : j%2=1) (p : ℕ) :
    (k:ZMod p)^2+1=ff p (i+j)-ff p (i-j) := by
  have h := fpm i j
  rw [if_neg (by rw [Int.even_iff];omega),← eq,← sub_eq_add_neg] at h
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_pow,ff] using
    congrArg (fun z : ℤ => (z:ZMod p)) h.symm
lemma parts_mod (i m : ℕ) (u v : ℤ) : parts i m (u%8) (v%8) = parts i m u v := by
  have a : u%8 ≡ u [ZMOD 8] := by unfold Int.ModEq;omega
  have b : v%8 ≡ v [ZMOD 8] := by unfold Int.ModEq;omega
  have e := (a.add b).mul_left ((315/m:ℕ):ℤ)
  have f := (a.sub b).mul_left ((315/m:ℕ):ℤ)
  unfold Int.ModEq at e f
  simp only [parts,tile,e,f]
lemma D_even (t : ℕ) : D t % 2 = 0 := by
  unfold D
  rw [Int.mul_emod];norm_num

-- Eliminate the exceptional classes by exhibiting a nonsquare equal to a square.
set_option maxHeartbeats 1000000 in
lemma noLinear {i t : ℕ} {u v k : ℤ} (hi : 1 ≤ i) (hu : u%2=1) (hv : v%2=1)
    (eq : k^2+1=Int.fib (i+D t*u)*V (1+D t*v))
    (ok : linCert i (u%8) (v%8) = true) : False := by
  obtain ⟨m,hm,hit⟩ := hits (t:=t) ok
  obtain ⟨div,mp,_⟩ := slot_ok m hm
  let n := m*32*2^t
  have hn : 2 ∣ n := ⟨m*16*2^t,by unfold n;ring⟩
  have hl : 4 ≤ n := by
    have h : 1 ≤ 2^t := by exact Nat.one_le_two_pow
    exact le_trans (show 4 ≤ m*32*1 by omega) (Nat.mul_le_mul_left _ h)
  obtain ⟨d,X,Y,P,hd,ha,hb,hp,odd,jac⟩ := unpack hn hl hit
  rw [parts_mod] at jac
  let r : ℤ := (315/m:ℕ)
  have a : D t = (n:ℤ)*r := dfac div t
  have e := diffs eq (by rw [Int.add_emod,Int.mul_emod,D_even];norm_num) P
  rw [show (i:ℤ)+D t*u+(1+D t*v)=((i+1:ℕ):ℤ)+n*(r*(u+v)) by rw [a];push_cast;ring,
      show (i:ℤ)+D t*u-(1+D t*v)=((i-1:ℕ):ℤ)+n*(r*(u-v)) by rw [a,Nat.cast_sub hi];push_cast;ring] at e
  have f := tile_ok hn hd ha hb hp odd (i+1) (r*(u+v)) (by rw [Int.mul_emod,show (u+v)%2=0 by omega];simp)
  have g := tile_ok hn hd ha hb hp odd (i-1) (r*(u-v)) (by rw [Int.mul_emod,show (u-v)%2=0 by omega];simp)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one jac
  refine ⟨(k:ZMod P)*X,?_⟩
  dsimp only [parts]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub,Int.cast_one,Int.cast_natCast]
  unfold r at e f g
  linear_combination -(X:ZMod P)^2 * e - (X:ZMod P) * f + (X:ZMod P) * g

lemma oneOdd {i j k u v : ℤ} {t : ℕ} (ne : u%2 ≠ v%2)
    (eq : k^2+1=Int.fib (i+D t*u)*V (j+D t*v))
    (deny : Denies (-(Int.fib i * V j)-1) 16) : False := by
  obtain ⟨m,p,hm,hp,_,jac⟩ := deny t
  let n : ℤ := ((m*16*2^t:ℕ):ℤ)
  let r : ℤ := (315/m:ℕ)
  have hn : Even n := by
    unfold n
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact ⟨(m:ℤ)*8*2^t,by ring⟩
  have h : vv p n=0 := vzero hp
  have a : D t = 2*n*r := by
    rw [dfac hm t]
    unfold n r
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have rr (x : ℤ) : (r*x)%2=x%2 := by rw [Int.mul_emod,show r%2=1 from oddquot hm,one_mul,Int.emod_emod]
  have e : (k:ZMod p)^2+1=ff p (i+D t*u)*vv p (j+D t*v) := by
    simpa only [ff,vv,Int.cast_add,Int.cast_one,Int.cast_pow,Int.cast_mul] using
      congrArg (fun z : ℤ => (z:ZMod p)) eq
  rw [a,mul_assoc (2*n) r u,mul_assoc (2*n) r v,manyF _ _ _ _ hn h,manyV _ _ _ _ hn h,
    rr u,rr v] at e
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one jac
  refine ⟨(k:ZMod p),?_⟩
  simp only [Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_one]
  unfold ff vv at e
  split at e <;> split at e <;> first | omega | linear_combination -e
lemma bothOdd {i j k u v : ℤ} {t : ℕ} (hj : j%2=1) (hu : u%2=1) (hv : v%2=1)
    (eq : k^2+1=Int.fib (i+D t*u)*V (j+D t*v))
    (deny : Denies ((if (u+v)%4=0 then V i * Int.fib j else -(V i * Int.fib j))-1) 32) : False := by
  obtain ⟨m,p,hm,hp,_,jac⟩ := deny t
  let n : ℤ := ((m*32*2^t:ℕ):ℤ)
  let r : ℤ := (315/m:ℕ)
  have hn : Even n := by
    unfold n
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact ⟨(m:ℤ)*16*2^t,by ring⟩
  have h : vv p n=0 := vzero hp
  have a : D t = n*r := dfac hm t
  have sh (w x : ℤ) (hex : x%2=0) :
      ff p (w+D t*x) = if x%4=0 then ff p w else -ff p w := by
    rw [show w+D t*x=w+2*n*(r*(x/2)) by
          rw [a]
          have ex : x=2*(x/2) := by omega
          linear_combination n*r*ex,
      manyF _ _ _ _ hn h,Int.mul_emod,show r%2=1 from oddquot hm,one_mul,Int.emod_emod]
    split <;> split <;> first | rfl | omega
  have e := diffs eq (by rw [Int.add_emod,Int.mul_emod,D_even,hj];norm_num) p
  rw [show i+D t*u+(j+D t*v)=i+j+D t*(u+v) by ring,
    show i+D t*u-(j+D t*v)=i-j+D t*(u-v) by ring,sh _ _ (by omega),sh _ _ (by omega)] at e
  have l := fpm i j
  rw [if_neg (by rw [Int.even_iff];omega)] at l
  have g : Int.fib (i+j)+Int.fib (i-j)=V i*Int.fib j := by linarith [fsum i j]
  have f : ff p (i+j)+ff p (i-j)=vv p i*ff p j := by
    simpa only [ff,vv,Int.cast_add,Int.cast_mul] using congrArg (fun z : ℤ => (z:ZMod p)) g
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one jac
  refine ⟨(k:ZMod p),?_⟩
  by_cases q : (u+v)%4=0
  · rw [if_pos q,if_neg (by omega)] at e
    rw [if_pos q, Int.cast_sub,Int.cast_one,Int.cast_mul]
    simp only [ff,vv] at e f
    linear_combination -e-f
  · rw [if_neg q,if_pos (by omega)] at e
    rw [if_neg q, Int.cast_sub,Int.cast_one,Int.cast_neg,Int.cast_mul]
    simp only [ff,vv] at e f
    linear_combination -e+f

def Checked : Prop := ∀ i ∈ ([1,2,3] : List ℕ), ∀ u ∈ ([1,3,5,7] : List ℤ),
    ∀ v ∈ ([1,3,5,7] : List ℤ), i=3 ∨ (u+v)%4=0 → linCert i u v = true
lemma exceptional (ok : Checked) {i t : ℕ} {u v k : ℤ} (hi : 1 ≤ i ∧ i ≤ 3)
    (hu : u%2=1) (hv : v%2=1) (cond : i=3 ∨ (u+v)%4=0)
    (eq : k^2+1=Int.fib (i+D t*u)*V (1+D t*v)) : False := by
  apply noLinear hi.1 hu hv eq
  apply ok <;> (try simp only [List.mem_cons,List.not_mem_nil,or_false]) <;> omega
lemma deny16 {i j : ℕ} {z : Bool} (b : (i,j) ∈ bases z) :
    Denies (-(Int.fib i * V j)-1) 16 := by
  have hx : ∀ z : Bool, ∀ x ∈ bases z,
      -(Int.fib x.1 * V x.2)-1 ∈ ([-2,-3,-6,-11,-27,-146,-17691] : List ℤ) := by
    decide +kernel
  have h := hx z (i,j) b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e|e|e|e <;> rw [e]
  · exact neg2_16
  · exact neg3_16
  · exact neg6_16
  · exact neg11_16
  · exact neg27_16
  · exact neg146_16
  · exact neg17691_16
lemma deny32 {i j : ℕ} {z : Bool} (b : (i,j) ∈ bases z) (hj : j ≠ 0)
    (u v : ℤ) (h : ¬ (j=1 ∧ 1 ≤ i ∧ i ≤ 3 ∧ (i=3 ∨ (u+v)%4=0))) :
    Denies ((if (u+v)%4=0 then V i * Int.fib j else -(V i * Int.fib j))-1) 32 := by
  have hx : ∀ s z : Bool, ∀ x ∈ bases z, x.2 ≠ 0 →
      ¬ (x.2=1 ∧ 1 ≤ x.1 ∧ x.1 ≤ 3 ∧ (x.1=3 ∨ s=true)) →
      (if s then V x.1 * Int.fib x.2 else -(V x.1 * Int.fib x.2))-1 ∈
        ([-2,-4,-12,-144,-17733,10,142,17731] : List ℤ) := by decide +kernel
  have hx' := hx (decide ((u+v)%4=0)) z (i,j) b hj (by simpa only [decide_eq_true_eq] using h)
  simp only [List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq] at hx'
  rcases hx' with e|e|e|e|e|e|e|e <;> rw [e]
  · exact neg2_32
  · exact neg4_32
  · exact neg12_32
  · exact neg144_32
  · exact neg17733_32
  · exact pos10_32
  · exact pos142_32
  · exact pos17731_32

-- Descend on the sum of the absolute values of the two offsets.
lemma close (ok : Checked) {i j : ℕ} {z : Bool} (b : (i,j) ∈ bases z)
    (k : ℤ) (t : ℕ) (u v : ℤ) (hz : j=0 → v=0)
    (eq : k^2+1=Int.fib (i+D t*u)*V (j+D t*v)) : k^2+1 ≤ 17690 := by
  by_cases zero : u=0 ∧ v=0
  · have bound : ∀ z : Bool, ∀ x ∈ bases z, Int.fib x.1 * V x.2 ≤ 17690 := by decide +kernel
    rw [eq,zero.1,zero.2,mul_zero,add_zero,add_zero]
    exact bound z (i,j) b
  by_cases ne : u%2 ≠ v%2
  · exact (oneOdd ne eq (deny16 b)).elim
  by_cases hu : u%2=1
  · have hv : v%2=1 := by omega
    have hj : j ≠ 0 := fun e => by have := hz e; omega
    by_cases h : j=1 ∧ 1 ≤ i ∧ i ≤ 3 ∧ (i=3 ∨ (u+v)%4=0)
    · obtain ⟨rfl,hi,hi',c⟩ := h
      exact (exceptional ok ⟨hi,hi'⟩ hu hv c eq).elim
    have odd : (j:ℤ)%2=1 := by
      have aux : ∀ z : Bool, ∀ x ∈ bases z, x.2 ≠ 0 → (x.2:ℤ)%2=1 := by decide +kernel
      exact aux z (i,j) b hj
    exact (bothOdd odd hu hv eq (deny32 b hj u v h)).elim
  have dn (x : ℤ) (hx : x%2=0) : D t*x = D (t+1)*(x/2) := by
    unfold D
    rw [pow_succ]
    have ex : x=2*(x/2) := by omega
    linear_combination (315*32*(2:ℤ)^t) * ex
  rw [dn u (by omega),dn v (by omega)] at eq
  exact close ok b k (t+1) (u/2) (v/2) (by intro e; rw [hz e];decide) eq
termination_by u.natAbs + v.natAbs
decreasing_by omega

-- Reflect, lift the sieve residues to integers, and apply descent.
lemma classify (ok : Checked) (validity : valid 6 tests = true)
    (seeds : ∀ z : Bool, (sieve z 6 tests (initial z)).all (signedBase z) = true)
    {i j k : ℕ} (eq : k^2+1=fib i*lucas j) : k ≤ 133 := by
  let z : Bool := decide (j=0)
  have hj : z=true → j=0 := by simp [z]
  have init : (i%6,j%6) ∈ initial z := by
    refine List.mem_map.mpr ⟨i%6,List.mem_range.mpr (by omega),?_⟩
    have h := index eq
    by_cases e : j=0
    · simp [z,e]
    · simp [z,e,h.resolve_left e]
  have r := List.all_eq_true.mp (seeds z) _ (sieve_ok z i j k hj eq _ _ _ validity init)
  obtain ⟨⟨a,b⟩,hb,h⟩ := List.any_eq_true.mp r
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Nat.mod_mod_of_dvd _ (show 10080 ∣ 40320 by decide),
    Nat.mod_mod_of_dvd _ (show 2 ∣ 40320 by decide)] at h
  obtain ⟨hj',h1⟩ := h
  have hh : b=0 → j=0 := by
    intro e
    have idx := index eq
    omega
  obtain ⟨u,hu⟩ : ∃ u : ℤ, Int.fib ((a:ℤ)+D 0*u) = fib i := by
    rcases h1 with hi|⟨odd,hi⟩
    · refine ⟨((i/10080:ℕ):ℤ),?_⟩
      rw [show (a:ℤ)+D 0*((i/10080:ℕ):ℤ)=(i:ℤ) by norm_num [D];omega,Int.fib_natCast]
    · refine ⟨-((i/10080:ℕ):ℤ)-1,?_⟩
      rw [show (a:ℤ)+D 0*(-((i/10080:ℕ):ℤ)-1)=-(i:ℤ) by norm_num [D];omega,
        Int.fib_neg,if_neg (by rw [Int.even_iff];omega),Int.fib_natCast]
  let v : ℤ := (j/10080:ℕ)
  have hv : (b:ℤ)+D 0*v=(j:ℤ) := by norm_num [D,v];omega
  have res := close ok hb k 0 u v (by intro e;unfold v;rw [hh e];decide) (by
    rw [hu,hv,vnat]
    exact_mod_cast eq)
  have res' : k^2+1 ≤ 17690 := by exact_mod_cast res
  nlinarith
lemma check_of_all (h : [1,2,3].all (fun i => ([1,3,5,7] : List ℤ).all (fun u =>
    ([1,3,5,7] : List ℤ).all (fun v =>
      if i=3 ∨ (u+v)%4=0 then linCert i u v else true))) = true) : Checked := by
  intro i hi u hu v hv hc
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h i hi) u hu) v hv
  simpa only [if_pos hc] using e

lemma tests_ok : valid 6 tests = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
lemma seeds_ok (z : Bool) :
    (sieve z 6 tests (initial z)).all (signedBase z) = true := by
  cases z <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma linChecks : [1,2,3].all (fun i => ([1,3,5,7] : List ℤ).all (fun u =>
    ([1,3,5,7] : List ℤ).all (fun v =>
      if i=3 ∨ (u+v)%4=0 then linCert i u v else true))) = true := by decide +kernel

end FL

theorem OMA.solution : type_of% @OMA.S_oeis_a259503.main := by
  apply (Set.finite_Iic 133).subset
  rintro k ⟨i,j,eq⟩
  exact FL.classify (FL.check_of_all FL.linChecks) FL.tests_ok FL.seeds_ok eq
