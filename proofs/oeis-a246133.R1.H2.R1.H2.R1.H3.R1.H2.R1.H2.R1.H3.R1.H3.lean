import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1

-- Credit: @Pampasgras

/-!
Every loop below is run by the kernel on literals. The least prime factor p of n decides
the case. For p ≤ 999 a digit tree in base p visits the cofactors with digits below p/2.
For the last digit a table lists, for each residue c, the digits d with c * C(2d,d) = 2
modulo p; the table is checked digit by digit. Each cofactor found is refuted at a second
prime, found in a product tree of the odd numbers up to 32769. For p ≥ 1001 the cofactor
is a prime q > 2p and one gcd per dyadic window shows that q ^ 2 does not divide
C(2p,p) - 2. This file holds the part of the range named in its statement.
-/

/-- exact central binomial coefficient by its recurrence -/
def ε : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

def θ (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun k b => b && f k)

def γ4 (f : ℕ → Bool) : ℕ → Bool := Nat.rec false (fun k b => f k || b)

/-- evaluate `x` first, then apply `f` -/
def ν (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

def α4 (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

/-- the central binomials at the multiples of 512, in increasing order -/
def ν7 : ℕ → ℕ := Nat.rec 1 (fun k w => α4 w fun _ => ε (Nat.mul 512 (Nat.succ k)))

/-- `cb d`, reached in steps of at most 512 -/
def δ3 (d : ℕ) : ℕ := α4 (ν7 (Nat.div d 512)) fun _ => ε d

/-- `pr j k` is the product of `k + 2 t` for `t < 2 ^ j` -/
def τ : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k) (fun j g k => Nat.mul (g k) (g (Nat.add k (Nat.pow 2 (Nat.succ j)))))

/-- product of the odd numbers 3, 5, ..., 2K+1 -/
def Φ : ℕ → ℕ := Nat.rec 1 (fun i a => Nat.mul a (Nat.add (Nat.mul 2 i) 3))

/-- divide `x` by `r` while possible -/
def ρ (r : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun x => x) (fun _ g x => bif Nat.beq (Nat.mod x r) 0 then g (Nat.div x r) else x)

def ε7 (r : ℕ) (g : ℕ → ℕ → Bool) (x c : ℕ) : Bool :=
  ν x fun x => ν c fun c =>
    bif Nat.beq x 0 then !(Nat.beq (Nat.mod c r) (Nat.mod 2 r))
    else bif Nat.ble r (Nat.mul 2 (Nat.mod x r)) then true
    else g (Nat.div x r) (Nat.mod (Nat.mul c (δ3 (Nat.mod x r))) r)

/-- base `r` digit test on `x`: true means a digit is too big or the digit product is not 2 -/
def dg (r : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => false) (fun _ g => ε7 r g)

/-- `n` fails the digit test at `r`; the first digit often decides -/
def ε8 (r n : ℕ) : Bool :=
  bif Nat.ble r (Nat.mul 2 (Nat.mod (Nat.div n r) r)) then true
  else ν (ρ r 27 n) fun y => !(Nat.beq (Nat.mod y r) 0) && dg r 27 y 1

def ε9 (x : ℕ) (g : ℕ → Bool) (d : ℕ) : Bool :=
  ν d fun d => Nat.blt x (Nat.mul d d) || (!(Nat.beq (Nat.mod x d) 0) && g (Nat.add d 2))

/-- no odd divisor `e` of `x` with `d ≤ e` and `e * e ≤ x` -/
def nd (x : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun _ => false) (fun _ g => ε9 x g)

def η0 (x : ℕ) : Bool :=
  Nat.beq (Nat.mod x 2) 1 && Nat.ble 3 x &&
    (bif Nat.ble x 257 then nd x 10 3
     else bif Nat.blt x 67081 then Nat.beq (Nat.gcd x (τ 7 3)) 1
     else Nat.blt x 1073938441 && Nat.beq (Nat.gcd x (τ 14 3)) 1)

def υ (n r : ℕ) : Bool := η0 r && Nat.beq (Nat.mod n r) 0 && ε8 r n

/-- least odd number from `k` on in the tree with a common factor with `m` -/
def fs (m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k)
    (fun j g k => bif Nat.beq (Nat.gcd m (τ j k)) 1 then g (Nat.add k (Nat.pow 2 (Nat.succ j)))
      else g k)

def η1 (n : ℕ) (g : ℕ → ℕ → Bool) (m d : ℕ) : Bool :=
  ν m fun m => ν d fun d =>
    bif Nat.blt m (Nat.mul d d) then υ n m
    else bif Nat.beq (Nat.mod m d) 0 then (υ n d || g (Nat.div m d) d)
    else g m (Nat.add d 2)

/-- plain trial division, the fallback -/
def tr (n : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => false) (fun _ g => η1 n g)

/-- a likely least prime factor of `m`: four small tests, then the product tree -/
def fq (m : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod m 5) 0 then 5 else bif Nat.beq (Nat.mod m 7) 0 then 7
  else bif Nat.beq (Nat.mod m 11) 0 then 11 else bif Nat.beq (Nat.mod m 13) 0 then 13
  else bif Nat.beq (Nat.gcd m (τ 14 3)) 1 then m
  else bif Nat.beq (Nat.gcd m (τ 6 3)) 1 then fs m 14 3 else fs m 6 3

/-- search a prime factor of `m` at which `n` fails the digit test -/
def sr (n m : ℕ) : Bool := (ν (fq m) fun r => υ n r) || tr n 10000 m 3

def sv (n : ℕ) : Bool :=
  Nat.beq n 333 || Nat.beq n 27173 || Nat.beq n 30899 || Nat.beq n 61479 || Nat.beq n 115625 ||
  Nat.beq n 708831 || Nat.beq n 2126493 || Nat.beq n 2001341

def δ4 (N p P m : ℕ) : Bool :=
  ν m fun m =>
    Nat.beq (Nat.mod m 2) 0 || Nat.ble N (Nat.mul P m) || Nat.beq (Nat.mod m p) 0 || Nat.ble m 1 ||
    !(Nat.beq (Nat.gcd m (Φ (Nat.div (Nat.sub p 3) 2))) 1) ||
    ν (Nat.mul P m) fun n => sr n m || sv n

def ξ (N p P m c : ℕ) : Bool :=
  bif Nat.beq (Nat.mod c p) (Nat.mod 2 p) then δ4 N p P m else true

def Ψ (T c : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 24 c)) 16777216

def ν9 (p d T : ℕ) : ℕ :=
  α4 T fun T => α4 (Nat.mod (Nat.mul 2 (Nat.pow (Nat.mod (ε d) p) (Nat.sub p 2))) p) fun u =>
    α4 (Ψ T u) fun r =>
      Nat.add T (Nat.shiftLeft
        (bif Nat.beq r 0 then Nat.succ d
         else bif Nat.blt r 4096 then Nat.mul 4096 (Nat.succ d)
         else Nat.sub 16777215 r) (Nat.mul 24 u))

/-- row `u` lists the digits `d` with `u * C(2d,d) = 2` mod `p`: `d + 1`, or two of them in two
fields of 12 bits, or 16777215 when there are more -/
def tb (p : ℕ) : ℕ → ℕ := Nat.rec 0 (fun d T => ν9 p d T)

/-- every digit up to `h` is in the row it belongs to -/
def vt (p h : ℕ) : Bool :=
  θ (fun d => ν (Nat.mod (ε d) p) fun x =>
    ν (Nat.mod (Nat.mul 2 (Nat.pow x (Nat.sub p 2))) p) fun u =>
      !(Nat.beq x 0) && Nat.beq (Nat.mod (Nat.mul u x) p) (Nat.mod 2 p) &&
      (ν (Ψ (tb p (Nat.succ h)) u) fun r =>
        Nat.beq r 16777215 || Nat.beq (Nat.mod r 4096) (Nat.succ d) ||
          Nat.beq (Nat.div r 4096) (Nat.succ d))) (Nat.succ h)

def lf (N p P pre c x : ℕ) : Bool :=
  bif Nat.beq x 0 then true
  else ξ N p P (Nat.add (Nat.mul pre p) (Nat.sub x 1))
    (Nat.mod (Nat.mul c (Nat.mod (ε (Nat.sub x 1)) p)) p)

/-- last digit: only the digits in the row of `c` can give digit product 2 -/
def α7 (N p h P pre c : ℕ) : Bool :=
  ν (Ψ (tb p (Nat.succ h)) (Nat.mod c p)) fun e =>
    bif Nat.beq e 0 then true
    else bif Nat.beq e 16777215 then
      θ (fun d => ξ N p P (Nat.add (Nat.mul pre p) d)
        (Nat.mod (Nat.mul c (Nat.mod (ε d) p)) p)) (Nat.succ h)
    else lf N p P pre c (Nat.mod e 4096) && lf N p P pre c (Nat.div e 4096)

def γ6 (N p h P : ℕ) (g : ℕ → ℕ → Bool) (L pre c : ℕ) : Bool :=
  ν pre fun pre => Nat.ble N (Nat.mul P (Nat.mul pre (Nat.pow p (Nat.succ (Nat.succ L))))) ||
    ν c fun c => θ (fun d =>
      g (Nat.add (Nat.mul pre p) d) (Nat.mod (Nat.mul c (Nat.mod (ε d) p)) p)) (Nat.succ h)

/-- all `m` with prefix `pre` and `L + 1` further digits at most `h` pass `leaf` -/
def β5 (N p h P : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun pre c => α7 N p h P pre c) (fun L g => γ6 N p h P g L)

/-- least `k` with `N ≤ P * p ^ (k + 1)` -/
def kd (N P p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k)
    (fun _ g k => bif Nat.ble N (Nat.mul P (Nat.pow p (Nat.succ k))) then k else g (Nat.succ k))

def α8 (N p v : ℕ) : Bool :=
  ν (Nat.pow p (Nat.succ v)) fun P =>
    Nat.ble N P || ν (kd N P p 27 0) fun k =>
      Nat.ble N (Nat.mul P (Nat.pow p (Nat.succ k))) && β5 N p (Nat.div (Nat.sub p 1) 2) P k 0 1

/-- the digit product as the generation computes it -/
def pd (p m : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | L + 1, c => pd p m L (c * (ε (m / p ^ L % p) % p) % p)

/-- the trees below the prefixes in `l` (each with `J` digits), `L + 1` digits further down -/
def ck (N p v L J : ℕ) (l : List ℕ) : Bool :=
  ν (Nat.pow p (Nat.succ v)) fun P =>
    l.all fun pre => β5 N p (Nat.div (Nat.sub p 1) 2) P L pre (pd p pre J 1)

/-- the list `l` holds every `J`-digit prefix with digits below `p / 2` -/
def η2 (p J : ℕ) (l : List ℕ) : Bool :=
  θ (fun pre => !(θ (fun j => Nat.blt (Nat.mul 2 (Nat.mod (Nat.div pre (Nat.pow p j)) p)) p) J) ||
    l.elem pre) (Nat.pow p J)

def η (N p v L J : ℕ) (l : List ℕ) : Bool :=
  vt p (Nat.div (Nat.sub p 1) 2) &&
  Nat.ble N (Nat.mul (Nat.pow p (Nat.succ v)) (Nat.pow p (Nat.add (Nat.succ L) J))) && η2 p J l

/-- all `v` from `v0` on, whole trees -/
def tl (N p v0 n : ℕ) : Bool :=
  vt p (Nat.div (Nat.sub p 1) 2) && θ (fun v => α8 N p (Nat.add v v0)) n

/-- an odd divisor `d` with `d * d ≤ x` -/
def β7 (x : ℕ) : Bool :=
  γ4 (fun i => ν (Nat.add (Nat.mul 2 i) 3) fun d =>
    Nat.ble (Nat.mul d d) x && Nat.beq (Nat.mod x d) 0) 15

def β (N lo n : ℕ) : Bool :=
  θ (fun i => ν (Nat.add (Nat.mul 2 (Nat.add lo i)) 3) fun p => β7 p || tl N p 0 30) n

/-- no prime `q ≠ p` with `p * q < N` in the windows has `q ^ 2` dividing `cb p - 2` -/
def w2 (N wb wn p : ℕ) : Bool :=
  ν (Nat.sub (ε p) 2) fun R => ν (Nat.div R (Nat.gcd R (Nat.pow p 6))) fun S =>
    θ (fun i => Nat.ble N (Nat.mul p (Nat.pow 2 (Nat.succ (Nat.add wb i)))) ||
      ν (Nat.mod (τ (Nat.add wb i) (Nat.add (Nat.pow 2 (Nat.succ (Nat.add wb i))) 1)) S) fun G =>
        Nat.beq (Nat.gcd (Nat.div S (Nat.gcd S G)) G) 1) wn

def ψ (N wb wn lo a b : ℕ) : Bool :=
  θ (fun t => Nat.ble 1 (ε (Nat.mul 500 t))) (Nat.succ (Nat.div lo 250)) &&
  θ (fun j => θ (fun i =>
    ν (Nat.add (Nat.mul 2 (Nat.add lo (Nat.add (Nat.mul b j) i))) 3) fun p =>
      Nat.blt 1 (Nat.gcd p (Φ 88)) || w2 N wb wn p) b) a

/-! ### Soundness of the loops -/

lemma γ (f : ℕ → Bool) : ∀ n, θ f n = true → ∀ k < n, f k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    have h' : (θ f n && f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h'.1 k hlt
    · exact h'.2

lemma β0 (f : ℕ → Bool) : ∀ n, (∀ k < n, f k = true) → θ f n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show (θ f n && f n) = true
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    rfl

lemma β8 (f : ℕ → Bool) : ∀ n, γ4 f n = true → ∃ k, f k = true := by
  intro n
  induction n with
  | zero => intro h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro h
    have h' : (f n || γ4 f n) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨n, h'⟩
    · exact ih h'

lemma δ (x : ℕ) (f : ℕ → Bool) : ν x f = f x := by cases x <;> rfl

lemma η3 (x : ℕ) (f : ℕ → ℕ) : α4 x f = f x := by cases x <;> rfl

lemma η4 (d : ℕ) : δ3 d = ε d := by
  unfold δ3
  rw [η3]

lemma α1 : ∀ d, ε d = Nat.centralBinom d := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have h : ε (k + 1) = ε k * (4 * k + 2) / (k + 1) := rfl
    rw [h, ih]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have := Nat.succ_mul_centralBinom_succ k
    rw [mul_comm (Nat.centralBinom (k + 1)), this]
    ring

lemma δ5 : ∀ j k, τ j k = ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) := by
  intro j
  induction j with
  | zero => intro k; simp [τ]
  | succ j ih =>
    intro k
    have e : τ (j + 1) k = τ j k * τ j (k + 2 ^ (j + 1)) := rfl
    rw [e, ih, ih, show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    ring

lemma η5 {j k d : ℕ} (h1 : k ≤ d) (h2 : d < k + 2 * 2 ^ j) (h3 : d % 2 = k % 2) :
    d ∣ τ j k := by
  rw [δ5]
  have ht : (d - k) / 2 ∈ Finset.range (2 ^ j) := by
    rw [Finset.mem_range]
    omega
  have := Finset.dvd_prod_of_mem (fun t => k + 2 * t) ht
  rwa [show k + 2 * ((d - k) / 2) = d by omega] at this

lemma Θ {r : ℕ} (hr : r.Prime) : ∀ K, r ∣ Φ K → r ≤ 2 * K + 1 := by
  intro K
  induction K with
  | zero => intro h; exact absurd (Nat.dvd_one.mp h) hr.one_lt.ne'
  | succ K ih =>
    intro h
    have e : Φ (K + 1) = Φ K * (2 * K + 3) := rfl
    rw [e] at h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · have := ih h
      omega
    · have := Nat.le_of_dvd (by omega) h
      omega

lemma β1 (r : ℕ) : ∀ f x, ∃ w, x = r ^ w * ρ r f x := by
  intro f
  induction f with
  | zero => intro x; exact ⟨0, by rw [pow_zero, one_mul]; rfl⟩
  | succ f ih =>
    intro x
    have h : ρ r (f + 1) x = bif Nat.beq (Nat.mod x r) 0 then ρ r f (x / r) else x := rfl
    rw [h]
    cases hb : Nat.beq (Nat.mod x r) 0
    · exact ⟨0, by simp⟩
    · obtain ⟨w, hw⟩ := ih (x / r)
      have hx : x % r = 0 := Nat.eq_of_beq_eq_true hb
      refine ⟨w + 1, ?_⟩
      rw [cond_true]
      calc x = r * (x / r) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
        _ = r * (r ^ w * ρ r f (x / r)) := by rw [← hw]
        _ = _ := by ring

lemma Γ {r n w y : ℕ} (hr : r.Prime) (hn : n = r ^ w * y) (hy : ¬ r ∣ y) (hy0 : y ≠ 0) :
    n / r ^ n.factorization r = y := by
  subst hn
  have hf : (r ^ w * y).factorization r = w := by
    rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hy0, Nat.Prime.factorization_pow hr]
    simp [Nat.factorization_eq_zero_of_not_dvd hy]
  rw [hf, Nat.mul_div_cancel_left _ (pow_pos hr.pos w)]

lemma δ7 (r : ℕ) (hr : 1 < r) : ∀ f x c, dg r f x c = true →
    (∀ d ∈ Nat.digits r x, 2 * d < r) →
    ¬ (c * ((Nat.digits r x).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  intro f
  induction f with
  | zero => intro x c h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro x c h η
    have e : dg r (f + 1) x c = ε7 r (dg r f) x c := rfl
    rw [e] at h
    unfold ε7 at h
    simp only [δ] at h
    cases h0 : Nat.beq x 0 <;> simp only [h0, cond_true, cond_false] at h
    · have hx : 0 < x := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h0)
      rw [Nat.digits_def' hr hx] at η ⊢
      cases h1 : Nat.ble r (Nat.mul 2 (Nat.mod x r)) <;> simp only [h1, cond_true, cond_false] at h
      · have := ih _ _ h (fun d hd' => η d (List.mem_cons_of_mem _ hd'))
        intro hc
        apply this
        rw [List.map_cons, List.prod_cons] at hc
        have e2 : Nat.mod (Nat.mul c (δ3 (Nat.mod x r))) r = c * Nat.centralBinom (x % r) % r := by
          rw [← α1, ← η4]; rfl
        rw [e2]
        refine Nat.ModEq.trans ?_ hc
        rw [← mul_assoc]
        exact (Nat.mod_modEq _ _).mul_right _
      · have h2 : r ≤ 2 * (x % r) := Nat.le_of_ble_eq_true h1
        have := η (x % r) List.mem_cons_self
        omega
    · have hx : x = 0 := Nat.eq_of_beq_eq_true h0
      subst hx
      intro hc
      rw [Nat.digits_zero, List.map_nil, List.prod_nil, mul_one] at hc
      rw [Bool.not_eq_true'] at h
      exact Nat.ne_of_beq_eq_false h hc

lemma γ7 {r n : ℕ} (hr : r.Prime) (hn : 0 < n) (η : r ∣ n) (h : ε8 r n = true) :
    ¬ ((∀ d ∈ Nat.digits r (n / r ^ n.factorization r), 2 * d < r) ∧
      ((Nat.digits r (n / r ^ n.factorization r)).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  unfold ε8 at h
  cases hq : Nat.ble r (Nat.mul 2 (Nat.mod (Nat.div n r) r))
  · rw [hq, cond_false] at h
    simp only [δ, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [Bool.not_eq_true'] at h1
    obtain ⟨w, hw⟩ := β1 r 27 n
    have hy : ¬ r ∣ ρ r 27 n := fun hd' =>
      Nat.ne_of_beq_eq_false h1 (Nat.mod_eq_zero_of_dvd hd')
    have hy0 : ρ r 27 n ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hw
      omega
    rw [Γ hr hw hy hy0]
    rintro ⟨ha, hb⟩
    exact δ7 r hr.one_lt 27 _ 1 h2 ha (by rwa [one_mul])
  · have h2 : r ≤ 2 * (n / r % r) := Nat.le_of_ble_eq_true hq
    have hpos := hr.pos
    have hy : ¬ r ∣ n / r := fun hd' => by
      have h3 := Nat.mod_eq_zero_of_dvd hd'
      omega
    have hy0 : n / r ≠ 0 := by
      intro h0
      rw [h0, Nat.zero_mod] at h2
      omega
    have hn' : n = r ^ 1 * (n / r) := by rw [pow_one, Nat.mul_div_cancel' η]
    rw [Γ hr hn' hy hy0]
    rintro ⟨ha, -⟩
    have := ha (n / r % r) (by
      rw [Nat.digits_def' hr.one_lt (Nat.pos_of_ne_zero hy0)]
      exact List.mem_cons_self)
    omega

lemma δ8 (x : ℕ) : ∀ f d, nd x f d = true →
    ∀ e, d ≤ e → e % 2 = d % 2 → e * e ≤ x → ¬ e ∣ x := by
  intro f
  induction f with
  | zero => intro d h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro d h e hde hpar hsq hdiv
    have E : nd x (f + 1) d = ε9 x (nd x f) d := rfl
    rw [E] at h
    unfold ε9 at h
    simp only [δ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have h3 : x < d * d := Nat.le_of_ble_eq_true h
      have := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · rw [Bool.not_eq_true'] at h1
        exact Nat.ne_of_beq_eq_false h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 2) h2 e (by omega) (by omega) hsq hdiv

lemma γ8 {x : ℕ} (h : η0 x = true) : x.Prime := by
  unfold η0 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ho : x % 2 = 1 := Nat.eq_of_beq_eq_true h1
  have h3x : 3 ≤ x := Nat.le_of_ble_eq_true h2
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (by omega : x ≠ 1)
  have hmd := Nat.minFac_dvd x
  have hm2 : x.minFac ≠ 2 := by
    intro h2'
    rw [h2'] at hmd
    omega
  have hmo : x.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with h | h
    · exact absurd h hm2
    · exact h
  have hm3 : 3 ≤ x.minFac := by
    have := hmp.two_le
    omega
  rw [sq] at hm
  have key : ∀ j B, x < (B + 2) * (B + 2) → B + 2 = 3 + 2 * 2 ^ j → Nat.gcd x (τ j 3) = 1 →
      False := by
    intro j B hlt hB hg
    have hlt2 : x.minFac < B + 2 := by
      by_contra hc
      have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
      omega
    have hdv : x.minFac ∣ τ j 3 := η5 hm3 (by omega) (by omega)
    have := Nat.dvd_gcd hmd hdv
    rw [hg] at this
    exact hmp.one_lt.ne' (Nat.dvd_one.mp this)
  cases hb : Nat.ble x 257
  · rw [hb, cond_false] at h3
    cases hb2 : Nat.blt x 67081
    · rw [hb2, cond_false, Bool.and_eq_true] at h3
      exact key 14 32769 (Nat.le_of_ble_eq_true h3.1) (by norm_num) (Nat.eq_of_beq_eq_true h3.2)
    · rw [hb2, cond_true] at h3
      exact key 7 257 (Nat.le_of_ble_eq_true hb2) (by norm_num) (Nat.eq_of_beq_eq_true h3)
  · rw [hb, cond_true] at h3
    exact δ8 x 10 3 h3 x.minFac hm3 (by omega) hm hmd

lemma β9 {n r : ℕ} (hn : 0 < n) (h : υ n r = true) :
    r.Prime ∧ r ∣ n ∧ ¬ ((∀ d ∈ Nat.digits r (n / r ^ n.factorization r), 2 * d < r) ∧
      ((Nat.digits r (n / r ^ n.factorization r)).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  unfold υ at h
  simp only [Bool.and_eq_true] at h
  have hp := γ8 h.1.1
  have η := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.1.2)
  exact ⟨hp, η, γ7 hp hn η h.2⟩

lemma δ9 (n : ℕ) : ∀ f m d, tr n f m d = true → ∃ r, υ n r = true := by
  intro f
  induction f with
  | zero => intro m d h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro m d h
    have e : tr n (f + 1) m d = η1 n (tr n f) m d := rfl
    rw [e] at h
    unfold η1 at h
    simp only [δ] at h
    cases h1 : Nat.blt m (Nat.mul d d) <;> simp only [h1, cond_true, cond_false] at h
    · cases h2 : Nat.beq (Nat.mod m d) 0 <;>
        simp only [h2, cond_true, cond_false, Bool.or_eq_true] at h
      · exact ih _ _ h
      · rcases h with h | h
        · exact ⟨_, h⟩
        · exact ih _ _ h
    · exact ⟨_, h⟩

lemma ε0 {n m : ℕ} (h : sr n m = true) : ∃ r, υ n r = true := by
  unfold sr at h
  simp only [δ, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact δ9 _ _ _ _ h

lemma β2 {N p P m c : ℕ} (h : c % p ≠ 2 % p) : ξ N p P m c = true := by
  unfold ξ
  cases hx : Nat.beq (Nat.mod c p) (Nat.mod 2 p)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hx) h

lemma γ0 {N p P m c : ℕ} (h : ξ N p P m c = true) (hc : c % p = 2 % p)
    (hN : P * m < N) (h1 : m % p ≠ 0) (h2 : m % 2 ≠ 0) (h3 : 1 < m)
    (h4 : Nat.gcd m (Φ ((p - 3) / 2)) = 1) :
    sv (P * m) = true ∨ ∃ r, υ (P * m) r = true := by
  have hb : Nat.beq (Nat.mod c p) (Nat.mod 2 p) = true := by
    rw [show Nat.mod c p = Nat.mod 2 p from hc]
    exact Nat.beq_refl _
  unfold ξ at h
  rw [hb, cond_true] at h
  unfold δ4 at h
  simp only [δ, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | (h | h)
  · exact absurd (Nat.eq_of_beq_eq_true h) h2
  · have : N ≤ P * m := Nat.le_of_ble_eq_true h
    omega
  · exact absurd (Nat.eq_of_beq_eq_true h) h1
  · have : m ≤ 1 := Nat.le_of_ble_eq_true h
    omega
  · rw [Bool.not_eq_true'] at h
    exact absurd h4 (Nat.ne_of_beq_eq_false h)
  · exact Or.inr (ε0 h)
  · exact Or.inl h

lemma Ξ (p m : ℕ) : ∀ L c,
    pd p m L c ≡ c * ∏ i ∈ Finset.range L, Nat.centralBinom (m / p ^ i % p) [MOD p] := by
  intro L
  induction L with
  | zero => intro c; simp [pd, Nat.ModEq]
  | succ L ih =>
    intro c
    rw [pd, Finset.prod_range_succ, ← α1 (m / p ^ L % p)]
    refine (ih _).trans ?_
    have : c * (ε (m / p ^ L % p) % p) % p ≡ c * ε (m / p ^ L % p) [MOD p] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_left c)
    calc _ ≡ c * ε (m / p ^ L % p) *
          ∏ i ∈ Finset.range L, Nat.centralBinom (m / p ^ i % p) [MOD p] := this.mul_right _
      _ = _ := by ring

lemma ε1 {p h : ℕ} (hp : p.Prime) (hv : vt p h = true) {d c : ℕ} (η : d ≤ h)
    (hc : (c % p * (ε d % p)) % p = 2 % p) :
    Ψ (tb p (h + 1)) (c % p) = 16777215 ∨ Ψ (tb p (h + 1)) (c % p) % 4096 = d + 1 ∨
      Ψ (tb p (h + 1)) (c % p) / 4096 = d + 1 := by
  unfold vt at hv
  have h0 := γ _ _ hv d (Nat.lt_succ_of_le η)
  simp only [δ, Bool.and_eq_true, Bool.or_eq_true] at h0
  obtain ⟨⟨hx, hu⟩, hr⟩ := h0
  rw [Bool.not_eq_true'] at hx
  have hx0 : ε d % p ≠ 0 := Nat.ne_of_beq_eq_false hx
  have hu' : (2 * (ε d % p) ^ (p - 2) % p * (ε d % p)) % p = 2 % p := Nat.eq_of_beq_eq_true hu
  have hcop : Nat.gcd p (ε d % p) = 1 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hdv => hx0 (Nat.eq_zero_of_dvd_of_lt hdv (Nat.mod_lt _ hp.pos)))
  have heq : c % p = 2 * (ε d % p) ^ (p - 2) % p := by
    have h1 : c % p * (ε d % p) ≡ 2 * (ε d % p) ^ (p - 2) % p * (ε d % p) [MOD p] :=
      Eq.trans hc hu'.symm
    have h3 : c % p % p = 2 * (ε d % p) ^ (p - 2) % p % p :=
      Nat.ModEq.cancel_right_of_coprime hcop h1
    rwa [Nat.mod_mod, Nat.mod_mod] at h3
  rw [heq]
  rcases hr with (hr | hr) | hr
  · exact Or.inl (Nat.eq_of_beq_eq_true hr)
  · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true hr))
  · exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true hr))

lemma α5 {N p P pre c x d : ℕ} (h : lf N p P pre c x = true) (hx : x = d + 1) :
    ξ N p P (pre * p + d) (c * (ε d % p) % p) = true := by
  subst hx
  exact h

lemma β3 {N p h P pre c m : ℕ} (hp : p.Prime) (hv : vt p h = true)
    (hl : α7 N p h P pre c = true) (hm : m / p = pre) (η : m % p ≤ h) :
    ξ N p P m (c * (ε (m % p) % p) % p) = true := by
  by_cases hc : (c * (ε (m % p) % p) % p) % p = 2 % p
  swap
  · exact β2 hc
  have hc' : (c % p * (ε (m % p) % p)) % p = 2 % p :=
    ((Nat.mod_modEq c p).mul_right _).trans ((Nat.mod_modEq _ p).symm.trans hc)
  have hmm : pre * p + m % p = m := by
    rw [← hm]
    exact Nat.div_add_mod' m p
  have ts := ε1 hp hv η hc'
  have key : ξ N p P (pre * p + m % p) (c * (ε (m % p) % p) % p) = true := by
    unfold α7 at hl
    simp only [δ] at hl
    cases h0 : Nat.beq (Ψ (tb p (Nat.succ h)) (Nat.mod c p)) 0
    · rw [h0, cond_false] at hl
      cases h1 : Nat.beq (Ψ (tb p (Nat.succ h)) (Nat.mod c p)) 16777215
      · rw [h1, cond_false, Bool.and_eq_true] at hl
        rcases ts with ts | ts | ts
        · exact absurd ts (Nat.ne_of_beq_eq_false h1)
        · exact α5 hl.1 ts
        · exact α5 hl.2 ts
      · rw [h1, cond_true] at hl
        exact γ _ _ hl (m % p) (Nat.lt_succ_of_le η)
    · have he : Ψ (tb p (h + 1)) (c % p) = 0 := Nat.eq_of_beq_eq_true h0
      rw [he] at ts
      omega
  rwa [hmm] at key

lemma α2 {N p h P : ℕ} (hp : p.Prime) (hv : vt p h = true) :
    ∀ L pre c, β5 N p h P L pre c = true →
    ∀ m, m / p ^ (L + 1) = pre → P * m < N → (∀ i < L + 1, m / p ^ i % p ≤ h) →
    ξ N p P m (pd p m (L + 1) c) = true := by
  intro L
  induction L with
  | zero =>
    intro pre c hg m hm _ η
    have e : pd p m (0 + 1) c = c * (ε (m % p) % p) % p := by simp [pd]
    rw [e]
    rw [zero_add, pow_one] at hm
    have hd0 := η 0 (by omega)
    rw [pow_zero, Nat.div_one] at hd0
    exact β3 hp hv hg hm hd0
  | succ L ih =>
    intro pre c hg m hm hN η
    have e : β5 N p h P (L + 1) pre c = γ6 N p h P (β5 N p h P L) L pre c := rfl
    rw [e] at hg
    unfold γ6 at hg
    simp only [δ, Bool.or_eq_true] at hg
    have hdiv : m / p ^ (L + 1) = pre * p + m / p ^ (L + 1) % p := by
      have h1 : m / p ^ (L + 1) / p = pre := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hm
      have h2 := Nat.div_add_mod (m / p ^ (L + 1)) p
      rw [h1] at h2
      rw [mul_comm]
      exact h2.symm
    rcases hg with hg | hg
    · have h1 : N ≤ P * (pre * p ^ (L + 1 + 1)) := Nat.le_of_ble_eq_true hg
      have h2 : pre * p ^ (L + 1 + 1) ≤ m := by rw [← hm]; exact Nat.div_mul_le_self _ _
      have := Nat.mul_le_mul_left P h2
      omega
    · have h1 := γ _ _ hg (m / p ^ (L + 1) % p)
        (Nat.lt_succ_of_le (η (L + 1) (by omega)))
      exact ih (pre * p + m / p ^ (L + 1) % p) (c * (ε (m / p ^ (L + 1) % p) % p) % p) h1 m
        hdiv hN (fun i hi => η i (by omega))

lemma Ω {p m : ℕ} (hp : 2 < p) (h : ∀ d ∈ Nat.digits p m, 2 * d < p) (i : ℕ) :
    2 * (m / p ^ i % p) < p := by
  rw [← Nat.getD_digits m i (by omega : 2 ≤ p)]
  by_cases hi : i < (Nat.digits p m).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

lemma γ9 (f : ℕ → ℕ) (hf : f 0 = 1) {p : ℕ} (hp : 1 < p) : ∀ k m, m < p ^ k →
    ((Nat.digits p m).map f).prod = ∏ i ∈ Finset.range k, f (m / p ^ i % p) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this
    simp
  | succ k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [hf]
    · rw [Nat.digits_def' hp hpos, List.map_cons, List.prod_cons, Finset.prod_range_succ',
        ih (m / p) (by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hm; exact hm),
        mul_comm (f (m % p))]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      · simp

/-- what the trees for the prime power `p ^ (v + 1)` give -/
def RR (N p v : ℕ) : Prop :=
  ∀ m, p ^ (v + 1) * m < N → 0 < m → (∀ d ∈ Nat.digits p m, 2 * d < p) →
    ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p] →
    ∃ c, c % p = 2 % p ∧ ξ N p (p ^ (v + 1)) m c = true

lemma α0 {p m k c : ℕ} (hp : 1 < p) (hm : m < p ^ k)
    (hc : ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p])
    (h : c ≡ ∏ i ∈ Finset.range k, Nat.centralBinom (m / p ^ i % p) [MOD p]) :
    c % p = 2 % p := by
  rw [← γ9 Nat.centralBinom Nat.centralBinom_zero hp k m hm] at h
  exact h.trans hc

lemma γ2 {N p v : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hv : vt p ((p - 1) / 2) = true)
    (h : α8 N p v = true) : RR N p v := by
  intro m hN hm η hc
  unfold α8 at h
  simp only [δ, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hk, hg⟩
  · have h1 : N ≤ p ^ (v + 1) := Nat.le_of_ble_eq_true h
    have h2 : p ^ (v + 1) * 1 ≤ p ^ (v + 1) * m := Nat.mul_le_mul_left _ hm
    omega
  · have hk' : N ≤ p ^ (v + 1) * p ^ (kd N (p ^ (v + 1)) p 27 0 + 1) := Nat.le_of_ble_eq_true hk
    have hmk : m < p ^ (kd N (p ^ (v + 1)) p 27 0 + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hN hk')
    refine ⟨_, ?_, α2 hp hv _ 0 1 hg m (Nat.div_eq_of_lt hmk) hN
      (fun i _ => by have := Ω hp2 η i; omega)⟩
    refine α0 hp.one_lt hmk hc ?_
    have h1 := Ξ p m (kd N (p ^ (v + 1)) p 27 0 + 1) 1
    rwa [one_mul] at h1

lemma ο {N p v0 n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h : tl N p v0 n = true) (v : ℕ)
    (h1 : v0 ≤ v) (h2 : v < v0 + n) : RR N p v := by
  unfold tl at h
  rw [Bool.and_eq_true] at h
  have h3 : α8 N p (Nat.add (v - v0) v0) = true := γ _ _ h.2 (v - v0) (by omega)
  have e : Nat.add (v - v0) v0 = v := Nat.sub_add_cancel h1
  rw [e] at h3
  exact γ2 hp hp2 h.1 h3

lemma δ0 {p J : ℕ} {l : List ℕ} (h : η2 p J l = true) {pre : ℕ} (h1 : pre < p ^ J)
    (h2 : ∀ j < J, 2 * (pre / p ^ j % p) < p) : pre ∈ l := by
  unfold η2 at h
  have h0 := γ _ _ h pre h1
  rw [Bool.or_eq_true] at h0
  rcases h0 with h0 | h0
  · rw [Bool.not_eq_true'] at h0
    have h3 : θ (fun j => Nat.blt (Nat.mul 2 (Nat.mod (Nat.div pre (Nat.pow p j)) p)) p) J
        = true := β0 _ _ (fun j hj => Nat.ble_eq_true_of_le (h2 j hj))
    rw [h3] at h0
    exact absurd h0 (by decide)
  · exact List.elem_iff.mp h0

lemma η6 {N p v L J : ℕ} {l1 l2 : List ℕ} (h1 : ck N p v L J l1 = true)
    (h2 : ck N p v L J l2 = true) : ck N p v L J (l1 ++ l2) = true := by
  unfold ck at *
  simp only [δ] at *
  rw [List.all_append, h1, h2]
  rfl

lemma α6 {N p v L J : ℕ} {l : List ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hh : η N p v L J l = true) (h : ck N p v L J l = true) : RR N p v := by
  intro m hN hm hd' hc
  unfold η at hh
  simp only [Bool.and_eq_true] at hh
  obtain ⟨⟨hv, hk⟩, hcov⟩ := hh
  have hk' : N ≤ p ^ (v + 1) * p ^ (L + 1 + J) := Nat.le_of_ble_eq_true hk
  have hmk : m < p ^ (L + 1 + J) := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hN hk')
  have hdig := Ω hp2 hd'
  have hpre : m / p ^ (L + 1) ∈ l := by
    apply δ0 hcov
    · rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add, add_comm J]
      exact hmk
    · intro j _
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      exact hdig _
  unfold ck at h
  simp only [δ] at h
  have hg := List.all_eq_true.mp h _ hpre
  refine ⟨_, ?_, α2 hp hv L _ _ hg m rfl hN (fun i _ => by
    have := hdig i
    show m / p ^ i % p ≤ (p - 1) / 2
    omega)⟩
  refine α0 hp.one_lt hmk hc ?_
  have h1 := Ξ p m (L + 1) (pd p (m / p ^ (L + 1)) J 1)
  have h2 := Ξ p (m / p ^ (L + 1)) J 1
  rw [one_mul] at h2
  have e : ∏ j ∈ Finset.range J, Nat.centralBinom (m / p ^ (L + 1) / p ^ j % p) =
      ∏ j ∈ Finset.range J, Nat.centralBinom (m / p ^ (L + 1 + j) % p) :=
    Finset.prod_congr rfl (fun j _ => by rw [Nat.div_div_eq_div_mul, ← pow_add])
  rw [e] at h2
  rw [Finset.prod_range_add]
  refine h1.trans ?_
  rw [mul_comm (pd p (m / p ^ (L + 1)) J 1)]
  exact Nat.ModEq.mul_left _ h2

lemma δ1 {x : ℕ} (hx : x.Prime) : β7 x = false := by
  cases h : β7 x
  · rfl
  · exfalso
    unfold β7 at h
    obtain ⟨i, hi⟩ := β8 _ _ h
    simp only [δ, Bool.and_eq_true] at hi
    have h1 : (2 * i + 3) * (2 * i + 3) ≤ x := Nat.le_of_ble_eq_true hi.1
    have h2 : (2 * i + 3) ∣ x := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hi.2)
    rcases (Nat.dvd_prime hx).mp h2 with h3 | h3
    · omega
    · rw [h3] at h1
      have := hx.two_le
      nlinarith

lemma α {N lo n : ℕ} (h : β N lo n = true) (i : ℕ) (hi : lo ≤ i) (hi2 : i < lo + n)
    (hp : (2 * i + 3).Prime) : ∀ v, v < 30 → RR N (2 * i + 3) v := by
  unfold β at h
  have h0 : (β7 (Nat.add (Nat.mul 2 (Nat.add lo (i - lo))) 3) ||
      tl N (Nat.add (Nat.mul 2 (Nat.add lo (i - lo))) 3) 0 30) = true := by
    have := γ _ _ h (i - lo) (by omega)
    simpa only [δ] using this
  have e : Nat.add (Nat.mul 2 (Nat.add lo (i - lo))) 3 = 2 * i + 3 := by
    show 2 * (lo + (i - lo)) + 3 = 2 * i + 3
    omega
  rw [e, δ1 hp, Bool.false_or] at h0
  intro v hv
  exact ο hp (by omega) h0 v (Nat.zero_le v) (by omega)

/-! ### The large primes: one squared-gcd test per prime and window -/

lemma δ2 {q w : ℕ} (hq : q.Prime) (h1 : 2 ^ (w + 1) < q) (h2 : q < 2 ^ (w + 2)) :
    q ∣ τ w (2 ^ (w + 1) + 1) ∧ ¬ q ^ 2 ∣ τ w (2 ^ (w + 1) + 1) := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · have : 2 ≤ 2 ^ (w + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · exact h
  have hp2 : 2 ^ (w + 2) = 2 * 2 ^ (w + 1) := by ring
  have hp1 : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  set t0 := (q - 2 ^ (w + 1) - 1) / 2 with ht0
  have hq0 : 2 ^ (w + 1) + 1 + 2 * t0 = q := by omega
  have ht : t0 ∈ Finset.range (2 ^ w) := by rw [Finset.mem_range]; omega
  rw [δ5]
  constructor
  · have := Finset.dvd_prod_of_mem (fun t => 2 ^ (w + 1) + 1 + 2 * t) ht
    rwa [hq0] at this
  · rw [← Finset.mul_prod_erase _ _ ht, hq0, sq]
    intro η
    have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos η
    obtain ⟨t, htm, htd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd'
    rw [Finset.mem_erase, Finset.mem_range] at htm
    obtain ⟨c, hc⟩ := htd
    have hc1 : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h | h
      · rcases Nat.eq_zero_or_pos c with rfl | h'
        · omega
        · omega
      · have := Nat.mul_le_mul_left q h
        omega
    rw [hc1, mul_one] at hc
    omega

lemma ε2 {N wb wn p q : ℕ} (h : w2 N wb wn p = true) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hpq : p * q < N)
    (hw : ∃ i < wn, 2 ^ (wb + i + 1) < q ∧ q < 2 ^ (wb + i + 2)) :
    ¬ q ^ 2 ∣ Nat.centralBinom p - 2 := by
  intro η
  unfold w2 at h
  simp only [δ] at h
  obtain ⟨i, hi, h1, h2⟩ := hw
  have hi0 := γ _ _ h i hi
  rw [Bool.or_eq_true] at hi0
  rcases hi0 with hi0 | hi0
  · have h3 : N ≤ p * 2 ^ (wb + i + 1) := Nat.le_of_ble_eq_true hi0
    have h4 : p * 2 ^ (wb + i + 1) ≤ p * q := Nat.mul_le_mul_left p h1.le
    omega
  have hi' := Nat.eq_of_beq_eq_true hi0
  obtain ⟨hG, hG2⟩ := δ2 hq h1 h2
  have hE : ¬ q ∣ p ^ 6 := fun hdv =>
    hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdv))
  rw [← α1] at η
  obtain ⟨S, hSdef⟩ : ∃ S, S = (ε p - 2) / Nat.gcd (ε p - 2) (p ^ 6) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = τ (wb + i) (2 ^ (wb + i + 1) + 1) := ⟨_, rfl⟩
  have hS : q ^ 2 ∣ S := by
    rw [hSdef]
    have hc : Nat.Coprime (q ^ 2) (Nat.gcd (ε p - 2) (p ^ 6)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr
        (fun hdv => hE (hdv.trans (Nat.gcd_dvd_right _ _))))
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    exact η
  have hi2 : Nat.gcd (S / Nat.gcd S (G % S)) (G % S) = 1 := by
    rw [hSdef, hGdef]
    exact hi'
  rw [← hGdef] at hG hG2
  have hqS : q ∣ S := (dvd_pow_self q (by norm_num)).trans hS
  have hqGm : q ∣ G % S := (Nat.dvd_mod_iff hqS).mpr hG
  have hqr : q ∣ S / Nat.gcd S (G % S) := by
    by_contra hn
    have hc : Nat.Coprime (q ^ 2) (S / Nat.gcd S (G % S)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn)
    have h3 : q ^ 2 ∣ Nat.gcd S (G % S) := by
      apply hc.dvd_of_dvd_mul_right
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      exact hS
    exact hG2 ((Nat.dvd_mod_iff hS).mp (h3.trans (Nat.gcd_dvd_right _ _)))
  have := Nat.dvd_gcd hqr hqGm
  rw [hi2] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

lemma γ3 {x : ℕ} (hx : x.Prime) (h177 : 177 < x) :
    Nat.blt 1 (Nat.gcd x (Φ 88)) = false := by
  cases h : Nat.blt 1 (Nat.gcd x (Φ 88))
  · rfl
  · exfalso
    have h1 : 1 < Nat.gcd x (Φ 88) := Nat.le_of_ble_eq_true h
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x (Φ 88) ≠ 1)
    have h2 := (Nat.prime_dvd_prime_iff_eq hr hx).mp (hrd.trans (Nat.gcd_dvd_left _ _))
    have h3 := Θ hr 88 (hrd.trans (Nat.gcd_dvd_right _ _))
    omega

lemma κ {N wb wn lo a b : ℕ} (h : ψ N wb wn lo a b = true) (hb : 0 < b) (i : ℕ)
    (hi : lo ≤ i) (hi2 : i < lo + b * a) :
    (Nat.blt 1 (Nat.gcd (2 * i + 3) (Φ 88)) || w2 N wb wn (2 * i + 3)) = true := by
  unfold ψ at h
  rw [Bool.and_eq_true] at h
  have h := h.2
  have hj : (i - lo) / b < a := by
    rw [Nat.div_lt_iff_lt_mul hb, Nat.mul_comm]
    omega
  have h1 := γ _ _ h ((i - lo) / b) hj
  have h2 : (Nat.blt 1 (Nat.gcd (Nat.add (Nat.mul 2 (Nat.add lo (Nat.add (Nat.mul b ((i - lo) / b))
      ((i - lo) % b)))) 3) (Φ 88)) || w2 N wb wn (Nat.add (Nat.mul 2 (Nat.add lo
      (Nat.add (Nat.mul b ((i - lo) / b)) ((i - lo) % b)))) 3)) = true := by
    have := γ _ _ h1 ((i - lo) % b) (Nat.mod_lt _ hb)
    simpa only [δ] using this
  have e : Nat.add (Nat.mul 2 (Nat.add lo (Nat.add (Nat.mul b ((i - lo) / b))
      ((i - lo) % b)))) 3 = 2 * i + 3 := by
    show 2 * (lo + (b * ((i - lo) / b) + (i - lo) % b)) + 3 = 2 * i + 3
    rw [Nat.div_add_mod]
    omega
  rwa [e] at h2

/-! ### Assembly -/

lemma Δ {n r w y : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (hn : n = r ^ w * y) (hw : 0 < w)
    (hy : ¬ r ∣ y) (hy0 : y ≠ 0)
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3])
    (hk : ¬ ε y ≡ 2 [MOD r ^ 3]) : False := by
  have := hb r hr h5 (by rw [hn]; exact (dvd_pow_self r hw.ne').mul_right y)
  rw [Γ hr hn hy hy0, ← α1] at this
  exact hk this

lemma ε3 {n : ℕ} (h : sv n = true)
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) : False := by
  unfold sv at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
    have h' := Nat.eq_of_beq_eq_true h <;> subst h'
  · exact Δ (r := 37) (w := 1) (y := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact Δ (r := 937) (w := 1) (y := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact Δ (r := 53) (w := 2) (y := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact Δ (r := 23) (w := 1) (y := 2673) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact Δ (r := 37) (w := 1) (y := 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact Δ (r := 2917) (w := 1) (y := 243) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact Δ (r := 2917) (w := 1) (y := 729) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact Δ (r := 2543) (w := 1) (y := 787) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)

set_option maxHeartbeats 0 in
def ξ0 : β 1000000000 21 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ2 : η 1000000000 47 0 3 1 ([0, 1, 2, 3] ++ ([4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23])) = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε4 : ck 1000000000 47 0 3 1 [0, 1, 2, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε5 : ck 1000000000 47 0 3 1 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ3 : tl 1000000000 47 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ1 : β 1000000000 23 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ4 : tl 1000000000 53 0 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ5 : tl 1000000000 53 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ2 : β 1000000000 26 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ3 : β 1000000000 29 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ4 : β 1000000000 32 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ5 : β 1000000000 34 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ6 : η 1000000000 73 0 2 1 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]) = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε6 : ck 1000000000 73 0 2 1 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ7 : tl 1000000000 73 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ6 : β 1000000000 36 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ7 : β 1000000000 40 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ8 : β 1000000000 43 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ9 : β 1000000000 47 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο0 : β 1000000000 50 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο1 : β 1000000000 53 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο2 : β 1000000000 62 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο3 : β 1000000000 68 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο4 : β 1000000000 77 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο5 : β 1000000000 88 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο6 : β 1000000000 98 15 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ0 : β 1000000000 113 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ1 : β 1000000000 127 13 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ2 : β 1000000000 140 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ3 : β 1000000000 172 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ4 : β 1000000000 199 33 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ5 : β 1000000000 232 60 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ6 : β 1000000000 292 45 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ7 : β 1000000000 337 72 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ8 : β 1000000000 409 66 = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ9 : β 1000000000 475 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν0 : ψ 1000000000 9 10 499 10 251 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν1 : ψ 1000000000 9 10 3009 10 251 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν2 : ψ 1000000000 9 10 5519 10 251 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν3 : ψ 1000000000 9 10 8029 10 251 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν4 : ψ 1000000000 9 10 10539 10 251 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν5 : ψ 1000000000 9 10 13049 11 251 = true := by decide +kernel

lemma ο7 : ∀ v, v < 30 → RR 1000000000 47 v := by
  intro v hv
  have hp : Nat.Prime 47 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact α6 hp (by norm_num) θ2 (η6 ε4 (ε5))
  exact ο hp (by norm_num) θ3 v (by omega) (by omega)

lemma ο8 : ∀ v, v < 30 → RR 1000000000 53 v := by
  intro v hv
  have hp : Nat.Prime 53 := by norm_num
  rcases Nat.lt_or_ge v 1 with g0 | g0
  · exact ο hp (by norm_num) θ4 v (by omega) (by omega)
  exact ο hp (by norm_num) θ5 v (by omega) (by omega)

lemma ο9 : ∀ v, v < 30 → RR 1000000000 73 v := by
  intro v hv
  have hp : Nat.Prime 73 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact α6 hp (by norm_num) θ6 (ε6)
  exact ο hp (by norm_num) θ7 v (by omega) (by omega)

lemma K1 : ∀ i, 21 ≤ i → i < 499 → (2 * i + 3).Prime → ∀ v, v < 30 →
    RR 1000000000 (2 * i + 3) v := by
  intro i hlo hhi hp v hv
  rcases Nat.lt_or_ge i 22 with a0 | a0
  · exact α ξ0 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 23 with a1 | a1
  · have e : i = 22 := by omega
    subst e
    exact ο7 v hv
  rcases Nat.lt_or_ge i 25 with a2 | a2
  · exact α ξ1 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 26 with a3 | a3
  · have e : i = 25 := by omega
    subst e
    exact ο8 v hv
  rcases Nat.lt_or_ge i 29 with a4 | a4
  · exact α ξ2 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 32 with a5 | a5
  · exact α ξ3 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 34 with a6 | a6
  · exact α ξ4 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 35 with a7 | a7
  · exact α ξ5 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 36 with a8 | a8
  · have e : i = 35 := by omega
    subst e
    exact ο9 v hv
  rcases Nat.lt_or_ge i 40 with a9 | a9
  · exact α ξ6 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 43 with a10 | a10
  · exact α ξ7 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 47 with a11 | a11
  · exact α ξ8 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 50 with a12 | a12
  · exact α ξ9 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 53 with a13 | a13
  · exact α ο0 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 62 with a14 | a14
  · exact α ο1 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 68 with a15 | a15
  · exact α ο2 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 77 with a16 | a16
  · exact α ο3 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 88 with a17 | a17
  · exact α ο4 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 98 with a18 | a18
  · exact α ο5 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 113 with a19 | a19
  · exact α ο6 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 127 with a20 | a20
  · exact α κ0 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 140 with a21 | a21
  · exact α κ1 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 172 with a22 | a22
  · exact α κ2 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 199 with a23 | a23
  · exact α κ3 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 232 with a24 | a24
  · exact α κ4 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 292 with a25 | a25
  · exact α κ5 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 337 with a26 | a26
  · exact α κ6 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 409 with a27 | a27
  · exact α κ7 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 475 with a28 | a28
  · exact α κ8 i (by omega) (by omega) hp v hv
  exact α κ9 i (by omega) (by omega) hp v hv

lemma K2 : ∀ i, 499 ≤ i → i < 15810 →
    (Nat.blt 1 (Nat.gcd (2 * i + 3) (Φ 88)) || w2 1000000000 9 10 (2 * i + 3)) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 3009 with b0 | b0
  · exact κ ν0 (by norm_num) i (by omega) (by omega)
  rcases Nat.lt_or_ge i 5519 with b1 | b1
  · exact κ ν1 (by norm_num) i (by omega) (by omega)
  rcases Nat.lt_or_ge i 8029 with b2 | b2
  · exact κ ν2 (by norm_num) i (by omega) (by omega)
  rcases Nat.lt_or_ge i 10539 with b3 | b3
  · exact κ ν3 (by norm_num) i (by omega) (by omega)
  rcases Nat.lt_or_ge i 13049 with b4 | b4
  · exact κ ν4 (by norm_num) i (by omega) (by omega)
  exact κ ν5 (by norm_num) i (by omega) (by omega)

lemma ν6 {n p v m : ℕ} (hN : n < 1000000000) (hodd : n % 2 = 1)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hmin : ∀ d, 2 ≤ d → d ∣ n → p ≤ d) (hsq : p * p ≤ n)
    (hsplit : p ^ v * m = n) (hv1 : 0 < v) (hpm : ¬ p ∣ m) (hm1 : 1 < m)
    (hda : ∀ d ∈ Nat.digits p m, 2 * d < p)
    (hca : ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p]) (hc1 : 43 < p)
    (ha : ∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p]))
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) : False := by
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hpU : p < 31623 := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    omega
  have hmo : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have : (p ^ v * m) % 2 = 0 := by simp [Nat.mul_mod, h]
      rw [hsplit] at this
      omega
    · exact h
  have hmn : m ∣ n := Dvd.intro_left _ hsplit
  have hpe : 2 * ((p - 3) / 2) + 3 = p := by omega
  rcases Nat.lt_or_ge p 1001 with hsmall | hbig
  · have hv30 : v - 1 < 30 := by
      have h2 : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
      have h3 : p ^ v ≤ n := by
        rw [← hsplit]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have h4 : 2 ^ v < 2 ^ 30 := by
        have : (1000000000 : ℕ) < 2 ^ 30 := by norm_num
        omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h4
      omega
    have e2 : v - 1 + 1 = v := by omega
    have hR := K1 ((p - 3) / 2) (by omega) (by omega) (by rw [hpe]; exact hp) (v - 1) hv30
    rw [hpe] at hR
    obtain ⟨c, hc, hl⟩ := hR m (by rw [e2, hsplit]; exact hN) (by omega) hda hca
    rw [e2] at hl
    have hrough : Nat.gcd m (Φ ((p - 3) / 2)) = 1 := by
      by_contra hg
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hg
      have h1 := Θ hr _ (hrd.trans (Nat.gcd_dvd_right _ _))
      have h2 := hmin r hr.two_le ((hrd.trans (Nat.gcd_dvd_left _ _)).trans hmn)
      omega
    rcases γ0 hl hc (by rw [hsplit]; exact hN)
      (fun h => hpm (Nat.dvd_of_mod_eq_zero h)) (by omega) hm1 hrough with hs | ⟨r, hr⟩
    · rw [hsplit] at hs
      exact ε3 hs hb
    · rw [hsplit] at hr
      obtain ⟨hrp, hrn, hrb⟩ := β9 (by omega) hr
      exact hrb (ha r hrp hrn)
  · have hp3' : 1000000000 < p * p * p := by
      have h1 := Nat.mul_le_mul hbig hbig
      have h2 := Nat.mul_le_mul h1 hbig
      omega
    have hge : ∀ d, 2 ≤ d → d ∣ m → p ≤ d := fun d η hdm => hmin d η (hdm.trans hmn)
    have hmp : p ≤ m := hge m (by omega) dvd_rfl
    have hv' : v = 1 := by
      by_contra hc
      have h3 : p ^ 2 ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
      have h4 : p ^ 2 * p ≤ p ^ v * m := Nat.mul_le_mul h3 hmp
      rw [hsplit, sq] at h4
      omega
    subst hv'
    rw [pow_one] at hsplit
    have hmq : m.Prime := by
      by_contra hc
      have h2 := Nat.minFac_sq_le_self (by omega) hc
      have h3 : p ≤ m.minFac := hge _ (Nat.minFac_prime (by omega)).two_le (Nat.minFac_dvd m)
      have h4 : p * p ≤ m := by
        rw [sq] at h2
        exact (Nat.mul_le_mul h3 h3).trans h2
      have h5 : p * (p * p) ≤ p * m := Nat.mul_le_mul_left p h4
      rw [hsplit, ← mul_assoc] at h5
      omega
    have hn2 : n = m ^ 1 * p := by rw [pow_one, mul_comm, hsplit]
    have hmp' : m ≠ p := fun h => hpm (h ▸ dvd_rfl)
    have hpm2 : ¬ m ∣ p := fun h => hmp' ((Nat.prime_dvd_prime_iff_eq hmq hp).mp h)
    have hlt : p < m := lt_of_le_of_ne hmp (Ne.symm hmp')
    obtain ⟨hdq, -⟩ := ha m hmq hmn
    rw [Γ hmq hn2 hpm2 hp.ne_zero, Nat.digits_of_lt m p hp.ne_zero hlt] at hdq
    have h2p : 2 * p < m := hdq p (List.mem_singleton_self p)
    have hbq := hb m hmq (by omega) hmn
    rw [Γ hmq hn2 hpm2 hp.ne_zero] at hbq
    have hdv : m ^ 2 ∣ Nat.centralBinom p - 2 :=
      (pow_dvd_pow m (by norm_num)).trans
        ((Nat.modEq_iff_dvd' (Nat.two_le_centralBinom p hp.pos)).mp hbq.symm)
    have k := K2 ((p - 3) / 2) (by omega) (by omega)
    rw [hpe, γ3 hp (by omega), Bool.false_or] at k
    have hmU : m < 999001 := by
      have h1 : 1001 * m ≤ p * m := Nat.mul_le_mul_right m hbig
      omega
    refine ε2 k hp hmq hmp' (by rw [hsplit]; exact hN) ?_ hdv
    rcases Nat.lt_or_ge m 2048 with c0 | c0
    · exact ⟨0, by norm_num, by norm_num; omega, by norm_num; omega⟩
    rcases Nat.lt_or_ge m 4096 with c1 | c1
    · exact ⟨1, by norm_num, by norm_num; omega, by norm_num; omega⟩
    rcases Nat.lt_or_ge m 8192 with c2 | c2
    · exact ⟨2, by norm_num, by norm_num; omega, by norm_num; omega⟩
    rcases Nat.lt_or_ge m 16384 with c3 | c3
    · exact ⟨3, by norm_num, by norm_num; omega, by norm_num; omega⟩
    rcases Nat.lt_or_ge m 32768 with c4 | c4
    · exact ⟨4, by norm_num, by norm_num; omega, by norm_num; omega⟩
    rcases Nat.lt_or_ge m 65536 with c5 | c5
    · exact ⟨5, by norm_num, by norm_num; omega, by norm_num; omega⟩
    rcases Nat.lt_or_ge m 131072 with c6 | c6
    · exact ⟨6, by norm_num, by norm_num; omega, by norm_num; omega⟩
    rcases Nat.lt_or_ge m 262144 with c7 | c7
    · exact ⟨7, by norm_num, by norm_num; omega, by norm_num; omega⟩
    rcases Nat.lt_or_ge m 524288 with c8 | c8
    · exact ⟨8, by norm_num, by norm_num; omega, by norm_num; omega⟩
    exact ⟨9, by norm_num, by norm_num; omega, by norm_num; omega⟩

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro n oddn h1 hN np hc1 ha hb
  have hn0 : n ≠ 0 := by omega
  have hodd : n % 2 = 1 := Nat.odd_iff.mp oddn
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  have hnp : ¬ n.Prime := fun h => np h.isPrimePow
  have hsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at this
  have hp3 : 3 ≤ n.minFac := by
    have h2 := hp.two_le
    rcases Nat.eq_or_lt_of_le h2 with h | h
    · rw [← h] at hpn
      omega
    · exact h
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n n.minFac
  have hv1 : 0 < n.factorization n.minFac := hp.factorization_pos_of_dvd hn0 hpn
  have hpm : ¬ n.minFac ∣ n / n.minFac ^ n.factorization n.minFac := Nat.not_dvd_ordCompl hp hn0
  obtain ⟨hda, hca⟩ := ha n.minFac hp hpn
  have hm1 : 1 < n / n.minFac ^ n.factorization n.minFac := by
    by_contra hc
    have hm0 : n / n.minFac ^ n.factorization n.minFac ≠ 0 := by
      intro h
      rw [h, mul_zero] at hsplit
      omega
    have : n / n.minFac ^ n.factorization n.minFac = 1 :=
      Nat.le_antisymm (not_lt.mp hc) (Nat.pos_of_ne_zero hm0)
    rw [this, mul_one] at hsplit
    exact np ((isPrimePow_nat_iff n).mpr ⟨_, _, hp, hv1, hsplit⟩)
  exact ν6 hN hodd hp hp3 (fun d η hdn => Nat.minFac_le_of_dvd η hdn) hsq hsplit hv1
    hpm hm1 hda hca hc1 ha hb
