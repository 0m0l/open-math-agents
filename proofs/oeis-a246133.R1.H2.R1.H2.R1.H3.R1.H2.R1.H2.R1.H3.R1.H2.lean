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
def θ : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

def ξ (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun k b => b && f k)

def γ1 (f : ℕ → Bool) : ℕ → Bool := Nat.rec false (fun k b => f k || b)

/-- evaluate `x` first, then apply `f` -/
def ρ (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

def α5 (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

/-- the central binomials at the multiples of 512, in increasing order -/
def τ6 : ℕ → ℕ := Nat.rec 1 (fun k w => α5 w fun _ => θ (Nat.mul 512 (Nat.succ k)))

/-- `cb d`, reached in steps of at most 512 -/
def γ9 (d : ℕ) : ℕ := α5 (τ6 (Nat.div d 512)) fun _ => θ d

/-- `pr j k` is the product of `k + 2 t` for `t < 2 ^ j` -/
def Ψ : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k) (fun j g k => Nat.mul (g k) (g (Nat.add k (Nat.pow 2 (Nat.succ j)))))

/-- product of the odd numbers 3, 5, ..., 2K+1 -/
def dd : ℕ → ℕ := Nat.rec 1 (fun i a => Nat.mul a (Nat.add (Nat.mul 2 i) 3))

/-- divide `x` by `r` while possible -/
def τ (r : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun x => x) (fun _ g x => bif Nat.beq (Nat.mod x r) 0 then g (Nat.div x r) else x)

def κ4 (r : ℕ) (g : ℕ → ℕ → Bool) (x c : ℕ) : Bool :=
  ρ x fun x => ρ c fun c =>
    bif Nat.beq x 0 then !(Nat.beq (Nat.mod c r) (Nat.mod 2 r))
    else bif Nat.ble r (Nat.mul 2 (Nat.mod x r)) then true
    else g (Nat.div x r) (Nat.mod (Nat.mul c (γ9 (Nat.mod x r))) r)

/-- base `r` digit test on `x`: true means a digit is too big or the digit product is not 2 -/
def dg (r : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => false) (fun _ g => κ4 r g)

/-- `n` fails the digit test at `r`; the first digit often decides -/
def κ5 (r n : ℕ) : Bool :=
  bif Nat.ble r (Nat.mul 2 (Nat.mod (Nat.div n r) r)) then true
  else ρ (τ r 27 n) fun y => !(Nat.beq (Nat.mod y r) 0) && dg r 27 y 1

def κ6 (x : ℕ) (g : ℕ → Bool) (d : ℕ) : Bool :=
  ρ d fun d => Nat.blt x (Nat.mul d d) || (!(Nat.beq (Nat.mod x d) 0) && g (Nat.add d 2))

/-- no odd divisor `e` of `x` with `d ≤ e` and `e * e ≤ x` -/
def nd (x : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun _ => false) (fun _ g => κ6 x g)

def κ7 (x : ℕ) : Bool :=
  Nat.beq (Nat.mod x 2) 1 && Nat.ble 3 x &&
    (bif Nat.ble x 257 then nd x 10 3
     else bif Nat.blt x 67081 then Nat.beq (Nat.gcd x (Ψ 7 3)) 1
     else Nat.blt x 1073938441 && Nat.beq (Nat.gcd x (Ψ 14 3)) 1)

def υ (n r : ℕ) : Bool := κ7 r && Nat.beq (Nat.mod n r) 0 && κ5 r n

/-- least odd number from `k` on in the tree with a common factor with `m` -/
def fs (m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k)
    (fun j g k => bif Nat.beq (Nat.gcd m (Ψ j k)) 1 then g (Nat.add k (Nat.pow 2 (Nat.succ j)))
      else g k)

def κ8 (n : ℕ) (g : ℕ → ℕ → Bool) (m d : ℕ) : Bool :=
  ρ m fun m => ρ d fun d =>
    bif Nat.blt m (Nat.mul d d) then υ n m
    else bif Nat.beq (Nat.mod m d) 0 then (υ n d || g (Nat.div m d) d)
    else g m (Nat.add d 2)

/-- plain trial division, the fallback -/
def tr (n : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => false) (fun _ g => κ8 n g)

/-- a likely least prime factor of `m`: four small tests, then the product tree -/
def fq (m : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod m 5) 0 then 5 else bif Nat.beq (Nat.mod m 7) 0 then 7
  else bif Nat.beq (Nat.mod m 11) 0 then 11 else bif Nat.beq (Nat.mod m 13) 0 then 13
  else bif Nat.beq (Nat.gcd m (Ψ 14 3)) 1 then m
  else bif Nat.beq (Nat.gcd m (Ψ 6 3)) 1 then fs m 14 3 else fs m 6 3

/-- search a prime factor of `m` at which `n` fails the digit test -/
def sr (n m : ℕ) : Bool := (ρ (fq m) fun r => υ n r) || tr n 10000 m 3

def sv (n : ℕ) : Bool :=
  Nat.beq n 333 || Nat.beq n 27173 || Nat.beq n 30899 || Nat.beq n 61479 || Nat.beq n 115625 ||
  Nat.beq n 708831 || Nat.beq n 2126493 || Nat.beq n 2001341

def δ0 (N p P m : ℕ) : Bool :=
  ρ m fun m =>
    Nat.beq (Nat.mod m 2) 0 || Nat.ble N (Nat.mul P m) || Nat.beq (Nat.mod m p) 0 || Nat.ble m 1 ||
    !(Nat.beq (Nat.gcd m (dd (Nat.div (Nat.sub p 3) 2))) 1) ||
    ρ (Nat.mul P m) fun n => sr n m || sv n

def ο (N p P m c : ℕ) : Bool :=
  bif Nat.beq (Nat.mod c p) (Nat.mod 2 p) then δ0 N p P m else true

def Ξ (T c : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 24 c)) 16777216

def τ8 (p d T : ℕ) : ℕ :=
  α5 T fun T => α5 (Nat.mod (Nat.mul 2 (Nat.pow (Nat.mod (θ d) p) (Nat.sub p 2))) p) fun u =>
    α5 (Ξ T u) fun r =>
      Nat.add T (Nat.shiftLeft
        (bif Nat.beq r 0 then Nat.succ d
         else bif Nat.blt r 4096 then Nat.mul 4096 (Nat.succ d)
         else Nat.sub 16777215 r) (Nat.mul 24 u))

/-- row `u` lists the digits `d` with `u * C(2d,d) = 2` mod `p`: `d + 1`, or two of them in two
fields of 12 bits, or 16777215 when there are more -/
def tb (p : ℕ) : ℕ → ℕ := Nat.rec 0 (fun d T => τ8 p d T)

/-- every digit up to `h` is in the row it belongs to -/
def vt (p h : ℕ) : Bool :=
  ξ (fun d => ρ (Nat.mod (θ d) p) fun x =>
    ρ (Nat.mod (Nat.mul 2 (Nat.pow x (Nat.sub p 2))) p) fun u =>
      !(Nat.beq x 0) && Nat.beq (Nat.mod (Nat.mul u x) p) (Nat.mod 2 p) &&
      (ρ (Ξ (tb p (Nat.succ h)) u) fun r =>
        Nat.beq r 16777215 || Nat.beq (Nat.mod r 4096) (Nat.succ d) ||
          Nat.beq (Nat.div r 4096) (Nat.succ d))) (Nat.succ h)

def lf (N p P pre c x : ℕ) : Bool :=
  bif Nat.beq x 0 then true
  else ο N p P (Nat.add (Nat.mul pre p) (Nat.sub x 1))
    (Nat.mod (Nat.mul c (Nat.mod (θ (Nat.sub x 1)) p)) p)

/-- last digit: only the digits in the row of `c` can give digit product 2 -/
def α7 (N p h P pre c : ℕ) : Bool :=
  ρ (Ξ (tb p (Nat.succ h)) (Nat.mod c p)) fun e =>
    bif Nat.beq e 0 then true
    else bif Nat.beq e 16777215 then
      ξ (fun d => ο N p P (Nat.add (Nat.mul pre p) d)
        (Nat.mod (Nat.mul c (Nat.mod (θ d) p)) p)) (Nat.succ h)
    else lf N p P pre c (Nat.mod e 4096) && lf N p P pre c (Nat.div e 4096)

def γ3 (N p h P : ℕ) (g : ℕ → ℕ → Bool) (L pre c : ℕ) : Bool :=
  ρ pre fun pre => Nat.ble N (Nat.mul P (Nat.mul pre (Nat.pow p (Nat.succ (Nat.succ L))))) ||
    ρ c fun c => ξ (fun d =>
      g (Nat.add (Nat.mul pre p) d) (Nat.mod (Nat.mul c (Nat.mod (θ d) p)) p)) (Nat.succ h)

/-- all `m` with prefix `pre` and `L + 1` further digits at most `h` pass `leaf` -/
def β5 (N p h P : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun pre c => α7 N p h P pre c) (fun L g => γ3 N p h P g L)

/-- least `k` with `N ≤ P * p ^ (k + 1)` -/
def kd (N P p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k)
    (fun _ g k => bif Nat.ble N (Nat.mul P (Nat.pow p (Nat.succ k))) then k else g (Nat.succ k))

def α8 (N p v : ℕ) : Bool :=
  ρ (Nat.pow p (Nat.succ v)) fun P =>
    Nat.ble N P || ρ (kd N P p 27 0) fun k =>
      Nat.ble N (Nat.mul P (Nat.pow p (Nat.succ k))) && β5 N p (Nat.div (Nat.sub p 1) 2) P k 0 1

/-- the digit product as the generation computes it -/
def pd (p m : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | L + 1, c => pd p m L (c * (θ (m / p ^ L % p) % p) % p)

/-- the trees below the prefixes in `l` (each with `J` digits), `L + 1` digits further down -/
def β (N p v L J : ℕ) (l : List ℕ) : Bool :=
  ρ (Nat.pow p (Nat.succ v)) fun P =>
    l.all fun pre => β5 N p (Nat.div (Nat.sub p 1) 2) P L pre (pd p pre J 1)

/-- the list `l` holds every `J`-digit prefix with digits below `p / 2` -/
def κ9 (p J : ℕ) (l : List ℕ) : Bool :=
  ξ (fun pre => !(ξ (fun j => Nat.blt (Nat.mul 2 (Nat.mod (Nat.div pre (Nat.pow p j)) p)) p) J) ||
    l.elem pre) (Nat.pow p J)

def ε (N p v L J : ℕ) (l : List ℕ) : Bool :=
  vt p (Nat.div (Nat.sub p 1) 2) &&
  Nat.ble N (Nat.mul (Nat.pow p (Nat.succ v)) (Nat.pow p (Nat.add (Nat.succ L) J))) && κ9 p J l

/-- all `v` from `v0` on, whole trees -/
def Δ (N p v0 n : ℕ) : Bool :=
  vt p (Nat.div (Nat.sub p 1) 2) && ξ (fun v => α8 N p (Nat.add v v0)) n

/-- an odd divisor `d` with `d * d ≤ x` -/
def β6 (x : ℕ) : Bool :=
  γ1 (fun i => ρ (Nat.add (Nat.mul 2 i) 3) fun d =>
    Nat.ble (Nat.mul d d) x && Nat.beq (Nat.mod x d) 0) 15

def Φ (N lo n : ℕ) : Bool :=
  ξ (fun i => ρ (Nat.add (Nat.mul 2 (Nat.add lo i)) 3) fun p => β6 p || Δ N p 0 30) n

/-! ### Soundness of the loops -/

lemma κ (f : ℕ → Bool) : ∀ n, ξ f n = true → ∀ k < n, f k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    have h' : (ξ f n && f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h'.1 k hlt
    · exact h'.2

lemma α9 (f : ℕ → Bool) : ∀ n, (∀ k < n, f k = true) → ξ f n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show (ξ f n && f n) = true
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    rfl

lemma β7 (f : ℕ → Bool) : ∀ n, γ1 f n = true → ∃ k, f k = true := by
  intro n
  induction n with
  | zero => intro h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro h
    have h' : (f n || γ1 f n) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨n, h'⟩
    · exact ih h'

lemma η (x : ℕ) (f : ℕ → Bool) : ρ x f = f x := by cases x <;> rfl

lemma ν0 (x : ℕ) (f : ℕ → ℕ) : α5 x f = f x := by cases x <;> rfl

lemma ν1 (d : ℕ) : γ9 d = θ d := by
  unfold γ9
  rw [ν0]

lemma β0 : ∀ d, θ d = Nat.centralBinom d := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have h : θ (k + 1) = θ k * (4 * k + 2) / (k + 1) := rfl
    rw [h, ih]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have := Nat.succ_mul_centralBinom_succ k
    rw [mul_comm (Nat.centralBinom (k + 1)), this]
    ring

lemma ξ8 : ∀ j k, Ψ j k = ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) := by
  intro j
  induction j with
  | zero => intro k; simp [Ψ]
  | succ j ih =>
    intro k
    have e : Ψ (j + 1) k = Ψ j k * Ψ j (k + 2 ^ (j + 1)) := rfl
    rw [e, ih, ih, show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    ring

lemma ν2 {j k d : ℕ} (h1 : k ≤ d) (h2 : d < k + 2 * 2 ^ j) (h3 : d % 2 = k % 2) :
    d ∣ Ψ j k := by
  rw [ξ8]
  have ht : (d - k) / 2 ∈ Finset.range (2 ^ j) := by
    rw [Finset.mem_range]
    omega
  have := Finset.dvd_prod_of_mem (fun t => k + 2 * t) ht
  rwa [show k + 2 * ((d - k) / 2) = d by omega] at this

lemma α4 {r : ℕ} (hr : r.Prime) : ∀ K, r ∣ dd K → r ≤ 2 * K + 1 := by
  intro K
  induction K with
  | zero => intro h; exact absurd (Nat.dvd_one.mp h) hr.one_lt.ne'
  | succ K ih =>
    intro h
    have e : dd (K + 1) = dd K * (2 * K + 3) := rfl
    rw [e] at h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · have := ih h
      omega
    · have := Nat.le_of_dvd (by omega) h
      omega

lemma β1 (r : ℕ) : ∀ f x, ∃ w, x = r ^ w * τ r f x := by
  intro f
  induction f with
  | zero => intro x; exact ⟨0, by rw [pow_zero, one_mul]; rfl⟩
  | succ f ih =>
    intro x
    have h : τ r (f + 1) x = bif Nat.beq (Nat.mod x r) 0 then τ r f (x / r) else x := rfl
    rw [h]
    cases hb : Nat.beq (Nat.mod x r) 0
    · exact ⟨0, by simp⟩
    · obtain ⟨w, hw⟩ := ih (x / r)
      have hx : x % r = 0 := Nat.eq_of_beq_eq_true hb
      refine ⟨w + 1, ?_⟩
      rw [cond_true]
      calc x = r * (x / r) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
        _ = r * (r ^ w * τ r f (x / r)) := by rw [← hw]
        _ = _ := by ring

lemma α1 {r n w y : ℕ} (hr : r.Prime) (hn : n = r ^ w * y) (hy : ¬ r ∣ y) (hy0 : y ≠ 0) :
    n / r ^ n.factorization r = y := by
  subst hn
  have hf : (r ^ w * y).factorization r = w := by
    rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hy0, Nat.Prime.factorization_pow hr]
    simp [Nat.factorization_eq_zero_of_not_dvd hy]
  rw [hf, Nat.mul_div_cancel_left _ (pow_pos hr.pos w)]

lemma δ2 (r : ℕ) (hr : 1 < r) : ∀ f x c, dg r f x c = true →
    (∀ d ∈ Nat.digits r x, 2 * d < r) →
    ¬ (c * ((Nat.digits r x).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  intro f
  induction f with
  | zero => intro x c h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro x c h ε
    have e : dg r (f + 1) x c = κ4 r (dg r f) x c := rfl
    rw [e] at h
    unfold κ4 at h
    simp only [η] at h
    cases h0 : Nat.beq x 0 <;> simp only [h0, cond_true, cond_false] at h
    · have hx : 0 < x := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h0)
      rw [Nat.digits_def' hr hx] at ε ⊢
      cases h1 : Nat.ble r (Nat.mul 2 (Nat.mod x r)) <;> simp only [h1, cond_true, cond_false] at h
      · have := ih _ _ h (fun d hd' => ε d (List.mem_cons_of_mem _ hd'))
        intro hc
        apply this
        rw [List.map_cons, List.prod_cons] at hc
        have e2 : Nat.mod (Nat.mul c (γ9 (Nat.mod x r))) r = c * Nat.centralBinom (x % r) % r := by
          rw [← β0, ← ν1]; rfl
        rw [e2]
        refine Nat.ModEq.trans ?_ hc
        rw [← mul_assoc]
        exact (Nat.mod_modEq _ _).mul_right _
      · have h2 : r ≤ 2 * (x % r) := Nat.le_of_ble_eq_true h1
        have := ε (x % r) List.mem_cons_self
        omega
    · have hx : x = 0 := Nat.eq_of_beq_eq_true h0
      subst hx
      intro hc
      rw [Nat.digits_zero, List.map_nil, List.prod_nil, mul_one] at hc
      rw [Bool.not_eq_true'] at h
      exact Nat.ne_of_beq_eq_false h hc

lemma γ4 {r n : ℕ} (hr : r.Prime) (hn : 0 < n) (ε : r ∣ n) (h : κ5 r n = true) :
    ¬ ((∀ d ∈ Nat.digits r (n / r ^ n.factorization r), 2 * d < r) ∧
      ((Nat.digits r (n / r ^ n.factorization r)).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  unfold κ5 at h
  cases hq : Nat.ble r (Nat.mul 2 (Nat.mod (Nat.div n r) r))
  · rw [hq, cond_false] at h
    simp only [η, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [Bool.not_eq_true'] at h1
    obtain ⟨w, hw⟩ := β1 r 27 n
    have hy : ¬ r ∣ τ r 27 n := fun hd' =>
      Nat.ne_of_beq_eq_false h1 (Nat.mod_eq_zero_of_dvd hd')
    have hy0 : τ r 27 n ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hw
      omega
    rw [α1 hr hw hy hy0]
    rintro ⟨ha, hb⟩
    exact δ2 r hr.one_lt 27 _ 1 h2 ha (by rwa [one_mul])
  · have h2 : r ≤ 2 * (n / r % r) := Nat.le_of_ble_eq_true hq
    have hpos := hr.pos
    have hy : ¬ r ∣ n / r := fun hd' => by
      have h3 := Nat.mod_eq_zero_of_dvd hd'
      omega
    have hy0 : n / r ≠ 0 := by
      intro h0
      rw [h0, Nat.zero_mod] at h2
      omega
    have hn' : n = r ^ 1 * (n / r) := by rw [pow_one, Nat.mul_div_cancel' ε]
    rw [α1 hr hn' hy hy0]
    rintro ⟨ha, -⟩
    have := ha (n / r % r) (by
      rw [Nat.digits_def' hr.one_lt (Nat.pos_of_ne_zero hy0)]
      exact List.mem_cons_self)
    omega

lemma δ3 (x : ℕ) : ∀ f d, nd x f d = true →
    ∀ e, d ≤ e → e % 2 = d % 2 → e * e ≤ x → ¬ e ∣ x := by
  intro f
  induction f with
  | zero => intro d h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro d h e hde hpar hsq hdiv
    have E : nd x (f + 1) d = κ6 x (nd x f) d := rfl
    rw [E] at h
    unfold κ6 at h
    simp only [η, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have h3 : x < d * d := Nat.le_of_ble_eq_true h
      have := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · rw [Bool.not_eq_true'] at h1
        exact Nat.ne_of_beq_eq_false h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 2) h2 e (by omega) (by omega) hsq hdiv

lemma γ5 {x : ℕ} (h : κ7 x = true) : x.Prime := by
  unfold κ7 at h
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
  have key : ∀ j B, x < (B + 2) * (B + 2) → B + 2 = 3 + 2 * 2 ^ j → Nat.gcd x (Ψ j 3) = 1 →
      False := by
    intro j B hlt hB hg
    have hlt2 : x.minFac < B + 2 := by
      by_contra hc
      have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
      omega
    have hdv : x.minFac ∣ Ψ j 3 := ν2 hm3 (by omega) (by omega)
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
    exact δ3 x 10 3 h3 x.minFac hm3 (by omega) hm hmd

lemma β8 {n r : ℕ} (hn : 0 < n) (h : υ n r = true) :
    r.Prime ∧ r ∣ n ∧ ¬ ((∀ d ∈ Nat.digits r (n / r ^ n.factorization r), 2 * d < r) ∧
      ((Nat.digits r (n / r ^ n.factorization r)).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  unfold υ at h
  simp only [Bool.and_eq_true] at h
  have hp := γ5 h.1.1
  have ε := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.1.2)
  exact ⟨hp, ε, γ4 hp hn ε h.2⟩

lemma δ4 (n : ℕ) : ∀ f m d, tr n f m d = true → ∃ r, υ n r = true := by
  intro f
  induction f with
  | zero => intro m d h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro m d h
    have e : tr n (f + 1) m d = κ8 n (tr n f) m d := rfl
    rw [e] at h
    unfold κ8 at h
    simp only [η] at h
    cases h1 : Nat.blt m (Nat.mul d d) <;> simp only [h1, cond_true, cond_false] at h
    · cases h2 : Nat.beq (Nat.mod m d) 0 <;>
        simp only [h2, cond_true, cond_false, Bool.or_eq_true] at h
      · exact ih _ _ h
      · rcases h with h | h
        · exact ⟨_, h⟩
        · exact ih _ _ h
    · exact ⟨_, h⟩

lemma δ5 {n m : ℕ} (h : sr n m = true) : ∃ r, υ n r = true := by
  unfold sr at h
  simp only [η, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact δ4 _ _ _ _ h

lemma β2 {N p P m c : ℕ} (h : c % p ≠ 2 % p) : ο N p P m c = true := by
  unfold ο
  cases hx : Nat.beq (Nat.mod c p) (Nat.mod 2 p)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hx) h

lemma β9 {N p P m c : ℕ} (h : ο N p P m c = true) (hc : c % p = 2 % p)
    (hN : P * m < N) (h1 : m % p ≠ 0) (h2 : m % 2 ≠ 0) (h3 : 1 < m)
    (h4 : Nat.gcd m (dd ((p - 3) / 2)) = 1) :
    sv (P * m) = true ∨ ∃ r, υ (P * m) r = true := by
  have hb : Nat.beq (Nat.mod c p) (Nat.mod 2 p) = true := by
    rw [show Nat.mod c p = Nat.mod 2 p from hc]
    exact Nat.beq_refl _
  unfold ο at h
  rw [hb, cond_true] at h
  unfold δ0 at h
  simp only [η, Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | (h | h)
  · exact absurd (Nat.eq_of_beq_eq_true h) h2
  · have : N ≤ P * m := Nat.le_of_ble_eq_true h
    omega
  · exact absurd (Nat.eq_of_beq_eq_true h) h1
  · have : m ≤ 1 := Nat.le_of_ble_eq_true h
    omega
  · rw [Bool.not_eq_true'] at h
    exact absurd h4 (Nat.ne_of_beq_eq_false h)
  · exact Or.inr (δ5 h)
  · exact Or.inl h

lemma Θ (p m : ℕ) : ∀ L c,
    pd p m L c ≡ c * ∏ i ∈ Finset.range L, Nat.centralBinom (m / p ^ i % p) [MOD p] := by
  intro L
  induction L with
  | zero => intro c; simp [pd, Nat.ModEq]
  | succ L ih =>
    intro c
    rw [pd, Finset.prod_range_succ, ← β0 (m / p ^ L % p)]
    refine (ih _).trans ?_
    have : c * (θ (m / p ^ L % p) % p) % p ≡ c * θ (m / p ^ L % p) [MOD p] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_left c)
    calc _ ≡ c * θ (m / p ^ L % p) *
          ∏ i ∈ Finset.range L, Nat.centralBinom (m / p ^ i % p) [MOD p] := this.mul_right _
      _ = _ := by ring

lemma δ6 {p h : ℕ} (hp : p.Prime) (hv : vt p h = true) {d c : ℕ} (ε : d ≤ h)
    (hc : (c % p * (θ d % p)) % p = 2 % p) :
    Ξ (tb p (h + 1)) (c % p) = 16777215 ∨ Ξ (tb p (h + 1)) (c % p) % 4096 = d + 1 ∨
      Ξ (tb p (h + 1)) (c % p) / 4096 = d + 1 := by
  unfold vt at hv
  have h0 := κ _ _ hv d (Nat.lt_succ_of_le ε)
  simp only [η, Bool.and_eq_true, Bool.or_eq_true] at h0
  obtain ⟨⟨hx, hu⟩, hr⟩ := h0
  rw [Bool.not_eq_true'] at hx
  have hx0 : θ d % p ≠ 0 := Nat.ne_of_beq_eq_false hx
  have hu' : (2 * (θ d % p) ^ (p - 2) % p * (θ d % p)) % p = 2 % p := Nat.eq_of_beq_eq_true hu
  have hcop : Nat.gcd p (θ d % p) = 1 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hdv => hx0 (Nat.eq_zero_of_dvd_of_lt hdv (Nat.mod_lt _ hp.pos)))
  have heq : c % p = 2 * (θ d % p) ^ (p - 2) % p := by
    have h1 : c % p * (θ d % p) ≡ 2 * (θ d % p) ^ (p - 2) % p * (θ d % p) [MOD p] :=
      Eq.trans hc hu'.symm
    have h3 : c % p % p = 2 * (θ d % p) ^ (p - 2) % p % p :=
      Nat.ModEq.cancel_right_of_coprime hcop h1
    rwa [Nat.mod_mod, Nat.mod_mod] at h3
  rw [heq]
  rcases hr with (hr | hr) | hr
  · exact Or.inl (Nat.eq_of_beq_eq_true hr)
  · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true hr))
  · exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true hr))

lemma α6 {N p P pre c x d : ℕ} (h : lf N p P pre c x = true) (hx : x = d + 1) :
    ο N p P (pre * p + d) (c * (θ d % p) % p) = true := by
  subst hx
  exact h

lemma β3 {N p h P pre c m : ℕ} (hp : p.Prime) (hv : vt p h = true)
    (hl : α7 N p h P pre c = true) (hm : m / p = pre) (ε : m % p ≤ h) :
    ο N p P m (c * (θ (m % p) % p) % p) = true := by
  by_cases hc : (c * (θ (m % p) % p) % p) % p = 2 % p
  swap
  · exact β2 hc
  have hc' : (c % p * (θ (m % p) % p)) % p = 2 % p :=
    ((Nat.mod_modEq c p).mul_right _).trans ((Nat.mod_modEq _ p).symm.trans hc)
  have hmm : pre * p + m % p = m := by
    rw [← hm]
    exact Nat.div_add_mod' m p
  have ts := δ6 hp hv ε hc'
  have key : ο N p P (pre * p + m % p) (c * (θ (m % p) % p) % p) = true := by
    unfold α7 at hl
    simp only [η] at hl
    cases h0 : Nat.beq (Ξ (tb p (Nat.succ h)) (Nat.mod c p)) 0
    · rw [h0, cond_false] at hl
      cases h1 : Nat.beq (Ξ (tb p (Nat.succ h)) (Nat.mod c p)) 16777215
      · rw [h1, cond_false, Bool.and_eq_true] at hl
        rcases ts with ts | ts | ts
        · exact absurd ts (Nat.ne_of_beq_eq_false h1)
        · exact α6 hl.1 ts
        · exact α6 hl.2 ts
      · rw [h1, cond_true] at hl
        exact κ _ _ hl (m % p) (Nat.lt_succ_of_le ε)
    · have he : Ξ (tb p (h + 1)) (c % p) = 0 := Nat.eq_of_beq_eq_true h0
      rw [he] at ts
      omega
  rwa [hmm] at key

lemma α2 {N p h P : ℕ} (hp : p.Prime) (hv : vt p h = true) :
    ∀ L pre c, β5 N p h P L pre c = true →
    ∀ m, m / p ^ (L + 1) = pre → P * m < N → (∀ i < L + 1, m / p ^ i % p ≤ h) →
    ο N p P m (pd p m (L + 1) c) = true := by
  intro L
  induction L with
  | zero =>
    intro pre c hg m hm _ ε
    have e : pd p m (0 + 1) c = c * (θ (m % p) % p) % p := by simp [pd]
    rw [e]
    rw [zero_add, pow_one] at hm
    have hd0 := ε 0 (by omega)
    rw [pow_zero, Nat.div_one] at hd0
    exact β3 hp hv hg hm hd0
  | succ L ih =>
    intro pre c hg m hm hN ε
    have e : β5 N p h P (L + 1) pre c = γ3 N p h P (β5 N p h P L) L pre c := rfl
    rw [e] at hg
    unfold γ3 at hg
    simp only [η, Bool.or_eq_true] at hg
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
    · have h1 := κ _ _ hg (m / p ^ (L + 1) % p)
        (Nat.lt_succ_of_le (ε (L + 1) (by omega)))
      exact ih (pre * p + m / p ^ (L + 1) % p) (c * (θ (m / p ^ (L + 1) % p) % p) % p) h1 m
        hdiv hN (fun i hi => ε i (by omega))

lemma Ω {p m : ℕ} (hp : 2 < p) (h : ∀ d ∈ Nat.digits p m, 2 * d < p) (i : ℕ) :
    2 * (m / p ^ i % p) < p := by
  rw [← Nat.getD_digits m i (by omega : 2 ≤ p)]
  by_cases hi : i < (Nat.digits p m).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

lemma γ6 (f : ℕ → ℕ) (hf : f 0 = 1) {p : ℕ} (hp : 1 < p) : ∀ k m, m < p ^ k →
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
def Γ (N p v : ℕ) : Prop :=
  ∀ m, p ^ (v + 1) * m < N → 0 < m → (∀ d ∈ Nat.digits p m, 2 * d < p) →
    ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p] →
    ∃ c, c % p = 2 % p ∧ ο N p (p ^ (v + 1)) m c = true

lemma α0 {p m k c : ℕ} (hp : 1 < p) (hm : m < p ^ k)
    (hc : ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p])
    (h : c ≡ ∏ i ∈ Finset.range k, Nat.centralBinom (m / p ^ i % p) [MOD p]) :
    c % p = 2 % p := by
  rw [← γ6 Nat.centralBinom Nat.centralBinom_zero hp k m hm] at h
  exact h.trans hc

lemma γ0 {N p v : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hv : vt p ((p - 1) / 2) = true)
    (h : α8 N p v = true) : Γ N p v := by
  intro m hN hm ε hc
  unfold α8 at h
  simp only [η, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hk, hg⟩
  · have h1 : N ≤ p ^ (v + 1) := Nat.le_of_ble_eq_true h
    have h2 : p ^ (v + 1) * 1 ≤ p ^ (v + 1) * m := Nat.mul_le_mul_left _ hm
    omega
  · have hk' : N ≤ p ^ (v + 1) * p ^ (kd N (p ^ (v + 1)) p 27 0 + 1) := Nat.le_of_ble_eq_true hk
    have hmk : m < p ^ (kd N (p ^ (v + 1)) p 27 0 + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hN hk')
    refine ⟨_, ?_, α2 hp hv _ 0 1 hg m (Nat.div_eq_of_lt hmk) hN
      (fun i _ => by have := Ω hp2 ε i; omega)⟩
    refine α0 hp.one_lt hmk hc ?_
    have h1 := Θ p m (kd N (p ^ (v + 1)) p 27 0 + 1) 1
    rwa [one_mul] at h1

lemma δ {N p v0 n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h : Δ N p v0 n = true) (v : ℕ)
    (h1 : v0 ≤ v) (h2 : v < v0 + n) : Γ N p v := by
  unfold Δ at h
  rw [Bool.and_eq_true] at h
  have h3 : α8 N p (Nat.add (v - v0) v0) = true := κ _ _ h.2 (v - v0) (by omega)
  have e : Nat.add (v - v0) v0 = v := Nat.sub_add_cancel h1
  rw [e] at h3
  exact γ0 hp hp2 h.1 h3

lemma γ7 {p J : ℕ} {l : List ℕ} (h : κ9 p J l = true) {pre : ℕ} (h1 : pre < p ^ J)
    (h2 : ∀ j < J, 2 * (pre / p ^ j % p) < p) : pre ∈ l := by
  unfold κ9 at h
  have h0 := κ _ _ h pre h1
  rw [Bool.or_eq_true] at h0
  rcases h0 with h0 | h0
  · rw [Bool.not_eq_true'] at h0
    have h3 : ξ (fun j => Nat.blt (Nat.mul 2 (Nat.mod (Nat.div pre (Nat.pow p j)) p)) p) J
        = true := α9 _ _ (fun j hj => Nat.ble_eq_true_of_le (h2 j hj))
    rw [h3] at h0
    exact absurd h0 (by decide)
  · exact List.elem_iff.mp h0

lemma α {N p v L J : ℕ} {l1 l2 : List ℕ} (h1 : β N p v L J l1 = true)
    (h2 : β N p v L J l2 = true) : β N p v L J (l1 ++ l2) = true := by
  unfold β at *
  simp only [η] at *
  rw [List.all_append, h1, h2]
  rfl

lemma γ {N p v L J : ℕ} {l : List ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hh : ε N p v L J l = true) (h : β N p v L J l = true) : Γ N p v := by
  intro m hN hm hd' hc
  unfold ε at hh
  simp only [Bool.and_eq_true] at hh
  obtain ⟨⟨hv, hk⟩, hcov⟩ := hh
  have hk' : N ≤ p ^ (v + 1) * p ^ (L + 1 + J) := Nat.le_of_ble_eq_true hk
  have hmk : m < p ^ (L + 1 + J) := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hN hk')
  have hdig := Ω hp2 hd'
  have hpre : m / p ^ (L + 1) ∈ l := by
    apply γ7 hcov
    · rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add, add_comm J]
      exact hmk
    · intro j _
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      exact hdig _
  unfold β at h
  simp only [η] at h
  have hg := List.all_eq_true.mp h _ hpre
  refine ⟨_, ?_, α2 hp hv L _ _ hg m rfl hN (fun i _ => by
    have := hdig i
    show m / p ^ i % p ≤ (p - 1) / 2
    omega)⟩
  refine α0 hp.one_lt hmk hc ?_
  have h1 := Θ p m (L + 1) (pd p (m / p ^ (L + 1)) J 1)
  have h2 := Θ p (m / p ^ (L + 1)) J 1
  rw [one_mul] at h2
  have e : ∏ j ∈ Finset.range J, Nat.centralBinom (m / p ^ (L + 1) / p ^ j % p) =
      ∏ j ∈ Finset.range J, Nat.centralBinom (m / p ^ (L + 1 + j) % p) :=
    Finset.prod_congr rfl (fun j _ => by rw [Nat.div_div_eq_div_mul, ← pow_add])
  rw [e] at h2
  rw [Finset.prod_range_add]
  refine h1.trans ?_
  rw [mul_comm (pd p (m / p ^ (L + 1)) J 1)]
  exact Nat.ModEq.mul_left _ h2

lemma γ8 {x : ℕ} (hx : x.Prime) : β6 x = false := by
  cases h : β6 x
  · rfl
  · exfalso
    unfold β6 at h
    obtain ⟨i, hi⟩ := β7 _ _ h
    simp only [η, Bool.and_eq_true] at hi
    have h1 : (2 * i + 3) * (2 * i + 3) ≤ x := Nat.le_of_ble_eq_true hi.1
    have h2 : (2 * i + 3) ∣ x := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hi.2)
    rcases (Nat.dvd_prime hx).mp h2 with h3 | h3
    · omega
    · rw [h3] at h1
      have := hx.two_le
      nlinarith

lemma ν {N lo n : ℕ} (h : Φ N lo n = true) (i : ℕ) (hi : lo ≤ i) (hi2 : i < lo + n)
    (hp : (2 * i + 3).Prime) : ∀ v, v < 30 → Γ N (2 * i + 3) v := by
  unfold Φ at h
  have h0 : (β6 (Nat.add (Nat.mul 2 (Nat.add lo (i - lo))) 3) ||
      Δ N (Nat.add (Nat.mul 2 (Nat.add lo (i - lo))) 3) 0 30) = true := by
    have := κ _ _ h (i - lo) (by omega)
    simpa only [η] using this
  have e : Nat.add (Nat.mul 2 (Nat.add lo (i - lo))) 3 = 2 * i + 3 := by
    show 2 * (lo + (i - lo)) + 3 = 2 * i + 3
    omega
  rw [e, γ8 hp, Bool.false_or] at h0
  intro v hv
  exact δ hp (by omega) h0 v (Nat.zero_le v) (by omega)

/-! ### The large primes: one squared-gcd test per prime and window -/

/-! ### Assembly -/

lemma ψ {n r w y : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (hn : n = r ^ w * y) (hw : 0 < w)
    (hy : ¬ r ∣ y) (hy0 : y ≠ 0)
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3])
    (hk : ¬ θ y ≡ 2 [MOD r ^ 3]) : False := by
  have := hb r hr h5 (by rw [hn]; exact (dvd_pow_self r hw.ne').mul_right y)
  rw [α1 hr hn hy hy0, ← β0] at this
  exact hk this

lemma δ7 {n : ℕ} (h : sv n = true)
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) : False := by
  unfold sv at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
    have h' := Nat.eq_of_beq_eq_true h <;> subst h'
  · exact ψ (r := 37) (w := 1) (y := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact ψ (r := 937) (w := 1) (y := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact ψ (r := 53) (w := 2) (y := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact ψ (r := 23) (w := 1) (y := 2673) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact ψ (r := 37) (w := 1) (y := 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact ψ (r := 2917) (w := 1) (y := 243) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact ψ (r := 2917) (w := 1) (y := 729) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact ψ (r := 2543) (w := 1) (y := 787) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)

set_option maxHeartbeats 0 in
def τ2 : ε 1000000000 7 0 7 2 ([0, 1] ++ ([2, 3] ++ ([7, 8] ++ ([9, 10] ++ ([14, 15] ++ ([16, 17] ++ ([21, 22] ++ ([23, 24])))))))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν3 : β 1000000000 7 0 7 2 [0, 1] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν4 : β 1000000000 7 0 7 2 [2, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν5 : β 1000000000 7 0 7 2 [7, 8] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν6 : β 1000000000 7 0 7 2 [9, 10] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν7 : β 1000000000 7 0 7 2 [14, 15] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν8 : β 1000000000 7 0 7 2 [16, 17] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν9 : β 1000000000 7 0 7 2 [21, 22] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ0 : β 1000000000 7 0 7 2 [23, 24] = true := by decide +kernel

set_option maxHeartbeats 0 in
def τ3 : ε 1000000000 7 1 7 1 ([0, 1] ++ ([2, 3])) = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ1 : β 1000000000 7 1 7 1 [0, 1] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ2 : β 1000000000 7 1 7 1 [2, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def τ4 : Δ 1000000000 7 2 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
def g3 : Φ 1000000000 3 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ9 : ε 1000000000 11 0 5 2 ([0, 1, 2, 3] ++ ([4, 5, 11, 12, 13] ++ ([14, 15, 16, 22, 23] ++ ([24, 25, 26, 27] ++ ([33, 34, 35, 36] ++ ([37, 38, 44, 45, 46] ++ ([47, 48, 49, 55, 56, 57, 58, 59, 60]))))))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ8 : β 1000000000 11 0 5 2 [0, 1, 2, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ9 : β 1000000000 11 0 5 2 [4, 5, 11, 12, 13] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε0 : β 1000000000 11 0 5 2 [14, 15, 16, 22, 23] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε1 : β 1000000000 11 0 5 2 [24, 25, 26, 27] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε2 : β 1000000000 11 0 5 2 [33, 34, 35, 36] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε3 : β 1000000000 11 0 5 2 [37, 38, 44, 45, 46] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε4 : β 1000000000 11 0 5 2 [47, 48, 49, 55, 56, 57, 58, 59, 60] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο0 : ε 1000000000 11 1 5 1 ([0, 1, 2, 3] ++ ([4, 5])) = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε5 : β 1000000000 11 1 5 1 [0, 1, 2, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε6 : β 1000000000 11 1 5 1 [4, 5] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο1 : Δ 1000000000 11 2 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο2 : ε 1000000000 13 0 5 2 ([0, 1] ++ ([2, 3] ++ ([4, 5] ++ ([6, 13] ++ ([14, 15, 16, 17, 18, 19, 26, 27, 28, 29, 30, 31, 32, 39, 40, 41, 42, 43, 44, 45, 52, 53, 54, 55, 56, 57, 58, 65, 66, 67, 68, 69, 70, 71, 78, 79, 80, 81, 82, 83, 84]))))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε7 : β 1000000000 13 0 5 2 [0, 1] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε8 : β 1000000000 13 0 5 2 [2, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε9 : β 1000000000 13 0 5 2 [4, 5] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η0 : β 1000000000 13 0 5 2 [6, 13] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η1 : β 1000000000 13 0 5 2 [14, 15, 16, 17, 18, 19, 26, 27, 28, 29, 30, 31, 32, 39, 40, 41, 42, 43, 44, 45, 52, 53, 54, 55, 56, 57, 58, 65, 66, 67, 68, 69, 70, 71, 78, 79, 80, 81, 82, 83, 84] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο3 : Δ 1000000000 13 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def g6 : Φ 1000000000 6 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο4 : ε 1000000000 17 0 4 2 ([0, 1, 2, 3, 4, 5, 6] ++ ([7, 8, 17, 18, 19, 20, 21] ++ ([22, 23, 24, 25, 34, 35, 36] ++ ([37, 38, 39, 40, 41, 42, 51, 52, 53, 54, 55, 56, 57, 58, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 102, 103, 104, 105, 106, 107, 108, 109, 110, 119, 120, 121, 122, 123, 124, 125, 126, 127, 136, 137, 138, 139, 140, 141, 142, 143, 144])))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def η2 : β 1000000000 17 0 4 2 [0, 1, 2, 3, 4, 5, 6] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η3 : β 1000000000 17 0 4 2 [7, 8, 17, 18, 19, 20, 21] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η4 : β 1000000000 17 0 4 2 [22, 23, 24, 25, 34, 35, 36] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η5 : β 1000000000 17 0 4 2 [37, 38, 39, 40, 41, 42, 51, 52, 53, 54, 55, 56, 57, 58, 59, 68, 69, 70, 71, 72, 73, 74, 75, 76, 85, 86, 87, 88, 89, 90, 91, 92, 93, 102, 103, 104, 105, 106, 107, 108, 109, 110, 119, 120, 121, 122, 123, 124, 125, 126, 127, 136, 137, 138, 139, 140, 141, 142, 143, 144] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο5 : Δ 1000000000 17 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο6 : ε 1000000000 19 0 4 2 ([0, 1, 2, 3, 4] ++ ([5, 6, 7, 8] ++ ([9, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180]))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def η6 : β 1000000000 19 0 4 2 [0, 1, 2, 3, 4] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η7 : β 1000000000 19 0 4 2 [5, 6, 7, 8] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η8 : β 1000000000 19 0 4 2 [9, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο7 : Δ 1000000000 19 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def g9 : Φ 1000000000 9 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο8 : ε 1000000000 23 0 4 1 ([0, 1] ++ ([2, 3] ++ ([4, 5] ++ ([6, 7, 8, 9, 10, 11])))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def η9 : β 1000000000 23 0 4 1 [0, 1] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ0 : β 1000000000 23 0 4 1 [2, 3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ1 : β 1000000000 23 0 4 1 [4, 5] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ2 : β 1000000000 23 0 4 1 [6, 7, 8, 9, 10, 11] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο9 : Δ 1000000000 23 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def τ9 : Φ 1000000000 11 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ0 : ε 1000000000 29 0 4 1 ([0] ++ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])) = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ3 : β 1000000000 29 0 4 1 [0] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ4 : β 1000000000 29 0 4 1 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ1 : Δ 1000000000 29 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ2 : ε 1000000000 31 0 3 2 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] ++ ([12, 13, 14, 15, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480])) = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ5 : β 1000000000 31 0 3 2 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ6 : β 1000000000 31 0 3 2 [12, 13, 14, 15, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ3 : Δ 1000000000 31 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def υ0 : Φ 1000000000 15 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ4 : ε 1000000000 37 0 3 1 ([0, 1, 2, 3, 4, 5, 6] ++ ([7, 8, 9, 10, 11, 12, 13] ++ ([14, 15, 16, 17, 18]))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ7 : β 1000000000 37 0 3 1 [0, 1, 2, 3, 4, 5, 6] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ8 : β 1000000000 37 0 3 1 [7, 8, 9, 10, 11, 12, 13] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ9 : β 1000000000 37 0 3 1 [14, 15, 16, 17, 18] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ5 : Δ 1000000000 37 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def υ1 : Φ 1000000000 18 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ6 : ε 1000000000 41 0 3 1 ([0, 1, 2, 3, 4] ++ ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20])) = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ0 : β 1000000000 41 0 3 1 [0, 1, 2, 3, 4] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ1 : β 1000000000 41 0 3 1 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ7 : Δ 1000000000 41 1 29 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ8 : ε 1000000000 43 0 3 1 ([0, 1, 2, 3, 4] ++ ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21])) = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ2 : β 1000000000 43 0 3 1 [0, 1, 2, 3, 4] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ3 : β 1000000000 43 0 3 1 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ρ9 : Δ 1000000000 43 1 29 = true := by decide +kernel

lemma R7 : ∀ v, v < 30 → Γ 1000000000 7 v := by
  intro v hv
  have hp : Nat.Prime 7 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) τ2 (α ν3 (α ν4 (α ν5 (α ν6 (α ν7 (α ν8 (α ν9 (ξ0))))))))
  rcases Nat.lt_or_ge v 2 with h1 | h1
  · have e : v = 1 := by omega
    subst e
    exact γ hp (by norm_num) τ3 (α ξ1 (ξ2))
  exact δ hp (by norm_num) τ4 v (by omega) (by omega)

lemma υ2 : ∀ v, v < 30 → Γ 1000000000 11 v := by
  intro v hv
  have hp : Nat.Prime 11 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ξ9 (α δ8 (α δ9 (α ε0 (α ε1 (α ε2 (α ε3 (ε4)))))))
  rcases Nat.lt_or_ge v 2 with h1 | h1
  · have e : v = 1 := by omega
    subst e
    exact γ hp (by norm_num) ο0 (α ε5 (ε6))
  exact δ hp (by norm_num) ο1 v (by omega) (by omega)

lemma υ3 : ∀ v, v < 30 → Γ 1000000000 13 v := by
  intro v hv
  have hp : Nat.Prime 13 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ο2 (α ε7 (α ε8 (α ε9 (α η0 (η1)))))
  exact δ hp (by norm_num) ο3 v (by omega) (by omega)

lemma υ4 : ∀ v, v < 30 → Γ 1000000000 17 v := by
  intro v hv
  have hp : Nat.Prime 17 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ο4 (α η2 (α η3 (α η4 (η5))))
  exact δ hp (by norm_num) ο5 v (by omega) (by omega)

lemma υ5 : ∀ v, v < 30 → Γ 1000000000 19 v := by
  intro v hv
  have hp : Nat.Prime 19 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ο6 (α η6 (α η7 (η8)))
  exact δ hp (by norm_num) ο7 v (by omega) (by omega)

lemma υ6 : ∀ v, v < 30 → Γ 1000000000 23 v := by
  intro v hv
  have hp : Nat.Prime 23 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ο8 (α η9 (α θ0 (α θ1 (θ2))))
  exact δ hp (by norm_num) ο9 v (by omega) (by omega)

lemma υ7 : ∀ v, v < 30 → Γ 1000000000 29 v := by
  intro v hv
  have hp : Nat.Prime 29 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ρ0 (α θ3 (θ4))
  exact δ hp (by norm_num) ρ1 v (by omega) (by omega)

lemma υ8 : ∀ v, v < 30 → Γ 1000000000 31 v := by
  intro v hv
  have hp : Nat.Prime 31 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ρ2 (α θ5 (θ6))
  exact δ hp (by norm_num) ρ3 v (by omega) (by omega)

lemma υ9 : ∀ v, v < 30 → Γ 1000000000 37 v := by
  intro v hv
  have hp : Nat.Prime 37 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ρ4 (α θ7 (α θ8 (θ9)))
  exact δ hp (by norm_num) ρ5 v (by omega) (by omega)

lemma ψ0 : ∀ v, v < 30 → Γ 1000000000 41 v := by
  intro v hv
  have hp : Nat.Prime 41 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ρ6 (α κ0 (κ1))
  exact δ hp (by norm_num) ρ7 v (by omega) (by omega)

lemma ψ1 : ∀ v, v < 30 → Γ 1000000000 43 v := by
  intro v hv
  have hp : Nat.Prime 43 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact γ hp (by norm_num) ρ8 (α κ2 (κ3))
  exact δ hp (by norm_num) ρ9 v (by omega) (by omega)

lemma K1 : ∀ i, 2 ≤ i → i < 21 → (2 * i + 3).Prime → ∀ v, v < 30 →
    Γ 1000000000 (2 * i + 3) v := by
  intro i hlo hhi hp v hv
  rcases Nat.lt_or_ge i 3 with a0 | a0
  · have e : i = 2 := by omega
    subst e
    exact R7 v hv
  rcases Nat.lt_or_ge i 4 with a1 | a1
  · exact ν g3 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 5 with a2 | a2
  · have e : i = 4 := by omega
    subst e
    exact υ2 v hv
  rcases Nat.lt_or_ge i 6 with a3 | a3
  · have e : i = 5 := by omega
    subst e
    exact υ3 v hv
  rcases Nat.lt_or_ge i 7 with a4 | a4
  · exact ν g6 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 8 with a5 | a5
  · have e : i = 7 := by omega
    subst e
    exact υ4 v hv
  rcases Nat.lt_or_ge i 9 with a6 | a6
  · have e : i = 8 := by omega
    subst e
    exact υ5 v hv
  rcases Nat.lt_or_ge i 10 with a7 | a7
  · exact ν g9 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 11 with a8 | a8
  · have e : i = 10 := by omega
    subst e
    exact υ6 v hv
  rcases Nat.lt_or_ge i 13 with a9 | a9
  · exact ν τ9 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 14 with a10 | a10
  · have e : i = 13 := by omega
    subst e
    exact υ7 v hv
  rcases Nat.lt_or_ge i 15 with a11 | a11
  · have e : i = 14 := by omega
    subst e
    exact υ8 v hv
  rcases Nat.lt_or_ge i 17 with a12 | a12
  · exact ν υ0 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 18 with a13 | a13
  · have e : i = 17 := by omega
    subst e
    exact υ9 v hv
  rcases Nat.lt_or_ge i 19 with a14 | a14
  · exact ν υ1 i (by omega) (by omega) hp v hv
  rcases Nat.lt_or_ge i 20 with a15 | a15
  · have e : i = 19 := by omega
    subst e
    exact ψ0 v hv
  have e : i = 20 := by omega
  subst e
  exact ψ1 v hv

lemma τ5 {n p v m : ℕ} (hN : n < 1000000000) (hodd : n % 2 = 1)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hmin : ∀ d, 2 ≤ d → d ∣ n → p ≤ d) (hsq : p * p ≤ n)
    (hsplit : p ^ v * m = n) (hv1 : 0 < v) (hpm : ¬ p ∣ m) (hm1 : 1 < m)
    (hda : ∀ d ∈ Nat.digits p m, 2 * d < p)
    (hca : ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p]) (hc1 : 5 < p) (hc2 : p ≤ 43)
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
  have hv30 : v - 1 < 30 := by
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
  have hrough : Nat.gcd m (dd ((p - 3) / 2)) = 1 := by
    by_contra hg
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hg
    have h1 := α4 hr _ (hrd.trans (Nat.gcd_dvd_right _ _))
    have h2 := hmin r hr.two_le ((hrd.trans (Nat.gcd_dvd_left _ _)).trans hmn)
    omega
  rcases β9 hl hc (by rw [hsplit]; exact hN)
    (fun h => hpm (Nat.dvd_of_mod_eq_zero h)) (by omega) hm1 hrough with hs | ⟨r, hr⟩
  · rw [hsplit] at hs
    exact δ7 hs hb
  · rw [hsplit] at hr
    obtain ⟨hrp, hrn, hrb⟩ := β8 (by omega) hr
    exact hrb (ha r hrp hrn)

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro n oddn h1 hN np hc1 hc2 ha hb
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
  exact τ5 hN hodd hp hp3 (fun d ε hdn => Nat.minFac_le_of_dvd ε hdn) hsq hsplit hv1
    hpm hm1 hda hca hc1 hc2 ha hb
