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
def γ : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

def θ (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun k b => b && f k)

/-- evaluate `x` first, then apply `f` -/
def ξ (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

def α1 (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

/-- the central binomials at the multiples of 512, in increasing order -/
def ο7 : ℕ → ℕ := Nat.rec 1 (fun k w => α1 w fun _ => γ (Nat.mul 512 (Nat.succ k)))

/-- `cb d`, reached in steps of at most 512 -/
def γ2 (d : ℕ) : ℕ := α1 (ο7 (Nat.div d 512)) fun _ => γ d

/-- `pr j k` is the product of `k + 2 t` for `t < 2 ^ j` -/
def Δ : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k) (fun j g k => Nat.mul (g k) (g (Nat.add k (Nat.pow 2 (Nat.succ j)))))

/-- product of the odd numbers 3, 5, ..., 2K+1 -/
def dd : ℕ → ℕ := Nat.rec 1 (fun i a => Nat.mul a (Nat.add (Nat.mul 2 i) 3))

/-- divide `x` by `r` while possible -/
def ο (r : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun x => x) (fun _ g x => bif Nat.beq (Nat.mod x r) 0 then g (Nat.div x r) else x)

def ε0 (r : ℕ) (g : ℕ → ℕ → Bool) (x c : ℕ) : Bool :=
  ξ x fun x => ξ c fun c =>
    bif Nat.beq x 0 then !(Nat.beq (Nat.mod c r) (Nat.mod 2 r))
    else bif Nat.ble r (Nat.mul 2 (Nat.mod x r)) then true
    else g (Nat.div x r) (Nat.mod (Nat.mul c (γ2 (Nat.mod x r))) r)

/-- base `r` digit test on `x`: true means a digit is too big or the digit product is not 2 -/
def dg (r : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => false) (fun _ g => ε0 r g)

/-- `n` fails the digit test at `r`; the first digit often decides -/
def ε1 (r n : ℕ) : Bool :=
  bif Nat.ble r (Nat.mul 2 (Nat.mod (Nat.div n r) r)) then true
  else ξ (ο r 27 n) fun y => !(Nat.beq (Nat.mod y r) 0) && dg r 27 y 1

def ε2 (x : ℕ) (g : ℕ → Bool) (d : ℕ) : Bool :=
  ξ d fun d => Nat.blt x (Nat.mul d d) || (!(Nat.beq (Nat.mod x d) 0) && g (Nat.add d 2))

/-- no odd divisor `e` of `x` with `d ≤ e` and `e * e ≤ x` -/
def nd (x : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun _ => false) (fun _ g => ε2 x g)

def ε3 (x : ℕ) : Bool :=
  Nat.beq (Nat.mod x 2) 1 && Nat.ble 3 x &&
    (bif Nat.ble x 257 then nd x 10 3
     else bif Nat.blt x 67081 then Nat.beq (Nat.gcd x (Δ 7 3)) 1
     else Nat.blt x 1073938441 && Nat.beq (Nat.gcd x (Δ 14 3)) 1)

def ρ (n r : ℕ) : Bool := ε3 r && Nat.beq (Nat.mod n r) 0 && ε1 r n

/-- least odd number from `k` on in the tree with a common factor with `m` -/
def fs (m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k)
    (fun j g k => bif Nat.beq (Nat.gcd m (Δ j k)) 1 then g (Nat.add k (Nat.pow 2 (Nat.succ j)))
      else g k)

def ε4 (n : ℕ) (g : ℕ → ℕ → Bool) (m d : ℕ) : Bool :=
  ξ m fun m => ξ d fun d =>
    bif Nat.blt m (Nat.mul d d) then ρ n m
    else bif Nat.beq (Nat.mod m d) 0 then (ρ n d || g (Nat.div m d) d)
    else g m (Nat.add d 2)

/-- plain trial division, the fallback -/
def tr (n : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => false) (fun _ g => ε4 n g)

/-- a likely least prime factor of `m`: four small tests, then the product tree -/
def fq (m : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod m 5) 0 then 5 else bif Nat.beq (Nat.mod m 7) 0 then 7
  else bif Nat.beq (Nat.mod m 11) 0 then 11 else bif Nat.beq (Nat.mod m 13) 0 then 13
  else bif Nat.beq (Nat.gcd m (Δ 14 3)) 1 then m
  else bif Nat.beq (Nat.gcd m (Δ 6 3)) 1 then fs m 14 3 else fs m 6 3

/-- search a prime factor of `m` at which `n` fails the digit test -/
def sr (n m : ℕ) : Bool := (ξ (fq m) fun r => ρ n r) || tr n 10000 m 3

def sv (n : ℕ) : Bool :=
  Nat.beq n 333 || Nat.beq n 27173 || Nat.beq n 30899 || Nat.beq n 61479 || Nat.beq n 115625 ||
  Nat.beq n 708831 || Nat.beq n 2126493 || Nat.beq n 2001341

def γ3 (N p P m : ℕ) : Bool :=
  ξ m fun m =>
    Nat.beq (Nat.mod m 2) 0 || Nat.ble N (Nat.mul P m) || Nat.beq (Nat.mod m p) 0 || Nat.ble m 1 ||
    !(Nat.beq (Nat.gcd m (dd (Nat.div (Nat.sub p 3) 2))) 1) ||
    ξ (Nat.mul P m) fun n => sr n m || sv n

def ν (N p P m c : ℕ) : Bool :=
  bif Nat.beq (Nat.mod c p) (Nat.mod 2 p) then γ3 N p P m else true

def Γ (T c : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 24 c)) 16777216

def ο9 (p d T : ℕ) : ℕ :=
  α1 T fun T => α1 (Nat.mod (Nat.mul 2 (Nat.pow (Nat.mod (γ d) p) (Nat.sub p 2))) p) fun u =>
    α1 (Γ T u) fun r =>
      Nat.add T (Nat.shiftLeft
        (bif Nat.beq r 0 then Nat.succ d
         else bif Nat.blt r 4096 then Nat.mul 4096 (Nat.succ d)
         else Nat.sub 16777215 r) (Nat.mul 24 u))

/-- row `u` lists the digits `d` with `u * C(2d,d) = 2` mod `p`: `d + 1`, or two of them in two
fields of 12 bits, or 16777215 when there are more -/
def tb (p : ℕ) : ℕ → ℕ := Nat.rec 0 (fun d T => ο9 p d T)

/-- every digit up to `h` is in the row it belongs to -/
def vt (p h : ℕ) : Bool :=
  θ (fun d => ξ (Nat.mod (γ d) p) fun x =>
    ξ (Nat.mod (Nat.mul 2 (Nat.pow x (Nat.sub p 2))) p) fun u =>
      !(Nat.beq x 0) && Nat.beq (Nat.mod (Nat.mul u x) p) (Nat.mod 2 p) &&
      (ξ (Γ (tb p (Nat.succ h)) u) fun r =>
        Nat.beq r 16777215 || Nat.beq (Nat.mod r 4096) (Nat.succ d) ||
          Nat.beq (Nat.div r 4096) (Nat.succ d))) (Nat.succ h)

def lf (N p P pre c x : ℕ) : Bool :=
  bif Nat.beq x 0 then true
  else ν N p P (Nat.add (Nat.mul pre p) (Nat.sub x 1))
    (Nat.mod (Nat.mul c (Nat.mod (γ (Nat.sub x 1)) p)) p)

/-- last digit: only the digits in the row of `c` can give digit product 2 -/
def α3 (N p h P pre c : ℕ) : Bool :=
  ξ (Γ (tb p (Nat.succ h)) (Nat.mod c p)) fun e =>
    bif Nat.beq e 0 then true
    else bif Nat.beq e 16777215 then
      θ (fun d => ν N p P (Nat.add (Nat.mul pre p) d)
        (Nat.mod (Nat.mul c (Nat.mod (γ d) p)) p)) (Nat.succ h)
    else lf N p P pre c (Nat.mod e 4096) && lf N p P pre c (Nat.div e 4096)

def β6 (N p h P : ℕ) (g : ℕ → ℕ → Bool) (L pre c : ℕ) : Bool :=
  ξ pre fun pre => Nat.ble N (Nat.mul P (Nat.mul pre (Nat.pow p (Nat.succ (Nat.succ L))))) ||
    ξ c fun c => θ (fun d =>
      g (Nat.add (Nat.mul pre p) d) (Nat.mod (Nat.mul c (Nat.mod (γ d) p)) p)) (Nat.succ h)

/-- all `m` with prefix `pre` and `L + 1` further digits at most `h` pass `leaf` -/
def β1 (N p h P : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun pre c => α3 N p h P pre c) (fun L g => β6 N p h P g L)

/-- least `k` with `N ≤ P * p ^ (k + 1)` -/
def kd (N P p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k)
    (fun _ g k => bif Nat.ble N (Nat.mul P (Nat.pow p (Nat.succ k))) then k else g (Nat.succ k))

def α4 (N p v : ℕ) : Bool :=
  ξ (Nat.pow p (Nat.succ v)) fun P =>
    Nat.ble N P || ξ (kd N P p 27 0) fun k =>
      Nat.ble N (Nat.mul P (Nat.pow p (Nat.succ k))) && β1 N p (Nat.div (Nat.sub p 1) 2) P k 0 1

/-- the digit product as the generation computes it -/
def Ω (p m : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | L + 1, c => Ω p m L (c * (γ (m / p ^ L % p) % p) % p)

/-- the trees below the prefixes in `l` (each with `J` digits), `L + 1` digits further down -/
def β (N p v L J : ℕ) (l : List ℕ) : Bool :=
  ξ (Nat.pow p (Nat.succ v)) fun P =>
    l.all fun pre => β1 N p (Nat.div (Nat.sub p 1) 2) P L pre (Ω p pre J 1)

/-- the list `l` holds every `J`-digit prefix with digits below `p / 2` -/
def ε5 (p J : ℕ) (l : List ℕ) : Bool :=
  θ (fun pre => !(θ (fun j => Nat.blt (Nat.mul 2 (Nat.mod (Nat.div pre (Nat.pow p j)) p)) p) J) ||
    l.elem pre) (Nat.pow p J)

def ε (N p v L J : ℕ) (l : List ℕ) : Bool :=
  vt p (Nat.div (Nat.sub p 1) 2) &&
  Nat.ble N (Nat.mul (Nat.pow p (Nat.succ v)) (Nat.pow p (Nat.add (Nat.succ L) J))) && ε5 p J l

/-- all `v` from `v0` on, whole trees -/
def tl (N p v0 n : ℕ) : Bool :=
  vt p (Nat.div (Nat.sub p 1) 2) && θ (fun v => α4 N p (Nat.add v v0)) n

/-! ### Soundness of the loops -/

lemma η (f : ℕ → Bool) : ∀ n, θ f n = true → ∀ k < n, f k = true := by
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

lemma α5 (f : ℕ → Bool) : ∀ n, (∀ k < n, f k = true) → θ f n = true := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show (θ f n && f n) = true
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
    rfl

lemma δ (x : ℕ) (f : ℕ → Bool) : ξ x f = f x := by cases x <;> rfl

lemma ε6 (x : ℕ) (f : ℕ → ℕ) : α1 x f = f x := by cases x <;> rfl

lemma ε7 (d : ℕ) : γ2 d = γ d := by
  unfold γ2
  rw [ε6]

lemma α6 : ∀ d, γ d = Nat.centralBinom d := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have h : γ (k + 1) = γ k * (4 * k + 2) / (k + 1) := rfl
    rw [h, ih]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have := Nat.succ_mul_centralBinom_succ k
    rw [mul_comm (Nat.centralBinom (k + 1)), this]
    ring

lemma ξ2 : ∀ j k, Δ j k = ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) := by
  intro j
  induction j with
  | zero => intro k; simp [Δ]
  | succ j ih =>
    intro k
    have e : Δ (j + 1) k = Δ j k * Δ j (k + 2 ^ (j + 1)) := rfl
    rw [e, ih, ih, show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    ring

lemma ε8 {j k d : ℕ} (h1 : k ≤ d) (h2 : d < k + 2 * 2 ^ j) (h3 : d % 2 = k % 2) :
    d ∣ Δ j k := by
  rw [ξ2]
  have ht : (d - k) / 2 ∈ Finset.range (2 ^ j) := by
    rw [Finset.mem_range]
    omega
  have := Finset.dvd_prod_of_mem (fun t => k + 2 * t) ht
  rwa [show k + 2 * ((d - k) / 2) = d by omega] at this

lemma α0 {r : ℕ} (hr : r.Prime) : ∀ K, r ∣ dd K → r ≤ 2 * K + 1 := by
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

lemma α7 (r : ℕ) : ∀ f x, ∃ w, x = r ^ w * ο r f x := by
  intro f
  induction f with
  | zero => intro x; exact ⟨0, by rw [pow_zero, one_mul]; rfl⟩
  | succ f ih =>
    intro x
    have h : ο r (f + 1) x = bif Nat.beq (Nat.mod x r) 0 then ο r f (x / r) else x := rfl
    rw [h]
    cases hb : Nat.beq (Nat.mod x r) 0
    · exact ⟨0, by simp⟩
    · obtain ⟨w, hw⟩ := ih (x / r)
      have hx : x % r = 0 := Nat.eq_of_beq_eq_true hb
      refine ⟨w + 1, ?_⟩
      rw [cond_true]
      calc x = r * (x / r) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
        _ = r * (r ^ w * ο r f (x / r)) := by rw [← hw]
        _ = _ := by ring

lemma Φ {r n w y : ℕ} (hr : r.Prime) (hn : n = r ^ w * y) (hy : ¬ r ∣ y) (hy0 : y ≠ 0) :
    n / r ^ n.factorization r = y := by
  subst hn
  have hf : (r ^ w * y).factorization r = w := by
    rw [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero) hy0, Nat.Prime.factorization_pow hr]
    simp [Nat.factorization_eq_zero_of_not_dvd hy]
  rw [hf, Nat.mul_div_cancel_left _ (pow_pos hr.pos w)]

lemma γ5 (r : ℕ) (hr : 1 < r) : ∀ f x c, dg r f x c = true →
    (∀ d ∈ Nat.digits r x, 2 * d < r) →
    ¬ (c * ((Nat.digits r x).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  intro f
  induction f with
  | zero => intro x c h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro x c h ε
    have e : dg r (f + 1) x c = ε0 r (dg r f) x c := rfl
    rw [e] at h
    unfold ε0 at h
    simp only [δ] at h
    cases h0 : Nat.beq x 0 <;> simp only [h0, cond_true, cond_false] at h
    · have hx : 0 < x := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h0)
      rw [Nat.digits_def' hr hx] at ε ⊢
      cases h1 : Nat.ble r (Nat.mul 2 (Nat.mod x r)) <;> simp only [h1, cond_true, cond_false] at h
      · have := ih _ _ h (fun d hd' => ε d (List.mem_cons_of_mem _ hd'))
        intro hc
        apply this
        rw [List.map_cons, List.prod_cons] at hc
        have e2 : Nat.mod (Nat.mul c (γ2 (Nat.mod x r))) r = c * Nat.centralBinom (x % r) % r := by
          rw [← α6, ← ε7]; rfl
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

lemma β8 {r n : ℕ} (hr : r.Prime) (hn : 0 < n) (ε : r ∣ n) (h : ε1 r n = true) :
    ¬ ((∀ d ∈ Nat.digits r (n / r ^ n.factorization r), 2 * d < r) ∧
      ((Nat.digits r (n / r ^ n.factorization r)).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  unfold ε1 at h
  cases hq : Nat.ble r (Nat.mul 2 (Nat.mod (Nat.div n r) r))
  · rw [hq, cond_false] at h
    simp only [δ, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [Bool.not_eq_true'] at h1
    obtain ⟨w, hw⟩ := α7 r 27 n
    have hy : ¬ r ∣ ο r 27 n := fun hd' =>
      Nat.ne_of_beq_eq_false h1 (Nat.mod_eq_zero_of_dvd hd')
    have hy0 : ο r 27 n ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hw
      omega
    rw [Φ hr hw hy hy0]
    rintro ⟨ha, hb⟩
    exact γ5 r hr.one_lt 27 _ 1 h2 ha (by rwa [one_mul])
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
    rw [Φ hr hn' hy hy0]
    rintro ⟨ha, -⟩
    have := ha (n / r % r) (by
      rw [Nat.digits_def' hr.one_lt (Nat.pos_of_ne_zero hy0)]
      exact List.mem_cons_self)
    omega

lemma γ6 (x : ℕ) : ∀ f d, nd x f d = true →
    ∀ e, d ≤ e → e % 2 = d % 2 → e * e ≤ x → ¬ e ∣ x := by
  intro f
  induction f with
  | zero => intro d h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro d h e hde hpar hsq hdiv
    have E : nd x (f + 1) d = ε2 x (nd x f) d := rfl
    rw [E] at h
    unfold ε2 at h
    simp only [δ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have h3 : x < d * d := Nat.le_of_ble_eq_true h
      have := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · rw [Bool.not_eq_true'] at h1
        exact Nat.ne_of_beq_eq_false h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 2) h2 e (by omega) (by omega) hsq hdiv

lemma β9 {x : ℕ} (h : ε3 x = true) : x.Prime := by
  unfold ε3 at h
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
  have key : ∀ j B, x < (B + 2) * (B + 2) → B + 2 = 3 + 2 * 2 ^ j → Nat.gcd x (Δ j 3) = 1 →
      False := by
    intro j B hlt hB hg
    have hlt2 : x.minFac < B + 2 := by
      by_contra hc
      have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
      omega
    have hdv : x.minFac ∣ Δ j 3 := ε8 hm3 (by omega) (by omega)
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
    exact γ6 x 10 3 h3 x.minFac hm3 (by omega) hm hmd

lemma β2 {n r : ℕ} (hn : 0 < n) (h : ρ n r = true) :
    r.Prime ∧ r ∣ n ∧ ¬ ((∀ d ∈ Nat.digits r (n / r ^ n.factorization r), 2 * d < r) ∧
      ((Nat.digits r (n / r ^ n.factorization r)).map Nat.centralBinom).prod ≡ 2 [MOD r]) := by
  unfold ρ at h
  simp only [Bool.and_eq_true] at h
  have hp := β9 h.1.1
  have ε := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h.1.2)
  exact ⟨hp, ε, β8 hp hn ε h.2⟩

lemma γ7 (n : ℕ) : ∀ f m d, tr n f m d = true → ∃ r, ρ n r = true := by
  intro f
  induction f with
  | zero => intro m d h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro m d h
    have e : tr n (f + 1) m d = ε4 n (tr n f) m d := rfl
    rw [e] at h
    unfold ε4 at h
    simp only [δ] at h
    cases h1 : Nat.blt m (Nat.mul d d) <;> simp only [h1, cond_true, cond_false] at h
    · cases h2 : Nat.beq (Nat.mod m d) 0 <;>
        simp only [h2, cond_true, cond_false, Bool.or_eq_true] at h
      · exact ih _ _ h
      · rcases h with h | h
        · exact ⟨_, h⟩
        · exact ih _ _ h
    · exact ⟨_, h⟩

lemma γ8 {n m : ℕ} (h : sr n m = true) : ∃ r, ρ n r = true := by
  unfold sr at h
  simp only [δ, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact γ7 _ _ _ _ h

lemma α8 {N p P m c : ℕ} (h : c % p ≠ 2 % p) : ν N p P m c = true := by
  unfold ν
  cases hx : Nat.beq (Nat.mod c p) (Nat.mod 2 p)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hx) h

lemma β3 {N p P m c : ℕ} (h : ν N p P m c = true) (hc : c % p = 2 % p)
    (hN : P * m < N) (h1 : m % p ≠ 0) (h2 : m % 2 ≠ 0) (h3 : 1 < m)
    (h4 : Nat.gcd m (dd ((p - 3) / 2)) = 1) :
    sv (P * m) = true ∨ ∃ r, ρ (P * m) r = true := by
  have hb : Nat.beq (Nat.mod c p) (Nat.mod 2 p) = true := by
    rw [show Nat.mod c p = Nat.mod 2 p from hc]
    exact Nat.beq_refl _
  unfold ν at h
  rw [hb, cond_true] at h
  unfold γ3 at h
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
  · exact Or.inr (γ8 h)
  · exact Or.inl h

lemma ψ (p m : ℕ) : ∀ L c,
    Ω p m L c ≡ c * ∏ i ∈ Finset.range L, Nat.centralBinom (m / p ^ i % p) [MOD p] := by
  intro L
  induction L with
  | zero => intro c; simp [Ω, Nat.ModEq]
  | succ L ih =>
    intro c
    rw [Ω, Finset.prod_range_succ, ← α6 (m / p ^ L % p)]
    refine (ih _).trans ?_
    have : c * (γ (m / p ^ L % p) % p) % p ≡ c * γ (m / p ^ L % p) [MOD p] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_left c)
    calc _ ≡ c * γ (m / p ^ L % p) *
          ∏ i ∈ Finset.range L, Nat.centralBinom (m / p ^ i % p) [MOD p] := this.mul_right _
      _ = _ := by ring

lemma γ9 {p h : ℕ} (hp : p.Prime) (hv : vt p h = true) {d c : ℕ} (ε : d ≤ h)
    (hc : (c % p * (γ d % p)) % p = 2 % p) :
    Γ (tb p (h + 1)) (c % p) = 16777215 ∨ Γ (tb p (h + 1)) (c % p) % 4096 = d + 1 ∨
      Γ (tb p (h + 1)) (c % p) / 4096 = d + 1 := by
  unfold vt at hv
  have h0 := η _ _ hv d (Nat.lt_succ_of_le ε)
  simp only [δ, Bool.and_eq_true, Bool.or_eq_true] at h0
  obtain ⟨⟨hx, hu⟩, hr⟩ := h0
  rw [Bool.not_eq_true'] at hx
  have hx0 : γ d % p ≠ 0 := Nat.ne_of_beq_eq_false hx
  have hu' : (2 * (γ d % p) ^ (p - 2) % p * (γ d % p)) % p = 2 % p := Nat.eq_of_beq_eq_true hu
  have hcop : Nat.gcd p (γ d % p) = 1 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hdv => hx0 (Nat.eq_zero_of_dvd_of_lt hdv (Nat.mod_lt _ hp.pos)))
  have heq : c % p = 2 * (γ d % p) ^ (p - 2) % p := by
    have h1 : c % p * (γ d % p) ≡ 2 * (γ d % p) ^ (p - 2) % p * (γ d % p) [MOD p] :=
      Eq.trans hc hu'.symm
    have h3 : c % p % p = 2 * (γ d % p) ^ (p - 2) % p % p :=
      Nat.ModEq.cancel_right_of_coprime hcop h1
    rwa [Nat.mod_mod, Nat.mod_mod] at h3
  rw [heq]
  rcases hr with (hr | hr) | hr
  · exact Or.inl (Nat.eq_of_beq_eq_true hr)
  · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true hr))
  · exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true hr))

lemma α2 {N p P pre c x d : ℕ} (h : lf N p P pre c x = true) (hx : x = d + 1) :
    ν N p P (pre * p + d) (c * (γ d % p) % p) = true := by
  subst hx
  exact h

lemma α9 {N p h P pre c m : ℕ} (hp : p.Prime) (hv : vt p h = true)
    (hl : α3 N p h P pre c = true) (hm : m / p = pre) (ε : m % p ≤ h) :
    ν N p P m (c * (γ (m % p) % p) % p) = true := by
  by_cases hc : (c * (γ (m % p) % p) % p) % p = 2 % p
  swap
  · exact α8 hc
  have hc' : (c % p * (γ (m % p) % p)) % p = 2 % p :=
    ((Nat.mod_modEq c p).mul_right _).trans ((Nat.mod_modEq _ p).symm.trans hc)
  have hmm : pre * p + m % p = m := by
    rw [← hm]
    exact Nat.div_add_mod' m p
  have ts := γ9 hp hv ε hc'
  have key : ν N p P (pre * p + m % p) (c * (γ (m % p) % p) % p) = true := by
    unfold α3 at hl
    simp only [δ] at hl
    cases h0 : Nat.beq (Γ (tb p (Nat.succ h)) (Nat.mod c p)) 0
    · rw [h0, cond_false] at hl
      cases h1 : Nat.beq (Γ (tb p (Nat.succ h)) (Nat.mod c p)) 16777215
      · rw [h1, cond_false, Bool.and_eq_true] at hl
        rcases ts with ts | ts | ts
        · exact absurd ts (Nat.ne_of_beq_eq_false h1)
        · exact α2 hl.1 ts
        · exact α2 hl.2 ts
      · rw [h1, cond_true] at hl
        exact η _ _ hl (m % p) (Nat.lt_succ_of_le ε)
    · have he : Γ (tb p (h + 1)) (c % p) = 0 := Nat.eq_of_beq_eq_true h0
      rw [he] at ts
      omega
  rwa [hmm] at key

lemma Ψ {N p h P : ℕ} (hp : p.Prime) (hv : vt p h = true) :
    ∀ L pre c, β1 N p h P L pre c = true →
    ∀ m, m / p ^ (L + 1) = pre → P * m < N → (∀ i < L + 1, m / p ^ i % p ≤ h) →
    ν N p P m (Ω p m (L + 1) c) = true := by
  intro L
  induction L with
  | zero =>
    intro pre c hg m hm _ ε
    have e : Ω p m (0 + 1) c = c * (γ (m % p) % p) % p := by simp [Ω]
    rw [e]
    rw [zero_add, pow_one] at hm
    have hd0 := ε 0 (by omega)
    rw [pow_zero, Nat.div_one] at hd0
    exact α9 hp hv hg hm hd0
  | succ L ih =>
    intro pre c hg m hm hN ε
    have e : β1 N p h P (L + 1) pre c = β6 N p h P (β1 N p h P L) L pre c := rfl
    rw [e] at hg
    unfold β6 at hg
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
    · have h1 := η _ _ hg (m / p ^ (L + 1) % p)
        (Nat.lt_succ_of_le (ε (L + 1) (by omega)))
      exact ih (pre * p + m / p ^ (L + 1) % p) (c * (γ (m / p ^ (L + 1) % p) % p) % p) h1 m
        hdiv hN (fun i hi => ε i (by omega))

lemma Θ {p m : ℕ} (hp : 2 < p) (h : ∀ d ∈ Nat.digits p m, 2 * d < p) (i : ℕ) :
    2 * (m / p ^ i % p) < p := by
  rw [← Nat.getD_digits m i (by omega : 2 ≤ p)]
  by_cases hi : i < (Nat.digits p m).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

lemma γ0 (f : ℕ → ℕ) (hf : f 0 = 1) {p : ℕ} (hp : 1 < p) : ∀ k m, m < p ^ k →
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
    ∃ c, c % p = 2 % p ∧ ν N p (p ^ (v + 1)) m c = true

lemma Ξ {p m k c : ℕ} (hp : 1 < p) (hm : m < p ^ k)
    (hc : ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p])
    (h : c ≡ ∏ i ∈ Finset.range k, Nat.centralBinom (m / p ^ i % p) [MOD p]) :
    c % p = 2 % p := by
  rw [← γ0 Nat.centralBinom Nat.centralBinom_zero hp k m hm] at h
  exact h.trans hc

lemma β4 {N p v : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hv : vt p ((p - 1) / 2) = true)
    (h : α4 N p v = true) : RR N p v := by
  intro m hN hm ε hc
  unfold α4 at h
  simp only [δ, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hk, hg⟩
  · have h1 : N ≤ p ^ (v + 1) := Nat.le_of_ble_eq_true h
    have h2 : p ^ (v + 1) * 1 ≤ p ^ (v + 1) * m := Nat.mul_le_mul_left _ hm
    omega
  · have hk' : N ≤ p ^ (v + 1) * p ^ (kd N (p ^ (v + 1)) p 27 0 + 1) := Nat.le_of_ble_eq_true hk
    have hmk : m < p ^ (kd N (p ^ (v + 1)) p 27 0 + 1) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hN hk')
    refine ⟨_, ?_, Ψ hp hv _ 0 1 hg m (Nat.div_eq_of_lt hmk) hN
      (fun i _ => by have := Θ hp2 ε i; omega)⟩
    refine Ξ hp.one_lt hmk hc ?_
    have h1 := ψ p m (kd N (p ^ (v + 1)) p 27 0 + 1) 1
    rwa [one_mul] at h1

lemma υ {N p v0 n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h : tl N p v0 n = true) (v : ℕ)
    (h1 : v0 ≤ v) (h2 : v < v0 + n) : RR N p v := by
  unfold tl at h
  rw [Bool.and_eq_true] at h
  have h3 : α4 N p (Nat.add (v - v0) v0) = true := η _ _ h.2 (v - v0) (by omega)
  have e : Nat.add (v - v0) v0 = v := Nat.sub_add_cancel h1
  rw [e] at h3
  exact β4 hp hp2 h.1 h3

lemma γ1 {p J : ℕ} {l : List ℕ} (h : ε5 p J l = true) {pre : ℕ} (h1 : pre < p ^ J)
    (h2 : ∀ j < J, 2 * (pre / p ^ j % p) < p) : pre ∈ l := by
  unfold ε5 at h
  have h0 := η _ _ h pre h1
  rw [Bool.or_eq_true] at h0
  rcases h0 with h0 | h0
  · rw [Bool.not_eq_true'] at h0
    have h3 : θ (fun j => Nat.blt (Nat.mul 2 (Nat.mod (Nat.div pre (Nat.pow p j)) p)) p) J
        = true := α5 _ _ (fun j hj => Nat.ble_eq_true_of_le (h2 j hj))
    rw [h3] at h0
    exact absurd h0 (by decide)
  · exact List.elem_iff.mp h0

lemma α {N p v L J : ℕ} {l1 l2 : List ℕ} (h1 : β N p v L J l1 = true)
    (h2 : β N p v L J l2 = true) : β N p v L J (l1 ++ l2) = true := by
  unfold β at *
  simp only [δ] at *
  rw [List.all_append, h1, h2]
  rfl

lemma κ {N p v L J : ℕ} {l : List ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hh : ε N p v L J l = true) (h : β N p v L J l = true) : RR N p v := by
  intro m hN hm hd' hc
  unfold ε at hh
  simp only [Bool.and_eq_true] at hh
  obtain ⟨⟨hv, hk⟩, hcov⟩ := hh
  have hk' : N ≤ p ^ (v + 1) * p ^ (L + 1 + J) := Nat.le_of_ble_eq_true hk
  have hmk : m < p ^ (L + 1 + J) := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hN hk')
  have hdig := Θ hp2 hd'
  have hpre : m / p ^ (L + 1) ∈ l := by
    apply γ1 hcov
    · rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), ← pow_add, add_comm J]
      exact hmk
    · intro j _
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      exact hdig _
  unfold β at h
  simp only [δ] at h
  have hg := List.all_eq_true.mp h _ hpre
  refine ⟨_, ?_, Ψ hp hv L _ _ hg m rfl hN (fun i _ => by
    have := hdig i
    show m / p ^ i % p ≤ (p - 1) / 2
    omega)⟩
  refine Ξ hp.one_lt hmk hc ?_
  have h1 := ψ p m (L + 1) (Ω p (m / p ^ (L + 1)) J 1)
  have h2 := ψ p (m / p ^ (L + 1)) J 1
  rw [one_mul] at h2
  have e : ∏ j ∈ Finset.range J, Nat.centralBinom (m / p ^ (L + 1) / p ^ j % p) =
      ∏ j ∈ Finset.range J, Nat.centralBinom (m / p ^ (L + 1 + j) % p) :=
    Finset.prod_congr rfl (fun j _ => by rw [Nat.div_div_eq_div_mul, ← pow_add])
  rw [e] at h2
  rw [Finset.prod_range_add]
  refine h1.trans ?_
  rw [mul_comm (Ω p (m / p ^ (L + 1)) J 1)]
  exact Nat.ModEq.mul_left _ h2

/-! ### The large primes: one squared-gcd test per prime and window -/

/-! ### Assembly -/

lemma τ {n r w y : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) (hn : n = r ^ w * y) (hw : 0 < w)
    (hy : ¬ r ∣ y) (hy0 : y ≠ 0)
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3])
    (hk : ¬ γ y ≡ 2 [MOD r ^ 3]) : False := by
  have := hb r hr h5 (by rw [hn]; exact (dvd_pow_self r hw.ne').mul_right y)
  rw [Φ hr hn hy hy0, ← α6] at this
  exact hk this

lemma δ1 {n : ℕ} (h : sv n = true)
    (hb : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) : False := by
  unfold sv at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
    have h' := Nat.eq_of_beq_eq_true h <;> subst h'
  · exact τ (r := 37) (w := 1) (y := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact τ (r := 937) (w := 1) (y := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact τ (r := 53) (w := 2) (y := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact τ (r := 23) (w := 1) (y := 2673) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact τ (r := 37) (w := 1) (y := 3125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact τ (r := 2917) (w := 1) (y := 243) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact τ (r := 2917) (w := 1) (y := 729) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)
  · exact τ (r := 2543) (w := 1) (y := 787) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb (by decide +kernel)

set_option maxHeartbeats 0 in
def ξ6 : ε 1000000000 3 0 13 4 ([0] ++ ([1] ++ ([3] ++ ([4] ++ ([9] ++ ([10] ++ ([12] ++ ([13] ++ ([27] ++ ([28] ++ ([30] ++ ([31] ++ ([36] ++ ([37] ++ ([39] ++ ([40])))))))))))))))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def ε9 : β 1000000000 3 0 13 4 [0] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η0 : β 1000000000 3 0 13 4 [1] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η1 : β 1000000000 3 0 13 4 [3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η2 : β 1000000000 3 0 13 4 [4] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η3 : β 1000000000 3 0 13 4 [9] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η4 : β 1000000000 3 0 13 4 [10] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η5 : β 1000000000 3 0 13 4 [12] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η6 : β 1000000000 3 0 13 4 [13] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η7 : β 1000000000 3 0 13 4 [27] = true := by decide +kernel

set_option maxHeartbeats 0 in
def η8 : β 1000000000 3 0 13 4 [28] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ2 : β 1000000000 3 0 13 4 [30] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ3 : β 1000000000 3 0 13 4 [31] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ4 : β 1000000000 3 0 13 4 [36] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ5 : β 1000000000 3 0 13 4 [37] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ6 : β 1000000000 3 0 13 4 [39] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ7 : β 1000000000 3 0 13 4 [40] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ7 : ε 1000000000 3 1 13 3 ([0] ++ ([1] ++ ([3] ++ ([4] ++ ([9] ++ ([10] ++ ([12] ++ ([13])))))))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def η9 : β 1000000000 3 1 13 3 [0] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ0 : β 1000000000 3 1 13 3 [1] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ1 : β 1000000000 3 1 13 3 [3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ2 : β 1000000000 3 1 13 3 [4] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ3 : β 1000000000 3 1 13 3 [9] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ4 : β 1000000000 3 1 13 3 [10] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ5 : β 1000000000 3 1 13 3 [12] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ6 : β 1000000000 3 1 13 3 [13] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ8 : ε 1000000000 3 2 13 2 ([0] ++ ([1] ++ ([3] ++ ([4])))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ7 : β 1000000000 3 2 13 2 [0] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ8 : β 1000000000 3 2 13 2 [1] = true := by decide +kernel

set_option maxHeartbeats 0 in
def θ9 : β 1000000000 3 2 13 2 [3] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ0 : β 1000000000 3 2 13 2 [4] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ξ9 : ε 1000000000 3 3 13 1 ([0] ++ ([1])) = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ1 : β 1000000000 3 3 13 1 [0] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ2 : β 1000000000 3 3 13 1 [1] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο0 : tl 1000000000 3 4 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο1 : tl 1000000000 3 6 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο2 : ε 1000000000 5 0 8 3 ([0, 1, 2] ++ ([5, 6] ++ ([7, 10, 11] ++ ([12, 25] ++ ([26, 27] ++ ([30, 31] ++ ([32, 35] ++ ([36, 37] ++ ([50, 51, 52] ++ ([55, 56] ++ ([57, 60, 61] ++ ([62])))))))))))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ3 : β 1000000000 5 0 8 3 [0, 1, 2] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ4 : β 1000000000 5 0 8 3 [5, 6] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ5 : β 1000000000 5 0 8 3 [7, 10, 11] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ6 : β 1000000000 5 0 8 3 [12, 25] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ7 : β 1000000000 5 0 8 3 [26, 27] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ8 : β 1000000000 5 0 8 3 [30, 31] = true := by decide +kernel

set_option maxHeartbeats 0 in
def κ9 : β 1000000000 5 0 8 3 [32, 35] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν0 : β 1000000000 5 0 8 3 [36, 37] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν1 : β 1000000000 5 0 8 3 [50, 51, 52] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν2 : β 1000000000 5 0 8 3 [55, 56] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ8 : β 1000000000 5 0 8 3 [57, 60, 61] = true := by decide +kernel

set_option maxHeartbeats 0 in
def δ9 : β 1000000000 5 0 8 3 [62] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο3 : ε 1000000000 5 1 8 2 ([0, 1, 2] ++ ([5, 6] ++ ([7, 10, 11] ++ ([12])))) = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν3 : β 1000000000 5 1 8 2 [0, 1, 2] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν4 : β 1000000000 5 1 8 2 [5, 6] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν5 : β 1000000000 5 1 8 2 [7, 10, 11] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ν6 : β 1000000000 5 1 8 2 [12] = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο4 : tl 1000000000 5 2 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
def ο5 : tl 1000000000 5 3 27 = true := by decide +kernel

lemma R3 : ∀ v, v < 30 → RR 1000000000 3 v := by
  intro v hv
  have hp : Nat.Prime 3 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact κ hp (by norm_num) ξ6 (α ε9 (α η0 (α η1 (α η2 (α η3 (α η4 (α η5 (α η6 (α η7 (α η8 (α δ2 (α δ3 (α δ4 (α δ5 (α δ6 (δ7))))))))))))))))
  rcases Nat.lt_or_ge v 2 with h1 | h1
  · have e : v = 1 := by omega
    subst e
    exact κ hp (by norm_num) ξ7 (α η9 (α θ0 (α θ1 (α θ2 (α θ3 (α θ4 (α θ5 (θ6))))))))
  rcases Nat.lt_or_ge v 3 with h2 | h2
  · have e : v = 2 := by omega
    subst e
    exact κ hp (by norm_num) ξ8 (α θ7 (α θ8 (α θ9 (κ0))))
  rcases Nat.lt_or_ge v 4 with h3 | h3
  · have e : v = 3 := by omega
    subst e
    exact κ hp (by norm_num) ξ9 (α κ1 (κ2))
  rcases Nat.lt_or_ge v 6 with g0 | g0
  · exact υ hp (by norm_num) ο0 v (by omega) (by omega)
  exact υ hp (by norm_num) ο1 v (by omega) (by omega)

lemma R5 : ∀ v, v < 30 → RR 1000000000 5 v := by
  intro v hv
  have hp : Nat.Prime 5 := by norm_num
  rcases Nat.lt_or_ge v 1 with h0 | h0
  · have e : v = 0 := by omega
    subst e
    exact κ hp (by norm_num) ο2 (α κ3 (α κ4 (α κ5 (α κ6 (α κ7 (α κ8 (α κ9 (α ν0 (α ν1 (α ν2 (α δ8 (δ9))))))))))))
  rcases Nat.lt_or_ge v 2 with h1 | h1
  · have e : v = 1 := by omega
    subst e
    exact κ hp (by norm_num) ο3 (α ν3 (α ν4 (α ν5 (ν6))))
  rcases Nat.lt_or_ge v 3 with g0 | g0
  · exact υ hp (by norm_num) ο4 v (by omega) (by omega)
  exact υ hp (by norm_num) ο5 v (by omega) (by omega)

lemma K1 : ∀ i, 0 ≤ i → i < 2 → (2 * i + 3).Prime → ∀ v, v < 30 →
    RR 1000000000 (2 * i + 3) v := by
  intro i hlo hhi hp v hv
  rcases Nat.lt_or_ge i 1 with a0 | a0
  · have e : i = 0 := by omega
    subst e
    exact R3 v hv
  have e : i = 1 := by omega
  subst e
  exact R5 v hv

lemma ο6 {n p v m : ℕ} (hN : n < 1000000000) (hodd : n % 2 = 1)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hmin : ∀ d, 2 ≤ d → d ∣ n → p ≤ d) (hsq : p * p ≤ n)
    (hsplit : p ^ v * m = n) (hv1 : 0 < v) (hpm : ¬ p ∣ m) (hm1 : 1 < m)
    (hda : ∀ d ∈ Nat.digits p m, 2 * d < p)
    (hca : ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p]) (hc1 : p ≤ 5)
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
    have h1 := α0 hr _ (hrd.trans (Nat.gcd_dvd_right _ _))
    have h2 := hmin r hr.two_le ((hrd.trans (Nat.gcd_dvd_left _ _)).trans hmn)
    omega
  rcases β3 hl hc (by rw [hsplit]; exact hN)
    (fun h => hpm (Nat.dvd_of_mod_eq_zero h)) (by omega) hm1 hrough with hs | ⟨r, hr⟩
  · rw [hsplit] at hs
    exact δ1 hs hb
  · rw [hsplit] at hr
    obtain ⟨hrp, hrn, hrb⟩ := β2 (by omega) hr
    exact hrb (ha r hrp hrn)

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  exact ο6 hN hodd hp hp3 (fun d ε hdn => Nat.minFac_le_of_dvd ε hdn) hsq hsplit hv1
    hpm hm1 hda hca hc1 ha hb
