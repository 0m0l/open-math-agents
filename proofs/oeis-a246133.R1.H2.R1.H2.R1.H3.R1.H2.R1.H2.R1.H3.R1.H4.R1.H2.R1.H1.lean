import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1

-- Credit: @Pampasgras

/-!
Cofactors with two small base-`q` digits. For a prime `q ≥ 5` and an odd `m` not divisible by
`q`, with `q < m`, `m / q ≤ 16` and `m % q ≤ 16`, the number `C(2m,m) - 2` is not divisible by
`q ^ 3`.

Write `m = q d1 + d0` with `d0 = m % q` and put `M = q d1`. The exact identity
`C(2(M+d0), M+d0) * ∏ (M + j) = C(2M, M) * ∏ 2 (2 M + 2 j - 1)` (products over `1 ≤ j ≤ d0`)
and `C(2M, M) ≡ C(2 d1, d1)` modulo `q ^ 3` (Jacobsthal, from an ancestor reduction) turn
`C(2m,m) ≡ 2` into `2 ∏ (M + j) ≡ C(2 d1, d1) ∏ 2 (2 M + 2 j - 1)` modulo `q ^ 3`. Modulo `q`
this says that `q` divides `C(2 d1, d1) C(2 d0, d0) - 2`, a number that depends on the two
digits only. `tab` holds the full factorisation of that number for the 256 / 2 digit pairs with
`d1 + d0` odd. Each factor is certified prime by the kernel: it is below `2 ^ 44`, and it is
coprime to the product `G v` of the odd numbers in the dyadic window `(2 ^ (v + 1), 2 ^ (v + 2))`
for every `v` with `4 ^ (v + 1)` at most the factor. So `q` is one of the listed primes, and for
each of them the kernel checks that the congruence modulo `q ^ 3` fails.
-/

namespace TwoDigit

/-- exact central binomial coefficient by its recurrence -/
def cb : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

def allB (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun k b => b && f k)

/-- evaluate `x` first, then apply `f` -/
def fz (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

/-- `pr j k` is the product of `k + 2 t` for `t < 2 ^ j` -/
def pr : ℕ → ℕ → ℕ :=
  Nat.rec (fun k => k) (fun j g k => Nat.mul (g k) (g (Nat.add k (Nat.pow 2 (Nat.succ j)))))

/-- `z (z + 56) (z + 104) (z + 144) (z + 176) (z + 200) (z + 216) (z + 224)`, with `z` evaluated first -/
def leafz (z : ℕ) : ℕ :=
  Nat.rec 0 (fun m _ =>
    Nat.mul (Nat.mul (Nat.mul (Nat.add m 1) (Nat.add m 57)) (Nat.mul (Nat.add m 105) (Nat.add m 145)))
      (Nat.mul (Nat.mul (Nat.add m 177) (Nat.add m 201)) (Nat.mul (Nat.add m 217) (Nat.add m 225)))) z

/-- the product of the sixteen numbers `x, x + 2, ..., x + 30` -/
def leaf (x : ℕ) : ℕ := leafz (Nat.mul x (Nat.add x 30))

/-- `pf j k` is the product of `k + 2 t` for `t < 2 ^ (j + 4)` -/
def pf : ℕ → ℕ → ℕ :=
  Nat.rec leaf (fun j g k => Nat.mul (g k) (g (Nat.add k (Nat.pow 2 (Nat.add j 5)))))

/-- the product of the odd numbers between `2 ^ (v + 1)` and `2 ^ (v + 2)` -/
def G (v : ℕ) : ℕ :=
  bif Nat.blt v 4 then pr v (Nat.add (Nat.pow 2 (Nat.succ v)) 1)
  else pf (Nat.sub v 4) (Nat.add (Nat.pow 2 (Nat.succ v)) 1)

/-- `pl M d` is the product of `M + j` for `1 ≤ j ≤ d` -/
def pl (M : ℕ) : ℕ → ℕ := Nat.rec 1 (fun j a => Nat.mul a (Nat.add M (Nat.succ j)))

/-- `pd M d` is the product of `2 (2 M + 2 j - 1)` for `1 ≤ j ≤ d` -/
def pd (M : ℕ) : ℕ → ℕ :=
  Nat.rec 1 (fun j a => Nat.mul a (Nat.mul 2 (Nat.add (Nat.mul 2 M) (Nat.succ (Nat.mul 2 j)))))

/-- `true` when `2 ∏ (M + j)` and `C(2 d1, d1) ∏ 2 (2 M + 2 j - 1)`, `M = q d1`, differ modulo `q ^ 3` -/
def bad (d1 d0 q : ℕ) : Bool :=
  !(Nat.beq (Nat.mod (Nat.mul 2 (pl (Nat.mul q d1) d0)) (Nat.pow q 3))
    (Nat.mod (Nat.mul (cb d1) (pd (Nat.mul q d1) d0)) (Nat.pow q 3)))

/-- the prime factors of `C(2 d1, d1) C(2 d0, d0) - 2` for `d1 = i + 1`, `d0 = j + 1` with `i + j` odd,
in position `16 i + j` (the positions with `i + j` even are not used) -/
def tab : List (List ℕ) := [
  [],
  [2, 5],
  [],
  [2, 3, 23],
  [],
  [2, 13, 71],
  [],
  [2, 17, 757],
  [],
  [2, 3, 5, 109, 113],
  [],
  [2, 3, 5, 41, 4397],
  [],
  [2, 29, 1383331],
  [],
  [2, 7, 13, 179, 36901],
  [2, 5],
  [],
  [2, 59],
  [],
  [2, 5, 151],
  [],
  [2, 5, 29, 71],
  [],
  [2, 7, 67, 311],
  [],
  [2, 5, 423259],
  [],
  [2, 2281, 13679],
  [],
  [2, 7, 7, 7, 1356713],
  [],
  [],
  [2, 59],
  [],
  [2, 3, 233],
  [],
  [2, 9239],
  [],
  [2, 41, 43, 73],
  [],
  [2, 3, 7, 97, 907],
  [],
  [2, 3, 9013853],
  [],
  [2, 13, 30858923],
  [],
  [2, 6010803899],
  [2, 3, 23],
  [],
  [2, 3, 233],
  [],
  [2, 8819],
  [],
  [2, 113, 1063],
  [],
  [2, 3, 229, 2477],
  [],
  [2, 24690119],
  [],
  [2, 3, 499, 243167],
  [],
  [2, 5153, 1053583],
  [],
  [],
  [2, 5, 151],
  [],
  [2, 8819],
  [],
  [2, 116423],
  [],
  [2, 1621619],
  [],
  [2, 5, 4655851],
  [],
  [2, 5, 97, 702523],
  [],
  [2, 769, 6573071],
  [],
  [2, 11, 157, 43854157],
  [2, 13, 71],
  [],
  [2, 9239],
  [],
  [2, 116423],
  [],
  [2, 1585583],
  [],
  [2, 131, 171469],
  [],
  [2, 2143, 152081],
  [],
  [2, 13, 311, 563, 2111],
  [],
  [2, 191, 2909, 128981],
  [],
  [],
  [2, 5, 29, 71],
  [],
  [2, 113, 1063],
  [],
  [2, 1585583],
  [],
  [2, 127, 173897],
  [],
  [2, 5, 653, 97103],
  [],
  [2, 5, 8011, 115849],
  [],
  [2, 68840085599],
  [],
  [2, 7, 101, 131, 1217, 9151],
  [2, 17, 757],
  [],
  [2, 41, 43, 73],
  [],
  [2, 1621619],
  [],
  [2, 127, 173897],
  [],
  [2, 67, 4669697],
  [],
  [2, 4539454919],
  [],
  [2, 443, 151078693],
  [],
  [2, 277, 479, 7523053],
  [],
  [],
  [2, 7, 67, 311],
  [],
  [2, 3, 229, 2477],
  [],
  [2, 131, 171469],
  [],
  [2, 67, 4669697],
  [],
  [2, 3, 727, 2059339],
  [],
  [2, 3, 31, 706860563],
  [],
  [2, 7, 41, 3398029777],
  [],
  [2, 13721, 1064956219],
  [2, 3, 5, 109, 113],
  [],
  [2, 3, 7, 97, 907],
  [],
  [2, 5, 4655851],
  [],
  [2, 5, 653, 97103],
  [],
  [2, 3, 727, 2059339],
  [],
  [2, 5, 61, 79, 151, 17911],
  [],
  [2, 3, 320262208933],
  [],
  [2, 67, 213872332277],
  [],
  [],
  [2, 5, 423259],
  [],
  [2, 24690119],
  [],
  [2, 2143, 152081],
  [],
  [2, 4539454919],
  [],
  [2, 5, 61, 79, 151, 17911],
  [],
  [2, 5, 190759817539],
  [],
  [2, 599, 23622315001],
  [],
  [2, 229, 557, 20873, 79631],
  [2, 3, 5, 41, 4397],
  [],
  [2, 3, 9013853],
  [],
  [2, 5, 97, 702523],
  [],
  [2, 5, 8011, 115849],
  [],
  [2, 3, 31, 706860563],
  [],
  [2, 5, 190759817539],
  [],
  [2, 3, 269, 83071, 209767],
  [],
  [2, 241, 870253054799],
  [],
  [],
  [2, 2281, 13679],
  [],
  [2, 3, 499, 243167],
  [],
  [2, 13, 311, 563, 2111],
  [],
  [2, 443, 151078693],
  [],
  [2, 3, 320262208933],
  [],
  [2, 3, 269, 83071, 209767],
  [],
  [2, 61, 3419973032459],
  [],
  [2, 13, 241, 338033, 2951491],
  [2, 29, 1383331],
  [],
  [2, 13, 30858923],
  [],
  [2, 769, 6573071],
  [],
  [2, 68840085599],
  [],
  [2, 7, 41, 3398029777],
  [],
  [2, 599, 23622315001],
  [],
  [2, 61, 3419973032459],
  [],
  [2, 7, 7, 7, 9071118808793],
  [],
  [],
  [2, 7, 7, 7, 1356713],
  [],
  [2, 5153, 1053583],
  [],
  [2, 191, 2909, 128981],
  [],
  [2, 277, 479, 7523053],
  [],
  [2, 67, 213872332277],
  [],
  [2, 241, 870253054799],
  [],
  [2, 7, 7, 7, 9071118808793],
  [],
  [2, 367, 619, 205213866563],
  [2, 7, 13, 179, 36901],
  [],
  [2, 6010803899],
  [],
  [2, 11, 157, 43854157],
  [],
  [2, 7, 101, 131, 1217, 9151],
  [],
  [2, 13721, 1064956219],
  [],
  [2, 229, 557, 20873, 79631],
  [],
  [2, 13, 241, 338033, 2951491],
  [],
  [2, 367, 619, 205213866563],
  []]

def nth : List (List ℕ) → ℕ → List ℕ :=
  List.rec (fun _ => []) (fun h _ g n => Nat.rec h (fun k _ => g k) n)

def row (i j : ℕ) : List ℕ := nth tab (Nat.add (Nat.mul 16 i) j)

/-- the size and residue tests of the primality certificate -/
def base (f : ℕ) : Bool :=
  Nat.beq f 2 || Nat.beq f 3 ||
    (Nat.beq (Nat.mod f 2) 1 && !(Nat.beq (Nat.mod f 3) 0) && Nat.ble 5 f && Nat.blt f 17592186044416)

/-- the tests on one digit pair: the factorisation, and for every factor the size and residue tests
and the failing congruence modulo its cube -/
def rowOK (i j : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.add i j) 2) 0 ||
    (Nat.beq (row i j).prod (Nat.sub (Nat.mul (cb (Nat.succ i)) (cb (Nat.succ j))) 2) &&
      (row i j).all (fun f => base f &&
        (Nat.blt f 5 || Nat.ble f (Nat.succ j) || bad (Nat.succ i) (Nat.succ j) f)))

/-- window `v`: every listed factor from `4 ^ (v + 1)` on is coprime to `G v` -/
def wchk (v : ℕ) : Bool :=
  fz (G v) fun g => allB (fun i => allB (fun j =>
    (row i j).all (fun f => Nat.blt f (Nat.pow 4 (Nat.succ v)) || Nat.beq (Nat.gcd f g) 1)) 16) 16

/-! ### Soundness -/

lemma allB_spec (f : ℕ → Bool) : ∀ n, allB f n = true → ∀ k < n, f k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    have e : allB f (n + 1) = (allB f n && f n) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
    · exact ih h.1 k h'
    · rw [h']; exact h.2

lemma fz_eq (x : ℕ) (f : ℕ → Bool) : fz x f = f x := by cases x <;> rfl

lemma cb_eq : ∀ d, cb d = Nat.centralBinom d := by
  intro d
  induction d with
  | zero => rfl
  | succ k ih =>
    have h : cb (k + 1) = cb k * (4 * k + 2) / (k + 1) := rfl
    rw [h, ih]
    apply Nat.div_eq_of_eq_mul_left (Nat.succ_pos k)
    have := Nat.succ_mul_centralBinom_succ k
    rw [mul_comm (Nat.centralBinom (k + 1)), this]
    ring

lemma pr_eq : ∀ j k, pr j k = ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) := by
  intro j
  induction j with
  | zero => intro k; simp [pr]
  | succ j ih =>
    intro k
    have e : pr (j + 1) k = pr j k * pr j (k + 2 ^ (j + 1)) := rfl
    rw [e, ih, ih, show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by ring, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    ring

lemma leafz_eq (z : ℕ) : leafz z =
    z * (z + 56) * (z + 104) * (z + 144) * (z + 176) * (z + 200) * (z + 216) * (z + 224) := by
  cases z with
  | zero => rfl
  | succ m =>
    have e : leafz (m + 1) = (m + 1) * (m + 57) * ((m + 105) * (m + 145)) *
        ((m + 177) * (m + 201) * ((m + 217) * (m + 225))) := rfl
    rw [e]
    ring

lemma leaf_eq (x : ℕ) : leaf x = ∏ t ∈ Finset.range 16, (x + 2 * t) := by
  have e : leaf x = leafz (x * (x + 30)) := rfl
  rw [e, leafz_eq]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  ring

lemma pf_eq : ∀ j k, pf j k = ∏ t ∈ Finset.range (2 ^ (j + 4)), (k + 2 * t) := by
  intro j
  induction j with
  | zero => intro k; exact leaf_eq k
  | succ j ih =>
    intro k
    have e : pf (j + 1) k = pf j k * pf j (k + 2 ^ (j + 5)) := rfl
    rw [e, ih, ih, show 2 ^ (j + 1 + 4) = 2 ^ (j + 4) + 2 ^ (j + 4) by ring, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    ring

lemma G_eq (v : ℕ) : G v = ∏ t ∈ Finset.range (2 ^ v), (2 ^ (v + 1) + 1 + 2 * t) := by
  rcases Nat.lt_or_ge v 4 with h | h
  · have hb : Nat.blt v 4 = true := by rw [Nat.blt_eq]; exact h
    have e : G v = pr v (2 ^ (v + 1) + 1) := by
      unfold G
      rw [hb]
      rfl
    rw [e, pr_eq]
  · have hb : Nat.blt v 4 = false := by
      rcases hx : Nat.blt v 4 with _ | _
      · rfl
      · rw [Nat.blt_eq] at hx; omega
    have e : G v = pf (v - 4) (2 ^ (v + 1) + 1) := by
      unfold G
      rw [hb]
      rfl
    rw [e, pf_eq, Nat.sub_add_cancel h]

/-- an odd number of a dyadic window divides the product of the window -/
lemma win_spec {q v : ℕ} (hodd : q % 2 = 1) (h1 : 2 ^ (v + 1) < q) (h2 : q < 2 ^ (v + 2)) :
    q ∣ G v := by
  have hp2 : 2 ^ (v + 2) = 2 * 2 ^ (v + 1) := by ring
  have hp1 : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  set t0 := (q - 2 ^ (v + 1) - 1) / 2 with ht0
  have hq0 : 2 ^ (v + 1) + 1 + 2 * t0 = q := by omega
  have ht : t0 ∈ Finset.range (2 ^ v) := by rw [Finset.mem_range]; omega
  rw [G_eq]
  have := Finset.dvd_prod_of_mem (fun t => 2 ^ (v + 1) + 1 + 2 * t) ht
  rwa [hq0] at this

/-- every odd number above `1` lies in a dyadic window -/
lemma window_of {q : ℕ} (hodd : q % 2 = 1) (h1 : 1 < q) :
    ∀ n, q < 2 ^ (n + 1) → ∃ v, v < n ∧ 2 ^ (v + 1) < q ∧ q < 2 ^ (v + 2) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rcases Nat.lt_or_ge q (2 ^ (n + 1)) with h' | h'
    · obtain ⟨v, hv, hv1, hv2⟩ := ih h'
      exact ⟨v, by omega, hv1, hv2⟩
    · have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      exact ⟨n, by omega, by omega, h⟩

/-- the primality certificate: the size and residue tests, and no common factor with the window
products up to the square root -/
lemma prime_of_checks {f : ℕ} (hb : base f = true)
    (hw : ∀ v, 1 ≤ v → v < 21 → 4 ^ (v + 1) ≤ f → Nat.gcd f (G v) = 1) : f.Prime := by
  unfold base at hb
  rw [Bool.or_eq_true, Bool.or_eq_true] at hb
  rcases hb with (h2 | h3) | hb
  · rw [Nat.eq_of_beq_eq_true h2]; exact Nat.prime_two
  · rw [Nat.eq_of_beq_eq_true h3]; exact Nat.prime_three
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨hodd, hthree⟩, hfive⟩, hsize⟩ := hb
  have hodd' : f % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hthree' : f % 3 ≠ 0 := Nat.ne_of_beq_eq_false hthree
  have hfive' : 5 ≤ f := Nat.le_of_ble_eq_true hfive
  have hsize' : f < 17592186044416 := by rw [Nat.blt_eq] at hsize; exact hsize
  by_contra hnp
  have hp : f.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : f.minFac ∣ f := Nat.minFac_dvd f
  have hsq : f.minFac ^ 2 ≤ f := Nat.minFac_sq_le_self (by omega) hnp
  set p := f.minFac with hpdef
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpd
    omega
  have hp3 : p ≠ 3 := by
    intro h
    rw [h] at hpd
    omega
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp1 : 1 < p := hp.one_lt
  have hlt : p < 2 ^ (21 + 1) := by
    by_contra hge
    have h4 : (4194304 : ℕ) ≤ p := by
      have : (2 : ℕ) ^ (21 + 1) = 4194304 := by norm_num
      omega
    have := Nat.mul_le_mul h4 h4
    rw [sq] at hsq
    omega
  obtain ⟨v, hv, hv1, hv2⟩ := window_of hpodd hp1 21 hlt
  have hv0 : 1 ≤ v := by
    by_contra h0
    have e : v = 0 := by omega
    rw [e] at hv1 hv2
    norm_num at hv1 hv2
    omega
  have hbig : 4 ^ (v + 1) ≤ f := by
    calc 4 ^ (v + 1) = (2 ^ (v + 1)) ^ 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hv1.le 2
      _ ≤ f := hsq
  have hg := hw v hv0 hv hbig
  have := Nat.dvd_gcd hpd (win_spec hpodd hv1 hv2)
  rw [hg] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma wchk_spec {v i j f : ℕ} (h : wchk v = true) (hi : i < 16) (hj : j < 16) (hf : f ∈ row i j)
    (hbig : 4 ^ (v + 1) ≤ f) : Nat.gcd f (G v) = 1 := by
  unfold wchk at h
  rw [fz_eq] at h
  have h2 := List.all_eq_true.mp (allB_spec _ _ (allB_spec _ _ h i hi) j hj) f hf
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · rw [Nat.blt_eq] at h2
    have e : Nat.pow 4 (Nat.succ v) = 4 ^ (v + 1) := rfl
    omega
  · exact Nat.eq_of_beq_eq_true h2

/-! ### The identity and its reduction modulo `q` -/

lemma pl_succ (M d : ℕ) : pl M (d + 1) = pl M d * (M + (d + 1)) := rfl

lemma pd_succ (M d : ℕ) : pd M (d + 1) = pd M d * (2 * (2 * M + (2 * d + 1))) := rfl

lemma shift (M : ℕ) : ∀ d, Nat.centralBinom (M + d) * pl M d = Nat.centralBinom M * pd M d := by
  intro d
  induction d with
  | zero =>
    have e1 : pl M 0 = 1 := rfl
    have e2 : pd M 0 = 1 := rfl
    rw [e1, e2, Nat.add_zero]
  | succ d ih =>
    rw [pl_succ, pd_succ]
    have h := Nat.succ_mul_centralBinom_succ (M + d)
    calc Nat.centralBinom (M + (d + 1)) * (pl M d * (M + (d + 1)))
        = (M + d + 1) * Nat.centralBinom (M + d + 1) * pl M d := by rw [← add_assoc]; ring
      _ = 2 * (2 * (M + d) + 1) * Nat.centralBinom (M + d) * pl M d := by rw [h]
      _ = 2 * (2 * (M + d) + 1) * (Nat.centralBinom (M + d) * pl M d) := by ring
      _ = 2 * (2 * (M + d) + 1) * (Nat.centralBinom M * pd M d) := by rw [ih]
      _ = Nat.centralBinom M * (pd M d * (2 * (2 * M + (2 * d + 1)))) := by ring

lemma pl_mod (q d1 : ℕ) : ∀ d, pl (q * d1) d ≡ pl 0 d [MOD q] := by
  intro d
  induction d with
  | zero => exact Nat.ModEq.refl _
  | succ d ih =>
    rw [pl_succ, pl_succ]
    have h : q * d1 ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right q d1)
    exact ih.mul (h.add_right (d + 1))

lemma pd_mod (q d1 : ℕ) : ∀ d, pd (q * d1) d ≡ pd 0 d [MOD q] := by
  intro d
  induction d with
  | zero => exact Nat.ModEq.refl _
  | succ d ih =>
    rw [pd_succ, pd_succ]
    have h : q * d1 ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right q d1)
    exact ih.mul (((h.mul_left 2).add_right (2 * d + 1)).mul_left 2)

lemma pl_zero : ∀ d, pl 0 d = d.factorial := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih => rw [pl_succ, ih, Nat.factorial_succ, zero_add, mul_comm]

/-- what `C(2m,m) ≡ 2` modulo `q ^ 3` gives for `m = q d1 + d0` -/
lemma key {q d1 d0 : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (h1 : 0 < d1) (h0 : d0 < q)
    (hc : Nat.centralBinom (q * d1 + d0) ≡ 2 [MOD q ^ 3]) :
    2 * pl (q * d1) d0 ≡ Nat.centralBinom d1 * pd (q * d1) d0 [MOD q ^ 3] ∧
      q ∣ Nat.centralBinom d1 * Nat.centralBinom d0 - 2 := by
  have hJ : Nat.centralBinom (q * d1) ≡ Nat.centralBinom d1 [MOD q ^ 3] := by
    have := OMA.R_oeis_a246133_R1_H2_R1_H2_R1.cb_pow_modEq_p3 q hq hq5 1 d1
    rwa [pow_one] at this
  have k1 : 2 * pl (q * d1) d0 ≡ Nat.centralBinom d1 * pd (q * d1) d0 [MOD q ^ 3] := by
    have e := shift (q * d1) d0
    have a1 : Nat.centralBinom (q * d1 + d0) * pl (q * d1) d0 ≡ 2 * pl (q * d1) d0 [MOD q ^ 3] :=
      hc.mul_right _
    rw [e] at a1
    exact a1.symm.trans (hJ.mul_right _)
  refine ⟨k1, ?_⟩
  have k2 : 2 * pl (q * d1) d0 ≡ Nat.centralBinom d1 * pd (q * d1) d0 [MOD q] :=
    k1.of_dvd (dvd_pow_self q (by norm_num))
  have e0 : Nat.centralBinom d0 * d0.factorial = pd 0 d0 := by
    have := shift 0 d0
    rwa [zero_add, pl_zero, Nat.centralBinom_zero, one_mul] at this
  have k3 : 2 * d0.factorial ≡ Nat.centralBinom d1 * Nat.centralBinom d0 * d0.factorial [MOD q] := by
    rw [mul_assoc, e0, ← pl_zero]
    exact (((pl_mod q d1 d0).mul_left 2).symm.trans k2).trans ((pd_mod q d1 d0).mul_left _)
  have hcop : Nat.gcd q d0.factorial = 1 := by
    apply (Nat.Prime.coprime_iff_not_dvd hq).mpr
    intro hd
    have := (Nat.Prime.dvd_factorial hq).mp hd
    omega
  have k4 : 2 ≡ Nat.centralBinom d1 * Nat.centralBinom d0 [MOD q] :=
    Nat.ModEq.cancel_right_of_coprime hcop k3
  have two : 2 ≤ Nat.centralBinom d1 * Nat.centralBinom d0 := by
    have a := Nat.two_le_centralBinom d1 h1
    have b := Nat.centralBinom_pos d0
    calc 2 = 2 * 1 := rfl
      _ ≤ Nat.centralBinom d1 * Nat.centralBinom d0 := Nat.mul_le_mul a b
  exact (Nat.modEq_iff_dvd' two).mp k4

/-! ### The kernel checks -/

set_option maxHeartbeats 0 in
/-- the factorisations and the congruences -/
def cR : PLift (allB (fun i => allB (fun j => rowOK i j) 16) 16 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- windows `v = 1, ..., 18`: no listed factor has a prime factor between `4` and `2 ^ 20` below its
square root -/
def cA : PLift (allB (fun i => wchk (Nat.succ i)) 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- the same for the primes between `2 ^ 20` and `2 ^ 21` -/
def cB : PLift (wchk 19 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- the same for the primes between `2 ^ 21` and `2 ^ 22` -/
def cC : PLift (wchk 20 = true) := ⟨by decide +kernel⟩

lemma wchk_all {v : ℕ} (h1 : 1 ≤ v) (h2 : v < 21) : wchk v = true := by
  rcases Nat.lt_or_ge v 19 with h | h
  · have h3 : wchk (Nat.succ (v - 1)) = true := allB_spec _ _ cA.down (v - 1) (by omega)
    have e : Nat.succ (v - 1) = v := by omega
    rwa [e] at h3
  · rcases Nat.lt_or_ge v 20 with h' | h'
    · have e : v = 19 := by omega
      rw [e]; exact cB.down
    · have e : v = 20 := by omega
      rw [e]; exact cC.down

/-- a prime `q ≥ 5` above `d0` that divides `C(2 d1, d1) C(2 d0, d0) - 2` fails the congruence -/
lemma row_spec {i j q : ℕ} (hi : i < 16) (hj : j < 16) (hpar : (i + j) % 2 = 1) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hqd : j + 1 < q)
    (hdvd : q ∣ Nat.centralBinom (i + 1) * Nat.centralBinom (j + 1) - 2) :
    bad (i + 1) (j + 1) q = true := by
  have h := allB_spec _ _ (allB_spec _ _ cR.down i hi) j hj
  unfold rowOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have := Nat.eq_of_beq_eq_true h
    have e : Nat.mod (Nat.add i j) 2 = (i + j) % 2 := rfl
    omega
  rw [Bool.and_eq_true] at h
  obtain ⟨hprod, hall⟩ := h
  have hprod' : (row i j).prod = cb (i + 1) * cb (j + 1) - 2 := Nat.eq_of_beq_eq_true hprod
  rw [cb_eq, cb_eq] at hprod'
  rw [← hprod'] at hdvd
  obtain ⟨f, hf, hqf⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
  have hfa := List.all_eq_true.mp hall f hf
  rw [Bool.and_eq_true] at hfa
  obtain ⟨hbase, hrest⟩ := hfa
  have hfp : f.Prime :=
    prime_of_checks hbase (fun v hv1 hv2 hbig => wchk_spec (wchk_all hv1 hv2) hi hj hf hbig)
  have hqf' : q = f := (Nat.prime_dvd_prime_iff_eq hq hfp).mp hqf
  rw [← hqf'] at hrest
  rw [Bool.or_eq_true, Bool.or_eq_true] at hrest
  rcases hrest with (h5 | hle) | hbad
  · rw [Nat.blt_eq] at h5; omega
  · have := Nat.le_of_ble_eq_true hle
    omega
  · exact hbad

lemma bad_spec {d1 d0 q : ℕ} (h : bad d1 d0 q = true) :
    ¬ 2 * pl (q * d1) d0 ≡ cb d1 * pd (q * d1) d0 [MOD q ^ 3] := by
  intro hc
  unfold bad at h
  rw [Bool.not_eq_true'] at h
  exact Nat.ne_of_beq_eq_false h hc

theorem family (q m : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hodd : Odd m) (hnd : ¬ q ∣ m) (hlt : q < m)
    (h1 : m / q ≤ 16) (h0 : m % q ≤ 16) : ¬ Nat.centralBinom m ≡ 2 [MOD q ^ 3] := by
  intro hc
  have hd0q : m % q < q := Nat.mod_lt m hq.pos
  have hd0pos : 0 < m % q := by
    rcases Nat.eq_zero_or_pos (m % q) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnd
    · exact h
  have hd1pos : 0 < m / q := Nat.div_pos hlt.le hq.pos
  obtain ⟨i, hi⟩ : ∃ i, m / q = i + 1 := ⟨m / q - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, m % q = j + 1 := ⟨m % q - 1, by omega⟩
  have hm : q * (i + 1) + (j + 1) = m := by
    rw [← hi, ← hj]
    exact Nat.div_add_mod m q
  rw [← hm] at hc hodd
  obtain ⟨k1, k2⟩ := key hq hq5 (Nat.succ_pos i) (by omega) hc
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
  have hpar : (i + j) % 2 = 1 := by
    have h2 := Nat.odd_iff.mp hodd
    have e : q * (i + 1) + (j + 1) = 2 * (t * (i + 1)) + (i + j + 2) := by rw [ht]; ring
    rw [e] at h2
    omega
  have hbad := row_spec (i := i) (j := j) (by omega) (by omega) hpar hq hq5 (by omega) k2
  rw [← cb_eq] at k1
  exact bad_spec hbad k1

end TwoDigit
theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := TwoDigit.family
