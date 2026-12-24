import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1

-- Credit: @Pampasgras

/-!
For every odd `a` with `1 < a ≤ 61` and every prime `q > 2 a`, `q ^ 3` does not divide
`C(2a,a) - 2`. All arithmetic below is run by the kernel on literals.

Let `V a` be `C(2a,a) - 2` without its prime factors up to `2 a`. For each dyadic window
`(2 ^ (v + 1), 2 ^ (v + 2))`, `v = 1, ..., 20`, let `G v` be the product of the odd numbers
in the window; every prime of the window divides `G v` exactly once. The check
`gcd (V a / gcd (V a) (G v)) (G v) = 1` shows that no prime of the window divides `V a`
twice. Above `2 ^ 22` the same test runs on 14 blocks of `2 ^ 20` consecutive odd numbers. `smallPrimes a` lists the primes between `2 a` and `2 ^ 25` that divide `V a`, and
`W a = V a / (smallPrimes a).prod` has no prime factor below `2 ^ 25`. A prime `q > 2 ^ 25` with
`q ^ 3 ∣ V a` has `q ^ 3 ∣ W a`; this is impossible when `W a < 2 ^ 75`, and when
`W a < 2 ^ 100` it forces `W a = q ^ 3`, which a cube root bracket `ct a` rules out.
-/

namespace SmallCofactor

/-- exact central binomial coefficient by its recurrence -/
def cb : ℕ → ℕ :=
  Nat.rec 1 (fun k c => Nat.div (Nat.mul c (Nat.add (Nat.mul 4 k) 2)) (Nat.succ k))

def allB (f : ℕ → Bool) : ℕ → Bool := Nat.rec true (fun k b => b && f k)

/-- evaluate `x` first, then apply `f` -/
def fz (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

def fac : ℕ → ℕ := Nat.rec 1 (fun k a => Nat.mul a (Nat.succ k))

/-- divide `s` by its gcd with `E`, `f` times -/
def st (E : ℕ) : ℕ → ℕ → ℕ := Nat.rec (fun s => s) (fun _ g s => g (Nat.div s (Nat.gcd s E)))

/-- `C(2a,a) - 2` without its prime factors up to `2 a` -/
def V (a : ℕ) : ℕ := st (fac (Nat.mul 2 a)) 3 (Nat.sub (cb a) 2)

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

/-- the primes between `2 a` and `2 ^ 25` that divide `C(2a,a) - 2` -/
def smallPrimes : ℕ → List ℕ
  | 9 => [37, 73]
  | 11 => [53]
  | 13 => [263]
  | 15 => [1913, 40543]
  | 17 => [53, 4481]
  | 19 => [198197]
  | 23 => [4817, 70241]
  | 25 => [101, 601, 490003]
  | 27 => [73, 27551, 467651]
  | 29 => [937]
  | 31 => [450239, 5783269]
  | 33 => [144763]
  | 37 => [109, 71707]
  | 39 => [15791, 1156033]
  | 41 => [127, 223, 5713259, 19045601]
  | 43 => [433, 1875373]
  | 47 => [239, 419]
  | 49 => [197, 3323]
  | 51 => [5309]
  | 55 => [193, 443, 13513, 36947]
  | 57 => [197]
  | 59 => [10180459]
  | _ => []

/-- the integer cube root of `W a`, where it is needed -/
def ct : ℕ → ℕ
  | 45 => 373044542
  | 51 => 195978062
  | 53 => 80094061
  | 57 => 9229174181
  | 61 => 1602945558
  | _ => 0

/-- the part of `V a` without prime factors below `2 ^ 25` -/
def W (a : ℕ) : ℕ := Nat.div (V a) (smallPrimes a).prod

/-- the two gcd tests of one window with product `g`, for one `a` -/
def wa (g a : ℕ) : Bool :=
  Nat.beq (Nat.gcd (Nat.div (V a) (Nat.gcd (V a) g)) g) 1 && Nat.beq (Nat.gcd (W a) g) 1

/-- the gcd tests with the product `g`, for every odd `a` from `3` to `61` -/
def bchk (g : ℕ) : Bool := allB (fun i => wa g (Nat.add (Nat.mul 2 i) 3)) 30

/-- the tests of the window between `2 ^ (v + 1)` and `2 ^ (v + 2)` -/
def wchk (v : ℕ) : Bool := fz (G v) bchk

/-- the first number of block `b`, which holds the odd numbers between `2 ^ 22 + b * 2 ^ 21`
and `2 ^ 22 + (b + 1) * 2 ^ 21` -/
def K (b : ℕ) : ℕ := Nat.add (Nat.add 4194304 (Nat.mul b 2097152)) 1

/-- the tests of block `b` -/
def blk (b : ℕ) : Bool := fz (pf 16 (K b)) bchk

/-- the tests on `W a` -/
def fin (a : ℕ) : Bool :=
  Nat.beq (Nat.mul (W a) (smallPrimes a).prod) (V a) && Nat.blt 0 (W a) &&
  (smallPrimes a).all (fun x => Nat.blt 0 x && Nat.blt x 33554432) &&
  (Nat.blt (W a) (Nat.pow 2 75) ||
    (Nat.beq (Nat.gcd (V a) (fac (Nat.mul 2 a))) 1 && Nat.blt (W a) (Nat.pow 2 100) &&
      Nat.blt (Nat.pow (ct a) 3) (W a) && Nat.blt (W a) (Nat.pow (Nat.succ (ct a)) 3)))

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

lemma fac_eq : ∀ k, fac k = k.factorial := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : fac (k + 1) = fac k * (k + 1) := rfl
    rw [e, ih, Nat.factorial_succ, mul_comm]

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

/-- a prime inside a short run of odd numbers divides their product exactly once -/
lemma prod_spec {q j k : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) (hkodd : k % 2 = 1)
    (hj : 2 ^ (j + 1) ≤ k) (h1 : k ≤ q) (h2 : q < k + 2 ^ (j + 1)) :
    q ∣ ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) ∧
      ¬ q ^ 2 ∣ ∏ t ∈ Finset.range (2 ^ j), (k + 2 * t) := by
  have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  set t0 := (q - k) / 2 with ht0
  have hq0 : k + 2 * t0 = q := by omega
  have ht : t0 ∈ Finset.range (2 ^ j) := by rw [Finset.mem_range]; omega
  constructor
  · have := Finset.dvd_prod_of_mem (fun t => k + 2 * t) ht
    rwa [hq0] at this
  · rw [← Finset.mul_prod_erase _ _ ht, hq0, sq]
    intro hd
    have hd' := Nat.dvd_of_mul_dvd_mul_left hq.pos hd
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

lemma win_spec {q v : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) (h1 : 2 ^ (v + 1) < q)
    (h2 : q < 2 ^ (v + 2)) : q ∣ G v ∧ ¬ q ^ 2 ∣ G v := by
  have hp2 : 2 ^ (v + 2) = 2 * 2 ^ (v + 1) := by ring
  have hp1 : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  rw [G_eq]
  exact prod_spec hq hqodd (by omega) (by omega) (by omega) (by omega)

lemma blk_prod_spec {q b : ℕ} (hq : q.Prime) (hqodd : q % 2 = 1) (h1 : 4194304 + b * 2097152 < q)
    (h2 : q < 4194304 + (b + 1) * 2097152) : q ∣ pf 16 (K b) ∧ ¬ q ^ 2 ∣ pf 16 (K b) := by
  have e : K b = 4194304 + b * 2097152 + 1 := rfl
  have e2 : (2 : ℕ) ^ (20 + 1) = 2097152 := by norm_num
  rw [pf_eq, e]
  exact prod_spec hq hqodd (by omega) (by omega) (by omega) (by omega)

lemma st_spec {q E e : ℕ} (hq : q.Prime) (hE : ¬ q ∣ E) :
    ∀ f s, q ^ e ∣ s → q ^ e ∣ st E f s := by
  intro f
  induction f with
  | zero => intro s h; exact h
  | succ f ih =>
    intro s h
    have e' : st E (f + 1) s = st E f (s / Nat.gcd s E) := rfl
    rw [e']
    apply ih
    have hc : Nat.Coprime (q ^ e) (Nat.gcd s E) :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr
        (fun hd => hE (hd.trans (Nat.gcd_dvd_right s E))))
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left s E)]
    exact h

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

lemma bchk_spec {g i q : ℕ} (h : bchk g = true) (hi : i < 30) (hq : q.Prime)
    (hG : q ∣ g) (hG2 : ¬ q ^ 2 ∣ g) : ¬ q ^ 2 ∣ V (2 * i + 3) ∧ ¬ q ∣ W (2 * i + 3) := by
  have hi2 : wa g (2 * i + 3) = true := allB_spec _ _ h i hi
  unfold wa at hi2
  rw [Bool.and_eq_true] at hi2
  set S := V (2 * i + 3) with hSdef
  have ha : Nat.gcd (S / Nat.gcd S g) g = 1 := Nat.eq_of_beq_eq_true hi2.1
  have hb : Nat.gcd (W (2 * i + 3)) g = 1 := Nat.eq_of_beq_eq_true hi2.2
  constructor
  · intro hS
    have hqS : q ∣ S := (dvd_pow_self q (by norm_num)).trans hS
    have hqr : q ∣ S / Nat.gcd S g := by
      by_contra hn
      have hc : Nat.Coprime (q ^ 2) (S / Nat.gcd S g) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn)
      have : q ^ 2 ∣ Nat.gcd S g := by
        apply hc.dvd_of_dvd_mul_right
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left S g)]
        exact hS
      exact hG2 (this.trans (Nat.gcd_dvd_right S g))
    have := Nat.dvd_gcd hqr hG
    rw [ha] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  · intro hd
    have := Nat.dvd_gcd hd hG
    rw [hb] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)

lemma fin_spec {a q : ℕ} (h : fin a = true)
    (hw : ∀ r : ℕ, r.Prime → 2 * a < r → r < 33554432 → ¬ r ∣ W a)
    (hq : q.Prime) (hT : 33554432 ≤ q) : ¬ q ^ 3 ∣ V a := by
  unfold fin at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨hmul, hpos⟩, hall⟩, hcase⟩ := h
  have hmul' : W a * (smallPrimes a).prod = V a := Nat.eq_of_beq_eq_true hmul
  have hpos' : 0 < W a := by rw [Nat.blt_eq] at hpos; exact hpos
  have hall' : ∀ x ∈ smallPrimes a, 0 < x ∧ x < 33554432 := by
    intro x hx
    have hx' : (Nat.blt 0 x && Nat.blt x 33554432) = true := List.all_eq_true.mp hall x hx
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hx'
    exact hx'
  intro hd
  have hnP : ¬ q ∣ (smallPrimes a).prod := by
    intro hdp
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hdp
    obtain ⟨hx0, hxT⟩ := hall' x hx
    have := Nat.le_of_dvd hx0 hqx
    omega
  have hW : q ^ 3 ∣ W a := by
    have hc : Nat.Coprime (q ^ 3) (smallPrimes a).prod :=
      Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnP)
    apply hc.dvd_of_dvd_mul_right
    rw [hmul']
    exact hd
  have hq3 : 33554432 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hT 3
  rcases hcase with hlt | hnc
  · have hlt' : W a < 2 ^ 75 := by rw [Nat.blt_eq] at hlt; exact hlt
    have := Nat.le_of_dvd hpos' hW
    omega
  · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hnc
    obtain ⟨⟨⟨hg, hlt⟩, hc1⟩, hc2⟩ := hnc
    have hg' : Nat.gcd (V a) (fac (2 * a)) = 1 := Nat.eq_of_beq_eq_true hg
    have hlt' : W a < 2 ^ 100 := by rw [Nat.blt_eq] at hlt; exact hlt
    have hc1' : ct a ^ 3 < W a := by rw [Nat.blt_eq] at hc1; exact hc1
    have hc2' : W a < (ct a + 1) ^ 3 := by rw [Nat.blt_eq] at hc2; exact hc2
    obtain ⟨m, hm⟩ := hW
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm; omega
      · exact h0
    have hmT : m < 33554432 := by
      by_contra hge
      have := Nat.mul_le_mul hq3 (Nat.le_of_not_lt hge)
      omega
    have hm1 : m = 1 := by
      by_contra hne
      have hr := Nat.minFac_prime hne
      have hrm : m.minFac ∣ m := Nat.minFac_dvd m
      have hrW : m.minFac ∣ W a := by rw [hm]; exact hrm.mul_left _
      have hrle : m.minFac ≤ m := Nat.le_of_dvd hm0 hrm
      rcases Nat.lt_or_ge (2 * a) m.minFac with hbig | hsmall
      · exact hw _ hr hbig (by omega) hrW
      · have hrf : m.minFac ∣ fac (2 * a) := by
          rw [fac_eq]; exact (Nat.Prime.dvd_factorial hr).mpr hsmall
        have hrV : m.minFac ∣ V a := by rw [← hmul']; exact hrW.mul_right _
        have := Nat.dvd_gcd hrV hrf
        rw [hg'] at this
        exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    rw [hm1, mul_one] at hm
    rw [hm] at hc1' hc2'
    have h1 : ct a < q := by
      by_contra hle
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 3
      omega
    have h2 : q < ct a + 1 := by
      by_contra hle
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 3
      omega
    omega

/-! ### The kernel checks -/

set_option maxHeartbeats 0 in
/-- windows `v = 1, ..., 18`: the primes between `4` and `2 ^ 20` -/
def cA : PLift (allB (fun i => wchk (Nat.succ i)) 18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- the primes between `2 ^ 20` and `2 ^ 21` -/
def cB : PLift (wchk 19 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
/-- the primes between `2 ^ 21` and `2 ^ 22` -/
def cC : PLift (wchk 20 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK0 : PLift (blk 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK1 : PLift (blk 1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK2 : PLift (blk 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK3 : PLift (blk 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK4 : PLift (blk 4 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK5 : PLift (blk 5 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK6 : PLift (blk 6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK7 : PLift (blk 7 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK8 : PLift (blk 8 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK9 : PLift (blk 9 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK10 : PLift (blk 10 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK11 : PLift (blk 11 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK12 : PLift (blk 12 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cK13 : PLift (blk 13 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def cF : PLift (allB (fun i => fin (Nat.add (Nat.mul 2 i) 3)) 30 = true) := ⟨by decide +kernel⟩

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

lemma blk_all {b : ℕ} (hb : b < 14) : blk b = true := by
  interval_cases b
  · exact cK0.down
  · exact cK1.down
  · exact cK2.down
  · exact cK3.down
  · exact cK4.down
  · exact cK5.down
  · exact cK6.down
  · exact cK7.down
  · exact cK8.down
  · exact cK9.down
  · exact cK10.down
  · exact cK11.down
  · exact cK12.down
  · exact cK13.down

theorem family (a q : ℕ) (hodd : Odd a) (h1 : 1 < a) (hA : a ≤ 61) (hq : q.Prime)
    (hlt : 2 * a < q) : ¬ Nat.centralBinom a ≡ 2 [MOD q ^ 3] := by
  intro hmod
  obtain ⟨j, hj⟩ := hodd
  obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 3 := ⟨j - 1, by omega⟩
  have hi : i < 30 := by omega
  have h2 : 2 ≤ Nat.centralBinom (2 * i + 3) := Nat.two_le_centralBinom _ (by omega)
  have hdvd : q ^ 3 ∣ Nat.centralBinom (2 * i + 3) - 2 := (Nat.modEq_iff_dvd' h2).mp hmod.symm
  have hE : ¬ q ∣ fac (2 * (2 * i + 3)) := by
    rw [fac_eq, Nat.Prime.dvd_factorial hq]
    omega
  have hV : q ^ 3 ∣ V (2 * i + 3) := by
    have e : V (2 * i + 3) = st (fac (2 * (2 * i + 3))) 3 (cb (2 * i + 3) - 2) := rfl
    rw [e, cb_eq]
    exact st_spec hq hE 3 _ hdvd
  have hfin : fin (2 * i + 3) = true := allB_spec _ _ cF.down i hi
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hwin : ∀ r : ℕ, r.Prime → 2 * (2 * i + 3) < r → r < 33554432 →
      ¬ r ^ 2 ∣ V (2 * i + 3) ∧ ¬ r ∣ W (2 * i + 3) := by
    intro r hr hr1 hr2
    have hrodd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with h | h
      · omega
      · exact h
    rcases Nat.lt_or_ge r 4194304 with hlow | hhigh
    swap
    · have hb : (r - 4194304) / 2097152 < 14 := by omega
      have hw := blk_all hb
      unfold blk at hw
      rw [fz_eq] at hw
      obtain ⟨hG, hG2⟩ := blk_prod_spec (b := (r - 4194304) / 2097152) hr hrodd (by omega) (by omega)
      exact bchk_spec hw hi hr hG hG2
    obtain ⟨v, hv, hv1, hv2⟩ := window_of hrodd (by omega) 21
      (by have e : (2 : ℕ) ^ (21 + 1) = 4194304 := by norm_num
          omega)
    have hv0 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · rw [h0] at hv2; norm_num at hv2; omega
      · exact h0
    have hw := wchk_all hv0 hv
    unfold wchk at hw
    rw [fz_eq] at hw
    obtain ⟨hG, hG2⟩ := win_spec hr hrodd hv1 hv2
    exact bchk_spec hw hi hr hG hG2
  rcases Nat.lt_or_ge q 33554432 with hsmall | hbig
  · exact (hwin q hq hlt hsmall).1 ((pow_dvd_pow q (by norm_num)).trans hV)
  · exact fin_spec hfin (fun r hr hr1 hr2 => (hwin r hr hr1 hr2).2) hq hbig hV

end SmallCofactor

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro a q hodd h1 hA hq hlt
  exact SmallCofactor.family a q hodd h1 hA hq hlt
