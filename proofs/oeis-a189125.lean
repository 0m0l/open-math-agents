import OMAStatements.S_oeis_a189125
set_option maxRecDepth 100000 in
section
-- Shorter proof: the pt/nt BST trees are rebuilt from sorted node lists with computed prime factorizations.
-- Credit: @thread3d

open OMA.S_oeis_a189125

namespace OMA.P_oeis_a189125

/-! ## Part 1: Basic properties of `Expr` and `complexity` -/

lemma expr_eval_pos (e : Expr) : 1 ≤ e.eval := by
  induction e with
  | one => exact le_refl 1
  | add a b iha ihb => simp only [Expr.eval]; omega
  | mul a b iha ihb =>
    simp only [Expr.eval]
    exact Nat.mul_pos iha ihb

lemma expr_ones_pos (e : Expr) : 1 ≤ e.ones := by
  induction e with
  | one => exact le_refl 1
  | add a b iha ihb => simp only [Expr.ones]; omega
  | mul a b iha ihb => simp only [Expr.ones]; omega

def ofNatSucc : ℕ → Expr
  | 0 => .one
  | n + 1 => .add (ofNatSucc n) .one

lemma ofNatSucc_eval (n : ℕ) : (ofNatSucc n).eval = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ofNatSucc, Expr.eval, ih]

lemma complexity_set_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {k : ℕ | ∃ e : Expr, e.eval = n ∧ e.ones = k}.Nonempty := by
  refine ⟨(ofNatSucc (n - 1)).ones, ofNatSucc (n - 1), ?_, rfl⟩
  rw [ofNatSucc_eval]
  omega

lemma complexity_le_ones (e : Expr) : complexity e.eval ≤ e.ones :=
  Nat.sInf_le ⟨e, rfl, rfl⟩

lemma le_complexity {n k : ℕ} (hn : 1 ≤ n) (h : ∀ e : Expr, e.eval = n → k ≤ e.ones) :
    k ≤ complexity n := by
  apply le_csInf (complexity_set_nonempty hn)
  rintro m ⟨e, he, rfl⟩
  exact h e he

/-! ## Part 2: Selfridge upper bound `maxVal` and binary-search `selfridgeLB` -/

def maxVal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | c + 2 =>
    match c % 3 with
    | 0 => 2 * 3 ^ (c / 3)
    | 1 => 3 ^ (c / 3 + 1)
    | _ => 4 * 3 ^ (c / 3)

lemma maxVal_lt_succ (c : ℕ) : maxVal c < maxVal (c + 1) := by
  match c with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    simp only [maxVal]
    have hpow : 0 < 3 ^ (m / 3) := Nat.pos_of_ne_zero (by positivity)
    have hrem : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · have hq : (m + 1) / 3 = m / 3 := by omega
      have hr : (m + 1) % 3 = 1 := by omega
      rw [h0, hr, hq]; simp only [pow_succ]; omega
    · have hq : (m + 1) / 3 = m / 3 := by omega
      have hr : (m + 1) % 3 = 2 := by omega
      rw [h1, hr, hq]; simp only [pow_succ]; omega
    · have hq : (m + 1) / 3 = m / 3 + 1 := by omega
      have hr : (m + 1) % 3 = 0 := by omega
      rw [h2, hr, hq]; simp only [pow_succ]; omega

lemma maxVal_strictMono : StrictMono maxVal :=
  strictMono_nat_of_lt_succ maxVal_lt_succ

lemma maxVal_mono : Monotone maxVal :=
  maxVal_strictMono.monotone

lemma maxVal_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    maxVal a * maxVal b ≤ maxVal (a + b) := by
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp only [maxVal, one_mul]; exact maxVal_mono (by omega)
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp only [maxVal, mul_one]; exact maxVal_mono (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 2 := ⟨b - 2, by omega⟩
  have hsum : m + 2 + (n + 2) = (m + n + 2) + 2 := by omega
  rw [hsum]
  simp only [maxVal]
  have hq1 : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
  have hq2 : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hpow : 3 ^ (m / 3) * 3 ^ (n / 3) = 3 ^ (m / 3 + n / 3) := (pow_add 3 _ _).symm
  have hr1 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hr2 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 := by omega
    have hm : (m + n + 2) % 3 = 2 := by omega
    rw [h1, h2, hm, hd]; linarith [hpow]
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 + 1 := by omega
    have hm : (m + n + 2) % 3 = 0 := by omega
    rw [h1, h2, hm, hd]; simp only [pow_succ]; nlinarith [hpow]
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 + 1 := by omega
    have hm : (m + n + 2) % 3 = 1 := by omega
    rw [h1, h2, hm, hd]
    calc 2 * 3 ^ (m / 3) * (4 * 3 ^ (n / 3))
        = 8 * (3 ^ (m / 3) * 3 ^ (n / 3)) := by ring
      _ = 8 * 3 ^ (m / 3 + n / 3) := by rw [hpow]
      _ ≤ 9 * 3 ^ (m / 3 + n / 3) := by omega
      _ = 3 ^ (m / 3 + n / 3 + 1 + 1) := by simp only [pow_succ]; ring
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 + 1 := by omega
    have hm : (m + n + 2) % 3 = 0 := by omega
    rw [h1, h2, hm, hd]; simp only [pow_succ]; nlinarith [hpow]
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 + 1 := by omega
    have hm : (m + n + 2) % 3 = 1 := by omega
    rw [h1, h2, hm, hd]; simp only [pow_succ]; nlinarith [hpow]
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 + 1 := by omega
    have hm : (m + n + 2) % 3 = 2 := by omega
    rw [h1, h2, hm, hd]; simp only [pow_succ]; nlinarith [hpow]
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 + 1 := by omega
    have hm : (m + n + 2) % 3 = 1 := by omega
    rw [h1, h2, hm, hd]
    calc 4 * 3 ^ (m / 3) * (2 * 3 ^ (n / 3))
        = 8 * (3 ^ (m / 3) * 3 ^ (n / 3)) := by ring
      _ = 8 * 3 ^ (m / 3 + n / 3) := by rw [hpow]
      _ ≤ 9 * 3 ^ (m / 3 + n / 3) := by omega
      _ = 3 ^ (m / 3 + n / 3 + 1 + 1) := by simp only [pow_succ]; ring
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 + 1 := by omega
    have hm : (m + n + 2) % 3 = 2 := by omega
    rw [h1, h2, hm, hd]; simp only [pow_succ]; nlinarith [hpow]
  · have hd : (m + n + 2) / 3 = m / 3 + n / 3 + 2 := by omega
    have hm : (m + n + 2) % 3 = 0 := by omega
    rw [h1, h2, hm, hd]
    calc 4 * 3 ^ (m / 3) * (4 * 3 ^ (n / 3))
        = 16 * (3 ^ (m / 3) * 3 ^ (n / 3)) := by ring
      _ = 16 * 3 ^ (m / 3 + n / 3) := by rw [hpow]
      _ ≤ 18 * 3 ^ (m / 3 + n / 3) := by omega
      _ = 2 * 3 ^ (m / 3 + n / 3 + 2) := by simp only [pow_succ]; ring

lemma maxVal_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    maxVal a + maxVal b ≤ maxVal (a + b) := by
  have hm1 : maxVal 1 = 1 := rfl
  rcases eq_or_lt_of_le ha with rfl | ha2
  · rw [hm1, Nat.add_comm 1 b]
    have hlt := maxVal_lt_succ b
    omega
  rcases eq_or_lt_of_le hb with rfl | hb2
  · rw [hm1]
    have hlt := maxVal_lt_succ a
    omega
  have hva : 2 ≤ maxVal a := by
    calc 2 = maxVal 2 := rfl
    _ ≤ maxVal a := maxVal_mono ha2
  have hvb : 2 ≤ maxVal b := by
    calc 2 = maxVal 2 := rfl
    _ ≤ maxVal b := maxVal_mono hb2
  calc maxVal a + maxVal b ≤ maxVal a * maxVal b := by nlinarith
    _ ≤ maxVal (a + b) := maxVal_mul ha hb

lemma expr_eval_le_maxVal (e : Expr) : e.eval ≤ maxVal e.ones := by
  induction e with
  | one => exact le_refl 1
  | add a b iha ihb =>
    simp only [Expr.eval, Expr.ones]
    exact le_trans (Nat.add_le_add iha ihb) (maxVal_add (expr_ones_pos a) (expr_ones_pos b))
  | mul a b iha ihb =>
    simp only [Expr.eval, Expr.ones]
    exact le_trans (Nat.mul_le_mul iha ihb) (maxVal_mul (expr_ones_pos a) (expr_ones_pos b))

def bstep (n step lo : ℕ) : ℕ :=
  if Nat.blt (maxVal (lo + step)) n then lo + step else lo

def selfridgeLB (n : ℕ) : ℕ :=
  if n == 0 then 0 else
  let lo := bstep n 32 0
  let lo := bstep n 16 lo
  let lo := bstep n 8 lo
  let lo := bstep n 4 lo
  let lo := bstep n 2 lo
  let lo := bstep n 1 lo
  lo + 1

lemma bstep_lt {n step lo : ℕ} (h : maxVal lo < n) : maxVal (bstep n step lo) < n := by
  unfold bstep
  split
  · rename_i hlt
    exact Nat.blt_eq.mp hlt
  · exact h

lemma maxVal_selfridgeLB_pred_lt {n : ℕ} (hn : 1 ≤ n) :
    maxVal (selfridgeLB n - 1) < n := by
  have hne : (n == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  unfold selfridgeLB
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  have h0 : maxVal 0 < n := by simp only [maxVal]; omega
  exact bstep_lt (bstep_lt (bstep_lt (bstep_lt (bstep_lt (bstep_lt h0)))))

lemma selfridgeLB_le_ones (e : Expr) : selfridgeLB e.eval ≤ e.ones := by
  have h1 : maxVal (selfridgeLB e.eval - 1) < maxVal e.ones :=
    lt_of_lt_of_le (maxVal_selfridgeLB_pred_lt (expr_eval_pos e)) (expr_eval_le_maxVal e)
  have h2 : selfridgeLB e.eval - 1 < e.ones := maxVal_strictMono.lt_iff_lt.mp h1
  omega

/-! ## Part 3: Fast modular exponentiation and Pratt primality soundness -/

def powModGo (mod : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % mod else acc
      powModGo mod fuel ((b * b) % mod) (e / 2) acc'

def powMod (base exp mod : ℕ) : ℕ :=
  if Nat.ble mod 1 then 0 else powModGo mod 32 (base % mod) exp 1

lemma powModGo_eq (mod : ℕ) (hmod : 1 < mod) :
    ∀ fuel b e acc, e < 2 ^ fuel → acc < mod →
      powModGo mod fuel b e acc = (acc * b ^ e) % mod := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he hacc
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp only [powModGo, pow_zero, mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | succ fuel ih =>
    intro b e acc he hacc
    simp only [powModGo]
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · have hbe0 : (e == 0) = false := by simp [he0]
      rw [hbe0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he; omega
      have hmod_pos : 0 < mod := by omega
      have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · have hb : (e % 2 == 1) = true := by simp [hodd]
        simp only [hb, ↓reduceIte]
        rw [ih ((b * b) % mod) (e / 2) ((acc * b) % mod) hdiv_lt (Nat.mod_lt _ hmod_pos)]
        have hpow : b ^ e = b * (b * b) ^ (e / 2) := by
          conv_lhs => rw [hsplit, hodd]
          rw [pow_add, pow_one, pow_mul, sq]
          ring
        rw [hpow]
        calc ((acc * b % mod) * (b * b % mod) ^ (e / 2)) % mod
            = ((acc * b % mod) * (((b * b % mod) ^ (e / 2)) % mod)) % mod := by
                rw [Nat.mul_mod_mod]
          _ = ((acc * b % mod) * (((b * b) ^ (e / 2)) % mod)) % mod := by
                rw [← Nat.pow_mod]
          _ = ((acc * b) * ((b * b) ^ (e / 2))) % mod := by
                rw [← Nat.mul_mod]
          _ = (acc * (b * (b * b) ^ (e / 2))) % mod := by
                congr 1; ring
      · have heven : e % 2 = 0 := by omega
        have hb : (e % 2 == 1) = false := by simp [heven]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [ih ((b * b) % mod) (e / 2) acc hdiv_lt hacc]
        have hpow : b ^ e = (b * b) ^ (e / 2) := by
          conv_lhs => rw [hsplit, heven, add_zero, pow_mul, sq]
        rw [hpow]
        calc (acc * (b * b % mod) ^ (e / 2)) % mod
            = (acc * (((b * b % mod) ^ (e / 2)) % mod)) % mod := by
                rw [Nat.mul_mod_mod]
          _ = (acc * (((b * b) ^ (e / 2)) % mod)) % mod := by
                rw [← Nat.pow_mod]
          _ = (acc * ((b * b) ^ (e / 2))) % mod := by
                rw [Nat.mul_mod_mod]

lemma powMod_eq {base exp mod : ℕ} (hmod : 1 < mod) (hexp : exp < 2 ^ 32) :
    powMod base exp mod = base ^ exp % mod := by
  unfold powMod
  have hble : Nat.ble mod 1 = false := by
    rw [Bool.eq_false_iff]; intro h; have := Nat.le_of_ble_eq_true h; omega
  rw [hble]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [powModGo_eq mod hmod 32 (base % mod) exp 1 hexp hmod, one_mul, ← Nat.pow_mod]

def pfacsProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * pfacsProd rest

lemma prime_mem_pfacs_of_dvd {pfacs : List (ℕ × ℕ)} {r : ℕ}
    (hprimes : ∀ pe ∈ pfacs, Nat.Prime pe.1) (hr : Nat.Prime r) (hdvd : r ∣ pfacsProd pfacs) :
    ∃ e, (r, e) ∈ pfacs := by
  induction pfacs with
  | nil =>
    simp only [pfacsProd] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hr.ne_one
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [pfacsProd] at hdvd
    have hp : Nat.Prime p := hprimes (p, e) (by simp)
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hrp : r ∣ p := hr.dvd_of_dvd_pow h1
      have heq : r = p := (hp.eq_one_or_self_of_dvd r hrp).resolve_left hr.ne_one
      subst heq
      exact ⟨e, by simp⟩
    · obtain ⟨e', he'⟩ := ih (fun x hx => hprimes x (by simp [hx])) h2
      exact ⟨e', by simp [he']⟩

lemma prime_of_sub_one_le_totient {p : ℕ} (hp2 : 2 ≤ p) (h : p - 1 ≤ Nat.totient p) :
    Nat.Prime p := by
  by_contra hnp
  have hlt : Nat.totient p < p - 1 := by
    rw [Nat.totient_eq_card_coprime]
    have hsub : (Finset.range p).filter p.Coprime ⊂ Finset.Ico 1 p := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.mem_Ico]
        refine ⟨?_, hx.1⟩
        by_contra hx0
        have : x = 0 := by omega
        subst this
        have := hx.2
        simp only [Nat.coprime_zero_right] at this
        omega
      · intro heq
        have hcomp : ∃ d, d ∣ p ∧ 1 < d ∧ d < p := by
          obtain ⟨d, hd, hdp⟩ := Nat.exists_prime_and_dvd (by omega : p ≠ 1)
          have hne : d ≠ p := by intro h; subst h; exact hnp hd
          exact ⟨d, hdp, hd.one_lt, lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdp) hne⟩
        obtain ⟨d, hdp, hd1, hdp_lt⟩ := hcomp
        have hmem : d ∈ Finset.Ico 1 p := by simp [Finset.mem_Ico]; omega
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_range] at hmem
        have hgcd : d ∣ Nat.gcd p d := Nat.dvd_gcd hdp (dvd_refl d)
        rw [hmem.2.gcd_eq_one] at hgcd
        have := Nat.le_of_dvd (by omega) hgcd
        omega
    have hcard := Finset.card_lt_card hsub
    simpa only [Nat.card_Ico] using hcard
  omega

lemma lucas_prime {p g : ℕ} {pfacs : List (ℕ × ℕ)}
    (hp3 : 3 ≤ p)
    (hprod : pfacsProd pfacs = p - 1)
    (hprimes : ∀ pe ∈ pfacs, Nat.Prime pe.1)
    (hfull : g ^ (p - 1) % p = 1)
    (hpart : ∀ pe ∈ pfacs, g ^ ((p - 1) / pe.1) % p ≠ 1) :
    Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  have hcop : Nat.Coprime g p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne
    have hrg : r ∣ g := dvd_trans hrdvd (Nat.gcd_dvd_left g p)
    have hrp : r ∣ p := dvd_trans hrdvd (Nat.gcd_dvd_right g p)
    have hrpow : r ∣ g ^ (p - 1) := dvd_pow hrg (by omega)
    have hrmod : r ∣ g ^ (p - 1) % p := (Nat.dvd_mod_iff hrp).mpr hrpow
    rw [hfull] at hrmod
    exact hr.ne_one (Nat.eq_one_of_dvd_one hrmod)
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime g hcop
  have huval : (u : ZMod p) = (g : ZMod p) := ZMod.coe_unitOfCoprime g hcop
  have hu_pow : ∀ k : ℕ, (u ^ k = 1) ↔ g ^ k % p = 1 := by
    intro k
    constructor
    · intro h
      have hv : ((u ^ k : (ZMod p)ˣ) : ZMod p) = (1 : ZMod p) := congrArg Units.val h
      rw [Units.val_pow_eq_pow_val, huval, ← Nat.cast_pow, ← Nat.cast_one] at hv
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hv
      rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    · intro h
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, huval, ← Nat.cast_pow, ← Nat.cast_one]
      rw [ZMod.natCast_eq_natCast_iff']
      rw [h, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one ((hu_pow (p - 1)).mpr hfull)
  have hord_pos : 0 < orderOf u := by
    have : 0 < p - 1 := by omega
    exact Nat.pos_of_dvd_of_pos hord_dvd this
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    have hq_gt : 1 < (p - 1) / orderOf u := by
      have hm := Nat.mul_div_cancel' hord_dvd
      nlinarith
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : (p - 1) / orderOf u ≠ 1)
    have hr_pm1 : r ∣ p - 1 := dvd_trans hrdvd (Nat.div_dvd_of_dvd hord_dvd)
    rw [← hprod] at hr_pm1
    obtain ⟨e, hmem⟩ := prime_mem_pfacs_of_dvd hprimes hr hr_pm1
    have hord_div : orderOf u ∣ (p - 1) / r := by
      obtain ⟨c, hc⟩ := hrdvd
      refine ⟨c, ?_⟩
      have hm := Nat.mul_div_cancel' hord_dvd
      rw [hc] at hm
      have hrpos : 0 < r := hr.pos
      have : r * (orderOf u * c) = p - 1 := by linarith
      rw [← this, Nat.mul_div_right _ hrpos]
    have h1 : u ^ ((p - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_div
    exact hpart (r, e) hmem ((hu_pow _).mp h1)
  have hcard_ge : p - 1 ≤ Nat.totient p := by
    have hdvd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rw [hord_eq, ZMod.card_units_eq_totient] at hdvd
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd
  exact prime_of_sub_one_le_totient (by omega) hcard_ge

/-! ## Part 4: Binary search tree lookup without ordering invariant -/

inductive BST (α : Type) : Type
  | E : BST α
  | N : ℕ → α → BST α → BST α → BST α

def BST.lookup {α : Type} : BST α → ℕ → Option α
  | .E, _ => none
  | .N k v l r, x =>
    if x == k then some v
    else if Nat.blt x k then l.lookup x
    else r.lookup x

def BST.all {α : Type} (f : ℕ → α → Bool) : BST α → Bool
  | .E => true
  | .N k v l r => f k v && l.all f && r.all f

lemma BST.lookup_all {α : Type} {t : BST α} {f : ℕ → α → Bool} {x : ℕ} {v : α}
    (hall : t.all f = true) (hlook : t.lookup x = some v) : f x v = true := by
  induction t with
  | E => simp [BST.lookup] at hlook
  | N k w l r ihl ihr =>
    simp only [BST.all, Bool.and_eq_true] at hall
    simp only [BST.lookup] at hlook
    split at hlook
    · rename_i heq
      simp only [beq_iff_eq] at heq
      injection hlook with hv
      subst heq; subst hv; exact hall.1.1
    · split at hlook
      · exact ihl hall.1.2 hlook
      · exact ihr hall.2 hlook

/-! ## Part 5: Pratt prime table checker and soundness -/

abbrev PrimeData := ℕ × List (ℕ × ℕ)

def isCertPrime (pt : BST PrimeData) (p : ℕ) : Bool :=
  (pt.lookup p).isSome

def checkPrime (pt : BST PrimeData) (p : ℕ) (d : PrimeData) : Bool :=
  if p == 2 then true
  else
    let (g, pfacs) := d
    Nat.ble 3 p && Nat.blt p 4294967296 && Nat.ble 1 g && Nat.blt g p &&
    (pfacsProd pfacs == p - 1) &&
    (pfacs.all fun pe => Nat.blt pe.1 p && isCertPrime pt pe.1) &&
    (powMod g (p - 1) p == 1) &&
    (pfacs.all fun pe => powMod g ((p - 1) / pe.1) p != 1)

lemma isCertPrime_prime (pt : BST PrimeData) (hall : pt.all (checkPrime pt) = true) :
    ∀ p, isCertPrime pt p = true → Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hcert
    unfold isCertPrime at hcert
    cases hlook : pt.lookup p with
    | none => simp [hlook] at hcert
    | some d =>
      have hchk := BST.lookup_all hall hlook
      unfold checkPrime at hchk
      by_cases hp2 : p = 2
      · subst hp2; exact Nat.prime_two
      · have hne2 : (p == 2) = false := by simp [hp2]
        rw [hne2] at hchk
        rcases d with ⟨g, pfacs⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
          bne_iff_ne, ne_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hp3b, hpltb⟩, _⟩, _⟩, hprod⟩, hfacs⟩, hfull⟩, hpart⟩
        have hp3 : 3 ≤ p := Nat.le_of_ble_eq_true hp3b
        have hplt : p < 2 ^ 32 := Nat.blt_eq.mp hpltb
        have hgt1 : 1 < p := by omega
        have hprimes : ∀ pe ∈ pfacs, Nat.Prime pe.1 := by
          intro pe hmem
          have hpe := hfacs pe hmem
          exact ih pe.1 (Nat.blt_eq.mp hpe.1) hpe.2
        rw [powMod_eq hgt1 (by omega)] at hfull
        refine lucas_prime hp3 hprod hprimes hfull ?_
        intro pe hmem
        have hne := hpart pe hmem
        have hdiv_lt : (p - 1) / pe.1 < 2 ^ 32 :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        rwa [powMod_eq hgt1 hdiv_lt] at hne

/-! ## Part 6: Divisor enumeration and complexity lower bound verifier -/

def allDivs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := allDivs rest
    (List.range (e + 1)).flatMap fun j => ds.map (fun d => p ^ j * d)

lemma dvd_mem_allDivs {pfacs : List (ℕ × ℕ)}
    (hprimes : ∀ pe ∈ pfacs, Nat.Prime pe.1) :
    ∀ d, d ∣ pfacsProd pfacs → d ∈ allDivs pfacs := by
  induction pfacs with
  | nil =>
    intro d hd
    simp only [pfacsProd] at hd
    simp only [allDivs, List.mem_singleton]
    exact Nat.eq_one_of_dvd_one hd
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro d hd
    simp only [pfacsProd] at hd
    have hp : Nat.Prime p := hprimes (p, e) (by simp)
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have hbmem : b ∈ allDivs rest := ih (fun x hx => hprimes x (by simp [hx])) b hb
    simp only [allDivs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨j, by omega, b, hbmem, rfl⟩

abbrev NodeData := ℕ × ℕ × List (ℕ × ℕ)

def boundOf (nt : BST NodeData) (m : ℕ) : ℕ :=
  match nt.lookup m with
  | some (k, _, _) => max (selfridgeLB m) k
  | none => selfridgeLB m

def checkNode (pt : BST PrimeData) (nt : BST NodeData) (n : ℕ) (d : NodeData) : Bool :=
  let (k, maxA, pfacs) := d
  Nat.ble 2 n && Nat.ble 2 k &&
  (pfacsProd pfacs == n) &&
  (pfacs.all fun pe => isCertPrime pt pe.1) &&
  ((allDivs pfacs).all fun div =>
    if Nat.blt 1 div && Nat.ble (div * div) n then
      Nat.ble k (boundOf nt div + boundOf nt (n / div))
    else true) &&
  ((List.range ((k - 1) / 2)).all fun c =>
    let c1 := c + 1
    Nat.ble (maxVal c1) maxA || Nat.blt (maxVal c1 + maxVal (k - 1 - c1)) n) &&
  ((List.range maxA).all fun j =>
    let a := j + 1
    Nat.ble n a || Nat.ble k (boundOf nt a + boundOf nt (n - a)))

lemma boundOf_le_ones (pt : BST PrimeData) (nt : BST NodeData)
    (hpt : pt.all (checkPrime pt) = true)
    (hnt : nt.all (checkNode pt nt) = true) :
    ∀ n, ∀ e : Expr, e.eval = n → boundOf nt n ≤ e.ones := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold boundOf
    cases hlook : nt.lookup n with
    | none =>
      intro e he
      subst he
      exact selfridgeLB_le_ones e
    | some d =>
      rcases d with ⟨k, maxA, pfacs⟩
      have hchk := BST.lookup_all hnt hlook
      unfold checkNode at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hn2b, hk2b⟩, hprod⟩, hfacs⟩, hdivs⟩, hmaxA⟩, hadds⟩
      have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn2b
      have hprimes : ∀ pe ∈ pfacs, Nat.Prime pe.1 := fun pe hmem =>
        isCertPrime_prime pt hpt pe.1 (hfacs pe hmem)
      intro e he
      apply max_le
      · rw [← he]; exact selfridgeLB_le_ones e
      · induction e with
        | one =>
          simp only [Expr.eval] at he; omega
        | mul e1 e2 ihe1 ihe2 =>
          simp only [Expr.eval] at he
          simp only [Expr.ones]
          have h1pos := expr_eval_pos e1
          have h2pos := expr_eval_pos e2
          by_cases h1 : e1.eval = 1
          · have he2 : e2.eval = n := by rw [h1, one_mul] at he; exact he
            have := ihe2 he2; omega
          · by_cases h2 : e2.eval = 1
            · have he1 : e1.eval = n := by rw [h2, mul_one] at he; exact he
              have := ihe1 he1; omega
            · have h1gt : 1 < e1.eval := by omega
              have h2gt : 1 < e2.eval := by omega
              by_cases hle : e1.eval ≤ e2.eval
              · have hdvd : e1.eval ∣ pfacsProd pfacs := by
                  rw [hprod]; exact ⟨e2.eval, he.symm⟩
                have hmem : e1.eval ∈ allDivs pfacs := dvd_mem_allDivs hprimes e1.eval hdvd
                have hdiv_chk := hdivs e1.eval hmem
                have hsq : e1.eval * e1.eval ≤ n := by nlinarith
                have hcond : Nat.blt 1 e1.eval = true ∧ Nat.ble (e1.eval * e1.eval) n = true :=
                  ⟨Nat.blt_eq.mpr h1gt, Nat.ble_eq.mpr hsq⟩
                rw [if_pos hcond] at hdiv_chk
                have hk_le : k ≤ boundOf nt e1.eval + boundOf nt (n / e1.eval) :=
                  Nat.le_of_ble_eq_true hdiv_chk
                have hq : n / e1.eval = e2.eval := by
                  rw [← he, Nat.mul_div_right _ (by omega)]
                rw [hq] at hk_le
                have hlt1 : e1.eval < n := by nlinarith
                have hlt2 : e2.eval < n := by nlinarith
                have hb1 := ih e1.eval hlt1 e1 rfl
                have hb2 := ih e2.eval hlt2 e2 rfl
                omega
              · have hdvd : e2.eval ∣ pfacsProd pfacs := by
                  rw [hprod]; exact ⟨e1.eval, by linarith⟩
                have hmem : e2.eval ∈ allDivs pfacs := dvd_mem_allDivs hprimes e2.eval hdvd
                have hdiv_chk := hdivs e2.eval hmem
                have hsq : e2.eval * e2.eval ≤ n := by nlinarith
                have hcond : Nat.blt 1 e2.eval = true ∧ Nat.ble (e2.eval * e2.eval) n = true :=
                  ⟨Nat.blt_eq.mpr h2gt, Nat.ble_eq.mpr hsq⟩
                rw [if_pos hcond] at hdiv_chk
                have hk_le : k ≤ boundOf nt e2.eval + boundOf nt (n / e2.eval) :=
                  Nat.le_of_ble_eq_true hdiv_chk
                have hq : n / e2.eval = e1.eval := by
                  rw [← he, Nat.mul_div_left _ (by omega)]
                rw [hq] at hk_le
                have hlt1 : e1.eval < n := by nlinarith
                have hlt2 : e2.eval < n := by nlinarith
                have hb1 := ih e1.eval hlt1 e1 rfl
                have hb2 := ih e2.eval hlt2 e2 rfl
                omega
        | add e1 e2 _ _ =>
          simp only [Expr.eval] at he
          simp only [Expr.ones]
          by_contra hlt
          push Not at hlt
          have h1pos := expr_eval_pos e1
          have h2pos := expr_eval_pos e2
          have ho1 := expr_ones_pos e1
          have ho2 := expr_ones_pos e2
          suffices ∀ x y : Expr, x.eval + y.eval = n → x.ones + y.ones < k →
              x.ones ≤ y.ones → False by
            by_cases hle : e1.ones ≤ e2.ones
            · exact this e1 e2 he hlt hle
            · exact this e2 e1 (by omega) (by omega) (by omega)
          intro x y hxy hsum hle
          have hx_pos := expr_ones_pos x
          have hxe_pos := expr_eval_pos x
          have hye_pos := expr_eval_pos y
          have hc_mem : x.ones - 1 ∈ List.range ((k - 1) / 2) := by
            rw [List.mem_range]; omega
          have hcm := hmaxA (x.ones - 1) hc_mem
          have hsub : x.ones - 1 + 1 = x.ones := by omega
          rw [hsub] at hcm
          simp only [Bool.or_eq_true] at hcm
          have hx_le_maxA : x.eval ≤ maxA := by
            rcases hcm with h1 | h2
            · exact le_trans (expr_eval_le_maxVal x) (Nat.le_of_ble_eq_true h1)
            · have hlt_n : maxVal x.ones + maxVal (k - 1 - x.ones) < n :=
                Nat.blt_eq.mp h2
              have hxe := expr_eval_le_maxVal x
              have hye := le_trans (expr_eval_le_maxVal y) (maxVal_mono (by omega : y.ones ≤ k - 1 - x.ones))
              omega
          have ha_mem : x.eval - 1 ∈ List.range maxA := by
            rw [List.mem_range]; omega
          have ham := hadds (x.eval - 1) ha_mem
          have hasub : x.eval - 1 + 1 = x.eval := by omega
          rw [hasub] at ham
          simp only [Bool.or_eq_true] at ham
          rcases ham with hge | hbk
          · have := Nat.le_of_ble_eq_true hge; omega
          · have hk_le : k ≤ boundOf nt x.eval + boundOf nt (n - x.eval) :=
              Nat.le_of_ble_eq_true hbk
            have hy_eq : n - x.eval = y.eval := by omega
            rw [hy_eq] at hk_le
            have hbx := ih x.eval (by omega) x rfl
            have hby := ih y.eval (by omega) y rfl
            omega

/-! ## Part 7: Explicit expression of complexity 63 for p = 353942783 -/

def expr2 : Expr := .add .one .one
def expr3 : Expr := .add expr2 .one

def exprPow (e : Expr) : ℕ → Expr
  | 0 => .one
  | 1 => e
  | n + 2 => .mul e (exprPow e (n + 1))

/-- `(2 * 3) + (1 + 2^2 * 3^2) * (2 + 3^4 * (1 + 2 * 3^10))` = 353942783 using 63 ones. -/
def witnessExpr : Expr :=
  .add
    (.mul expr2 expr3)
    (.mul
      (.add .one (.mul (exprPow expr2 2) (exprPow expr3 2)))
      (.add expr2 (.mul (exprPow expr3 4) (.add .one (.mul expr2 (exprPow expr3 10))))))

lemma witnessExpr_eval : witnessExpr.eval = 353942783 := rfl
lemma witnessExpr_ones : witnessExpr.ones = 63 := rfl

/-! ## Part 8: Certified prime table (Pratt certificates) and lower bound table -/

private def stripFac (fuel n d e : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (n, e)
  | fuel + 1 => if n % d = 0 then stripFac fuel (n / d) d (e + 1) else (n, e)

private def facAux (fuel n d : ℕ) : List (ℕ × ℕ) :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    if d * d > n then (if 1 < n then [(n, 1)] else [])
    else if n % d = 0 then
      let (n', e) := stripFac fuel n d 0
      (d, e) :: facAux fuel n' (d + 1)
    else facAux fuel n (d + 1)

private def fac (n : ℕ) : List (ℕ × ℕ) := facAux n n 2

private def buildPD (fuel : ℕ) (l : List (ℕ × ℕ)) : BST PrimeData :=
  match fuel with
  | 0 => .E
  | fuel + 1 =>
    match l with
    | [] => .E
    | _ =>
      let half := l.length / 2
      let left := l.take half
      match l.drop half with
      | [] => .E
      | (k, g) :: right => .N k (g, fac (k - 1)) (buildPD fuel left) (buildPD fuel right)

private def buildND (fuel : ℕ) (l : List (ℕ × ℕ × ℕ)) : BST NodeData :=
  match fuel with
  | 0 => .E
  | fuel + 1 =>
    match l with
    | [] => .E
    | _ =>
      let half := l.length / 2
      let left := l.take half
      match l.drop half with
      | [] => .E
      | (n, k, m) :: right => .N n (k, m, fac n) (buildND fuel left) (buildND fuel right)


def pt_00 : BST PrimeData :=
  buildPD 132 [(2,1),(3,2),(5,2),(7,3),(11,2),(13,2),(17,3),(19,2),(23,5),(29,2),(31,3),(37,2),(41,6),(43,3),(47,5),(53,2),(59,2),(61,2),(67,2),(71,7),(73,5),(79,3),(83,2),(89,3),(97,5),(101,2),(103,5),(107,2),(109,6),(113,3),(127,3),(131,2),(137,3),(139,2),(149,2),(151,6),(157,5),(163,2),(167,5),(173,2),(179,2),(181,2),(191,19),(193,5),(197,2),(199,3),(211,2),(223,3),(227,2),(229,6),(233,3),(239,7),(241,7),(251,6),(257,3),(263,5),(269,2),(271,6),(277,5),(281,3),(283,3),(293,2),(307,5),(313,10),(317,2),(331,3),(337,10),(347,2),(349,2),(353,3),(359,7),(367,6),(373,2),(379,2),(383,5),(389,2),(397,5),(401,3),(419,2),(431,7),(433,5),(439,15),(443,2),(449,3),(457,13),(461,2),(463,3),(467,2),(479,13),(491,2),(499,7),(509,2),(521,3),(523,2),(541,2),(547,2),(563,2),(577,5),(587,2),(593,3),(599,7),(601,7),(607,3),(613,2),(617,3),(619,2),(631,3),(641,3),(643,11),(647,5),(653,2),(659,2),(661,2),(677,2),(683,5),(691,3),(701,2),(709,2),(719,11),(733,6),(739,3),(743,5),(757,2),(761,6),(769,11),(787,2),(797,2),(809,3),(821,2),(827,2),(829,2),(853,2)]

def pt_01 : BST PrimeData :=
  buildPD 131 [(859,2),(863,5),(877,2),(881,3),(907,2),(911,17),(919,7),(937,5),(941,2),(947,2),(953,3),(971,6),(977,3),(997,7),(1009,11),(1019,2),(1021,10),(1031,14),(1061,2),(1069,6),(1087,3),(1103,5),(1117,2),(1123,2),(1129,11),(1151,17),(1163,5),(1181,7),(1193,3),(1201,11),(1223,5),(1229,2),(1231,3),(1259,2),(1279,3),(1289,6),(1291,2),(1297,10),(1301,2),(1319,13),(1327,3),(1361,3),(1381,2),(1399,13),(1409,3),(1423,3),(1427,2),(1429,6),(1433,3),(1451,2),(1453,2),(1459,3),(1483,2),(1489,14),(1511,11),(1531,2),(1601,3),(1613,3),(1657,11),(1663,3),(1667,2),(1693,2),(1697,3),(1699,3),(1721,3),(1723,3),(1733,2),(1811,6),(1823,5),(1847,5),(1871,14),(1901,2),(1907,2),(1913,3),(1931,2),(1979,2),(2003,5),(2011,3),(2029,2),(2063,5),(2111,7),(2129,3),(2137,10),(2153,3),(2161,23),(2179,7),(2203,5),(2213,2),(2221,2),(2239,3),(2267,2),(2281,7),(2297,5),(2351,13),(2383,5),(2437,2),(2447,5),(2459,2),(2477,2),(2531,2),(2579,2),(2633,3),(2677,2),(2683,2),(2689,19),(2729,3),(2731,3),(2749,6),(2767,3),(2801,3),(2833,5),(2837,2),(2887,5),(2897,3),(2903,5),(2939,2),(3001,14),(3041,3),(3083,2),(3121,7),(3187,2),(3209,3),(3251,6),(3253,2),(3307,2),(3413,2),(3457,7),(3511,7),(3527,5),(3559,3),(3607,5)]

def pt_10 : BST PrimeData :=
  buildPD 132 [(3701,2),(3803,2),(3833,3),(3847,5),(3851,2),(3863,5),(3877,2),(4001,3),(4007,5),(4127,5),(4201,11),(4243,2),(4259,2),(4297,5),(4337,3),(4481,3),(4561,11),(4567,3),(4651,3),(4703,5),(4729,17),(4733,5),(4783,6),(4813,2),(4931,6),(4933,2),(5081,3),(5171,2),(5189,2),(5237,3),(5273,3),(5393,3),(5557,2),(5573,2),(5683,2),(5749,2),(5783,7),(5879,11),(6011,2),(6089,3),(6113,3),(6247,5),(6343,3),(6653,2),(6679,7),(6827,2),(6947,2),(7001,3),(7229,2),(7331,2),(7351,6),(7621,2),(7639,7),(7681,17),(7691,2),(7717,2),(7727,5),(7757,2),(7841,12),(7933,2),(8599,3),(8623,3),(8629,6),(8821,2),(9029,2),(9103,6),(9133,6),(9371,2),(9467,2),(9533,2),(9629,2),(9931,10),(10159,3),(10289,3),(10313,3),(10499,2),(10909,2),(11087,5),(11119,3),(11597,3),(12251,2),(12289,11),(12433,13),(12823,3),(12923,2),(13187,2),(13219,3),(13331,2),(13757,2),(13921,7),(14173,2),(14449,22),(15193,5),(15361,7),(15737,3),(15937,7),(16001,3),(16603,2),(16889,3),(16931,2),(17299,2),(17401,11),(17609,3),(18379,3),(18433,5),(18521,3),(19333,2),(19387,2),(19403,2),(19417,5),(19507,2),(19751,7),(20963,2),(21067,2),(21751,3),(21859,2),(22157,2),(22619,2),(23201,3),(24859,2),(24907,2),(25163,2),(25849,7),(25873,10),(25889,3),(27361,7),(28729,22),(29131,2),(29363,2),(29569,17),(30097,10),(30169,7)]

def pt_11 : BST PrimeData :=
  buildPD 131 [(31601,3),(32059,2),(32359,3),(32531,2),(33997,2),(34673,3),(35759,11),(37997,2),(38197,2),(38669,2),(38767,5),(40129,7),(40627,2),(41513,3),(42499,2),(43891,3),(44587,3),(45377,3),(49739,2),(49823,5),(50971,2),(54721,11),(56431,3),(60029,2),(60773,2),(62423,5),(65063,5),(65837,2),(67289,3),(68699,2),(69197,2),(72307,3),(73189,2),(75323,2),(77347,3),(77549,2),(77551,6),(77617,10),(77687,5),(79987,2),(80149,6),(81929,3),(81931,3),(82813,2),(83477,2),(88397,2),(96179,2),(98317,6),(104593,5),(108041,6),(113153,3),(117043,2),(124847,5),(137399,11),(140009,3),(140453,2),(143879,7),(149153,3),(156059,2),(158009,3),(160883,2),(162359,7),(163859,2),(163861,6),(165083,2),(173501,2),(199967,5),(228793,10),(234089,6),(240287,5),(261017,3),(276517,2),(287291,2),(288227,2),(299951,7),(335171,2),(335173,2),(335809,7),(345647,5),(351133,7),(368689,7),(440227,2),(471923,2),(475729,13),(484853,2),(511477,2),(515951,7),(522037,2),(553901,2),(589903,6),(601943,5),(670343,5),(680657,3),(802589,2),(983173,2),(1044079,7),(1053401,6),(1106069,2),(1203887,5),(1310899,2),(1474757,2),(1573079,7),(1685441,6),(1805827,2),(1872713,3),(1902917,2),(2212141,14),(2407771,2),(2528161,7),(2621797,5),(2641363,2),(2765177,3),(2809069,6),(2949521,3),(2949523,2),(3370883,2),(5899043,2),(7865393,3),(11417507,2),(11417509,2),(14157709,2),(17697133,6),(17697139,3),(19663487,5),(29495231,17),(44242841,3),(44242843,2),(70788551,7),(117980923,2),(176971387,2),(353942783,5)]

def primeTree : BST PrimeData :=
  (.N 3643 (2,[(2,1),(3,1),(607,1)]) (.N 857 (3,[(2,3),(107,1)]) pt_00 pt_01) (.N 30187 (5,[(2,1),(3,3),(13,1),(43,1)]) pt_10 pt_11))

def nt_0000 : BST NodeData :=
  buildND 193 [(11,8,0),(17,9,0),(22,10,0),(23,11,1),(25,10,0),(26,10,0),(29,11,0),(31,11,0),(33,11,0),(34,11,0),(35,11,0),(41,12,0),(43,12,0),(44,12,0),(46,12,0),(47,13,1),(49,12,0),(50,12,0),(51,12,0),(52,12,0),(53,13,1),(58,13,0),(59,14,1),(61,13,0),(62,13,0),(65,13,0),(66,13,0),(67,14,1),(68,13,0),(69,14,1),(70,13,0),(71,14,1),(73,13,0),(74,13,0),(75,13,0),(76,13,0),(77,14,1),(78,13,0),(79,14,1),(80,13,0),(83,14,0),(85,14,0),(86,14,0),(87,14,0),(88,14,0),(89,15,1),(91,14,0),(92,14,0),(93,14,0),(94,15,1),(95,14,0),(97,14,0),(98,14,0),(99,14,0),(100,14,0),(101,15,1),(102,14,0),(103,15,1),(104,14,0),(105,14,0),(106,15,1),(107,16,2),(113,15,0),(115,15,0),(116,15,0),(118,15,0),(119,15,0),(121,15,0),(122,15,0),(124,15,0),(125,15,0),(127,15,0),(129,15,0),(130,15,0),(131,16,1),(132,15,0),(133,15,0),(134,16,1),(136,15,0),(137,16,1),(138,15,0),(139,16,1),(140,15,0),(141,16,1),(142,16,1),(143,16,1),(145,15,0),(146,15,0),(147,15,0),(148,15,0),(149,15,0),(150,15,0),(151,16,1),(152,15,0),(153,15,0),(154,16,1),(155,16,1),(156,15,0),(157,16,1),(158,16,1),(159,16,1),(160,15,0),(161,16,1),(166,16,0),(167,16,0),(170,16,0),(172,16,0),(173,17,1),(174,16,0),(175,16,0),(176,16,0),(178,16,0),(179,17,1),(182,16,0),(183,16,0),(184,16,0),(185,16,0),(186,16,0),(187,17,1),(188,16,0),(190,16,0),(191,17,1),(193,16,0),(194,16,0),(196,16,0),(197,17,1),(198,16,0),(199,16,0),(200,16,0),(201,16,0),(202,16,0),(203,17,1),(204,16,0),(205,17,1),(206,16,0),(207,17,1),(208,16,0),(209,17,1),(210,16,0),(211,17,1),(212,17,1),(213,17,1),(214,16,0),(215,17,1),(217,16,0),(218,16,0),(219,16,0),(220,16,0),(221,17,1),(222,16,0),(223,17,1),(224,16,0),(226,16,0),(227,17,1),(228,16,0),(229,17,1),(230,17,1),(231,17,1),(232,17,1),(233,16,0),(234,16,0),(235,17,1),(236,16,0),(237,16,0),(238,17,1),(239,18,2),(240,16,0),(241,17,1),(242,16,0),(247,17,0),(248,17,0),(250,17,0),(251,18,1),(255,17,0),(258,17,0),(259,17,0),(260,17,0),(261,17,0),(262,18,1),(263,19,2),(264,17,0),(265,17,0),(267,17,0),(268,18,1),(269,19,2),(272,17,0),(273,17,0),(274,18,1),(275,17,0),(276,17,0),(277,17,0),(278,18,1),(279,17,0)]

def nt_0001 : BST NodeData :=
  buildND 193 [(281,17,0),(282,17,0),(283,18,1),(284,18,1),(285,17,0),(286,17,0),(287,18,1),(289,17,0),(290,17,0),(293,17,0),(294,17,0),(296,17,0),(297,17,0),(298,17,0),(299,18,1),(300,17,0),(302,17,0),(303,17,0),(304,17,0),(305,18,1),(306,17,0),(307,18,1),(308,18,1),(309,17,0),(310,18,1),(313,17,0),(314,18,1),(315,17,0),(316,18,1),(317,19,2),(318,18,1),(319,19,2),(320,17,0),(321,17,0),(322,18,1),(323,18,1),(332,18,0),(334,18,0),(335,18,0),(337,18,0),(339,18,0),(340,18,0),(344,18,0),(345,18,0),(346,19,1),(347,20,2),(350,18,0),(355,18,0),(358,18,0),(359,18,0),(361,18,0),(367,18,0),(368,18,0),(372,18,0),(375,18,0),(376,18,0),(377,19,1),(379,18,0),(380,18,0),(381,18,0),(382,19,1),(383,18,0),(386,18,0),(387,18,0),(388,18,0),(389,19,1),(392,18,0),(393,19,1),(394,18,0),(398,18,0),(400,18,0),(401,19,1),(402,18,0),(404,18,0),(406,18,0),(410,18,0),(411,19,1),(412,18,0),(413,19,1),(414,18,0),(415,18,0),(417,18,0),(418,18,0),(419,19,1),(420,18,0),(423,18,0),(424,19,1),(425,18,0),(426,18,0),(430,18,0),(431,19,1),(435,18,0),(436,18,0),(437,19,1),(440,18,0),(441,18,0),(442,19,1),(444,18,0),(446,18,0),(448,18,0),(449,19,1),(451,18,0),(453,18,0),(454,18,0),(455,19,1),(456,18,0),(457,18,0),(458,19,1),(459,18,0),(460,19,1),(461,18,0),(462,19,1),(463,19,1),(464,18,0),(465,19,1),(466,18,0),(467,19,1),(469,18,0),(470,19,1),(471,18,0),(472,18,0),(473,18,0),(474,18,0),(475,19,1),(476,18,0),(477,19,1),(478,20,2),(479,21,3),(480,18,0),(481,18,0),(482,19,1),(483,19,1),(484,18,0),(485,18,0),(491,19,0),(496,19,0),(501,19,0),(510,19,0),(517,19,0),(522,19,0),(523,19,0),(525,19,0),(526,19,0),(527,19,0),(528,19,0),(530,19,0),(534,19,0),(535,19,0),(536,19,0),(537,20,1),(538,21,2),(539,20,1),(541,19,0),(544,19,0),(547,19,0),(548,20,1),(550,19,0),(551,20,1),(562,19,0),(563,20,1),(564,19,0),(565,19,0),(566,20,1),(570,19,0),(572,19,0),(573,20,1),(574,19,0),(575,20,1),(577,19,0),(579,19,0),(580,19,0),(581,20,1),(587,19,0),(588,19,0),(592,19,0),(593,19,0),(594,19,0),(595,20,1),(599,19,0),(601,19,0),(604,19,0),(607,19,0),(609,19,0),(610,20,1),(615,19,0),(616,20,1),(625,19,0),(627,19,0),(628,19,0),(629,19,0),(632,19,0),(633,20,1),(634,21,2)]

def nt_0010 : BST NodeData :=
  buildND 193 [(636,20,1),(637,20,1),(640,19,0),(643,19,0),(644,20,1),(646,19,0),(647,20,1),(652,19,0),(653,20,1),(655,19,0),(659,19,0),(661,19,0),(662,19,0),(663,20,1),(664,19,0),(665,19,0),(666,19,0),(667,20,1),(669,19,0),(670,20,1),(671,21,2),(674,19,0),(677,19,0),(679,19,0),(680,19,0),(682,19,0),(683,19,0),(684,19,0),(685,20,1),(686,19,0),(687,20,1),(688,20,1),(689,21,2),(690,20,1),(691,19,0),(692,20,1),(693,20,1),(694,21,2),(695,21,2),(696,19,0),(699,19,0),(700,20,1),(702,19,0),(704,19,0),(705,20,1),(706,19,0),(707,20,1),(708,19,0),(709,19,0),(710,20,1),(712,19,0),(713,20,1),(715,19,0),(716,20,1),(717,21,2),(718,20,1),(719,19,0),(722,19,0),(724,19,0),(725,20,1),(736,20,0),(737,21,1),(741,20,0),(744,20,0),(752,20,0),(753,21,1),(754,21,1),(760,20,0),(761,21,1),(763,20,0),(764,20,0),(774,20,0),(775,21,1),(778,20,0),(783,20,0),(784,20,0),(787,20,0),(796,20,0),(801,20,0),(802,21,1),(803,21,1),(804,20,0),(805,21,1),(808,20,0),(812,20,0),(821,20,0),(822,21,1),(825,20,0),(826,21,1),(827,22,2),(828,20,0),(829,21,1),(836,20,0),(847,20,0),(848,20,0),(849,21,1),(850,20,0),(852,20,0),(853,21,1),(861,20,0),(862,21,1),(863,22,2),(870,20,0),(875,20,0),(879,20,0),(880,20,0),(881,21,1),(884,20,0),(888,20,0),(892,20,0),(893,21,1),(898,20,0),(901,20,0),(906,20,0),(909,20,0),(910,21,1),(911,22,2),(913,20,0),(915,20,0),(916,21,1),(917,22,2),(919,20,0),(920,21,1),(923,20,0),(924,21,1),(926,20,0),(927,20,0),(928,20,0),(931,20,0),(932,20,0),(937,20,0),(940,20,0),(942,20,0),(944,20,0),(949,20,0),(950,21,1),(951,22,2),(953,20,0),(954,21,1),(955,21,1),(956,22,2),(957,22,2),(958,23,3),(960,20,0),(964,20,0),(965,21,1),(966,20,0),(968,20,0),(969,21,1),(979,21,0),(995,21,0),(1002,21,0),(1003,22,1),(1020,21,0),(1021,22,1),(1025,21,0),(1034,21,0),(1060,21,0),(1061,22,1),(1074,21,0),(1075,22,1),(1076,23,2),(1077,21,0),(1078,22,1),(1096,21,0),(1102,21,0),(1103,22,1),(1105,21,0),(1126,21,0),(1128,21,0),(1131,21,0),(1132,22,1),(1137,21,0),(1140,21,0),(1141,21,0),(1144,21,0),(1145,22,1),(1150,21,0),(1158,21,0),(1159,22,1),(1160,21,0),(1161,21,0),(1162,22,1),(1163,23,2),(1165,21,0),(1174,21,0),(1175,21,0),(1176,21,0),(1184,21,0),(1189,21,0),(1202,21,0),(1203,22,1),(1208,21,0)]

def nt_0011 : BST NodeData :=
  buildND 193 [(1219,22,1),(1225,21,0),(1231,21,0),(1232,22,1),(1233,22,1),(1250,21,0),(1254,21,0),(1259,21,0),(1267,21,0),(1268,22,1),(1271,21,0),(1272,22,1),(1273,21,0),(1275,21,0),(1279,21,0),(1280,21,0),(1288,21,0),(1292,21,0),(1293,22,1),(1305,21,0),(1315,21,0),(1318,21,0),(1319,22,1),(1322,21,0),(1325,21,0),(1326,22,1),(1327,23,2),(1328,21,0),(1330,21,0),(1333,21,0),(1334,22,1),(1342,21,0),(1349,21,0),(1353,21,0),(1361,21,0),(1364,21,0),(1365,21,0),(1366,21,0),(1370,21,0),(1374,21,0),(1375,22,1),(1379,21,0),(1380,22,1),(1381,23,2),(1386,21,0),(1387,21,0),(1388,22,1),(1389,22,1),(1390,23,2),(1391,24,3),(1392,21,0),(1400,21,0),(1408,21,0),(1409,21,0),(1410,22,1),(1418,21,0),(1419,21,0),(1420,22,1),(1421,23,2),(1426,21,0),(1431,21,0),(1432,21,0),(1433,22,1),(1434,23,2),(1435,23,2),(1436,22,1),(1437,22,1),(1438,21,0),(1443,21,0),(1448,21,0),(1449,21,0),(1450,22,1),(1453,21,0),(1463,22,0),(1473,22,0),(1474,23,1),(1488,22,0),(1489,23,1),(1507,22,0),(1508,23,1),(1528,22,0),(1531,22,0),(1551,22,0),(1566,22,0),(1591,22,0),(1601,22,0),(1602,22,0),(1603,23,1),(1604,22,0),(1610,22,0),(1611,22,0),(1616,22,0),(1617,23,1),(1643,22,0),(1644,23,1),(1652,22,0),(1653,23,1),(1654,24,2),(1657,22,0),(1667,22,0),(1672,22,0),(1697,22,0),(1698,23,1),(1700,22,0),(1705,22,0),(1706,23,1),(1723,22,0),(1724,23,1),(1726,22,0),(1735,22,0),(1740,22,0),(1750,22,0),(1769,22,0),(1776,22,0),(1779,22,0),(1781,22,0),(1796,22,0),(1802,22,0),(1812,22,0),(1823,22,0),(1832,22,0),(1838,22,0),(1841,22,0),(1847,22,0),(1848,23,1),(1862,22,0),(1875,22,0),(1881,22,0),(1884,22,0),(1885,23,1),(1887,22,0),(1898,22,0),(1900,22,0),(1901,23,1),(1902,24,2),(1903,25,3),(1907,22,0),(1908,23,1),(1910,22,0),(1915,22,0),(1916,23,1),(1920,22,0),(1931,22,0),(1939,22,0),(1960,22,0),(1975,22,0),(1978,22,0),(1979,23,1),(1983,22,0),(1989,22,0),(1990,23,1),(1995,22,0),(2000,22,0),(2001,23,1),(2005,22,0),(2006,23,1),(2018,22,0),(2037,22,0),(2038,22,0),(2040,22,0),(2041,23,1),(2042,24,2),(2047,22,0),(2048,22,0),(2063,22,0),(2068,22,0),(2070,22,0),(2071,23,1),(2075,22,0),(2090,22,0),(2100,22,0),(2106,22,0),(2108,22,0),(2111,22,0),(2120,22,0),(2121,23,1),(2122,24,2),(2124,22,0),(2125,23,1),(2137,22,0),(2138,22,0),(2139,23,1),(2149,22,0),(2150,22,0),(2151,23,1),(2153,22,0),(2154,23,1),(2155,23,1),(2156,24,2),(2157,22,0),(2175,22,0),(2183,22,0),(2223,23,0)]

def nt_0100 : BST NodeData :=
  buildND 193 [(2257,24,1),(2280,23,0),(2281,24,1),(2290,23,0),(2297,23,0),(2300,23,0),(2315,23,0),(2317,23,0),(2318,24,1),(2320,23,0),(2324,23,0),(2325,24,1),(2326,25,2),(2330,23,0),(2349,23,0),(2350,23,0),(2352,23,0),(2361,23,0),(2387,23,0),(2395,23,0),(2405,23,0),(2406,24,1),(2407,25,2),(2415,23,0),(2437,23,0),(2464,23,0),(2465,23,0),(2466,24,1),(2477,23,0),(2500,23,0),(2501,23,0),(2508,23,0),(2536,23,0),(2537,24,1),(2544,23,0),(2546,23,0),(2547,24,1),(2550,23,0),(2558,23,0),(2559,24,1),(2560,23,0),(2576,23,0),(2584,23,0),(2585,24,1),(2586,24,1),(2587,23,0),(2589,23,0),(2625,23,0),(2633,23,0),(2637,23,0),(2638,24,1),(2639,25,2),(2643,23,0),(2652,23,0),(2653,24,1),(2654,25,2),(2656,23,0),(2668,23,0),(2683,23,0),(2689,23,0),(2701,23,0),(2703,23,0),(2730,23,0),(2731,24,1),(2732,23,0),(2733,24,1),(2740,23,0),(2748,23,0),(2749,23,0),(2750,24,1),(2751,25,2),(2757,23,0),(2760,23,0),(2761,24,1),(2762,25,2),(2772,23,0),(2778,23,0),(2781,23,0),(2782,24,1),(2784,23,0),(2793,23,0),(2800,23,0),(2801,24,1),(2809,23,0),(2820,23,0),(2833,23,0),(2836,23,0),(2837,23,0),(2842,23,0),(2847,23,0),(2862,23,0),(2872,23,0),(2874,23,0),(2896,23,0),(2897,24,1),(2899,23,0),(2900,24,1),(2906,23,0),(2911,23,0),(2926,24,0),(2948,24,0),(3056,24,0),(3062,24,0),(3063,25,1),(3102,24,0),(3107,24,0),(3113,24,0),(3182,24,0),(3183,25,1),(3206,24,0),(3208,24,0),(3209,25,1),(3220,24,0),(3222,24,0),(3231,24,0),(3233,24,0),(3234,25,1),(3286,24,0),(3307,24,0),(3308,25,1),(3334,24,0),(3335,25,1),(3344,24,0),(3353,24,0),(3395,24,0),(3396,25,1),(3411,24,0),(3412,25,1),(3435,24,0),(3457,24,0),(3480,24,0),(3511,24,0),(3525,24,0),(3527,24,0),(3538,24,0),(3551,24,0),(3552,24,0),(3553,25,1),(3559,24,0),(3567,24,0),(3592,24,0),(3604,24,0),(3607,24,0),(3624,24,0),(3625,25,1),(3664,24,0),(3676,24,0),(3695,24,0),(3696,25,1),(3750,24,0),(3757,24,0),(3762,24,0),(3803,24,0),(3804,25,1),(3805,26,2),(3806,27,3),(3815,24,0),(3816,25,1),(3817,26,2),(3820,24,0),(3832,24,0),(3833,25,1),(3840,24,0),(3851,24,0),(3862,24,0),(3863,25,1),(3877,24,0),(3878,24,0),(3879,25,1),(3920,24,0),(3925,24,0),(3950,24,0),(3958,24,0),(3966,24,0),(3979,24,0),(3980,25,1),(3981,26,2),(3990,24,0),(4001,24,0),(4002,25,1),(4007,24,0),(4036,24,0),(4059,24,0),(4075,24,0),(4076,24,0),(4083,24,0),(4084,25,1),(4096,24,0),(4127,24,0),(4141,24,0),(4142,25,1),(4143,26,2),(4150,24,0)]

def nt_0101 : BST NodeData :=
  buildND 193 [(4180,24,0),(4200,24,0),(4201,24,0),(4222,24,0),(4243,24,0),(4244,25,1),(4249,24,0),(4250,25,1),(4278,24,0),(4279,25,1),(4297,24,0),(4307,24,0),(4308,25,1),(4309,24,0),(4310,24,0),(4311,25,1),(4312,26,2),(4314,24,0),(4315,25,1),(4337,24,0),(4350,24,0),(4389,25,0),(4561,25,0),(4580,25,0),(4594,25,0),(4600,25,0),(4630,25,0),(4640,25,0),(4651,25,0),(4652,26,1),(4655,25,0),(4660,25,0),(4661,26,1),(4698,25,0),(4699,26,1),(4703,25,0),(4774,25,0),(4783,25,0),(4790,25,0),(4809,25,0),(4812,25,0),(4813,26,1),(4814,27,2),(4830,25,0),(4833,25,0),(4851,25,0),(4929,25,0),(4931,25,0),(4932,26,1),(4933,27,2),(4961,25,0),(5002,25,0),(5016,25,0),(5081,25,0),(5093,25,0),(5094,26,1),(5100,25,0),(5117,25,0),(5118,26,1),(5152,25,0),(5169,25,0),(5170,26,1),(5171,25,0),(5172,26,1),(5174,25,0),(5178,25,0),(5189,25,0),(5205,25,0),(5237,25,0),(5250,25,0),(5251,26,1),(5266,25,0),(5267,26,1),(5273,25,0),(5308,25,0),(5312,25,0),(5343,25,0),(5353,25,0),(5402,25,0),(5406,25,0),(5461,25,0),(5462,26,1),(5496,25,0),(5514,25,0),(5523,25,0),(5524,26,1),(5544,25,0),(5573,25,0),(5586,25,0),(5645,25,0),(5674,25,0),(5683,25,0),(5694,25,0),(5724,25,0),(5725,26,1),(5749,25,0),(5755,25,0),(5793,25,0),(5794,26,1),(5795,27,2),(5800,25,0),(5812,25,0),(5822,25,0),(5852,25,0),(5899,25,0),(5932,25,0),(5936,25,0),(5937,26,1),(5944,25,0),(5945,26,1),(5949,25,0),(6002,25,0),(6003,26,1),(6011,25,0),(6041,25,0),(6044,25,0),(6088,25,0),(6089,26,1),(6111,25,0),(6112,26,1),(6113,27,2),(6114,25,0),(6124,25,0),(6125,26,1),(6126,27,2),(6157,25,0),(6166,25,0),(6204,25,0),(6213,25,0),(6214,26,1),(6225,25,0),(6226,26,1),(6227,27,2),(6242,25,0),(6314,25,0),(6318,25,0),(6319,26,1),(6324,25,0),(6340,25,0),(6364,25,0),(6365,26,1),(6366,27,2),(6374,25,0),(6375,26,1),(6377,25,0),(6411,25,0),(6412,26,1),(6416,25,0),(6417,26,1),(6418,27,2),(6419,28,3),(6439,25,0),(6440,26,1),(6447,25,0),(6461,25,0),(6462,26,1),(6466,25,0),(6467,26,1),(6468,27,2),(6472,25,0),(6502,25,0),(6506,25,0),(6572,26,0),(6643,26,0),(6669,26,0),(6670,27,1),(6679,26,0),(6688,26,0),(6824,26,0),(6827,26,0),(6870,26,0),(6945,26,0),(6960,26,0),(7033,26,0),(7050,26,0),(7054,26,0),(7083,26,0),(7118,26,0),(7183,26,0),(7229,26,0),(7249,26,0),(7250,27,1),(7311,26,0),(7315,26,0),(7328,26,0),(7337,26,0),(7392,26,0),(7409,26,0),(7431,26,0),(7500,26,0),(7514,26,0),(7524,26,0),(7610,26,0)]

def nt_0110 : BST NodeData :=
  buildND 193 [(7612,28,2),(7621,26,0),(7632,26,0),(7633,27,1),(7634,28,2),(7640,26,0),(7641,27,1),(7677,26,0),(7680,26,0),(7681,27,1),(7711,26,0),(7717,26,0),(7726,26,0),(7727,27,1),(7754,26,0),(7755,27,1),(7757,26,0),(7758,27,1),(7767,26,0),(7840,26,0),(7841,27,1),(7900,26,0),(8003,26,0),(8004,26,0),(8014,26,0),(8015,27,1),(8067,26,0),(8072,26,0),(8103,26,0),(8152,26,0),(8192,26,0),(8193,27,1),(8254,26,0),(8284,26,0),(8285,27,1),(8286,28,2),(8302,26,0),(8360,26,0),(8427,26,0),(8444,26,0),(8465,26,0),(8488,26,0),(8499,26,0),(8500,27,1),(8511,26,0),(8541,26,0),(8549,26,0),(8557,26,0),(8558,27,1),(8587,26,0),(8594,26,0),(8599,26,0),(8605,26,0),(8616,26,0),(8622,26,0),(8623,27,1),(8624,28,2),(8629,26,0),(8630,27,1),(8674,26,0),(8675,27,1),(8700,26,0),(8778,27,0),(9103,27,0),(9160,27,0),(9188,27,0),(9189,28,1),(9217,27,0),(9310,27,0),(9321,27,0),(9322,28,1),(9406,27,0),(9548,27,0),(9549,28,1),(9566,27,0),(9580,27,0),(9618,27,0),(9626,27,0),(9627,28,1),(9628,29,2),(9629,30,3),(9666,27,0),(9667,28,1),(9702,27,0),(9858,27,0),(9911,27,0),(9922,27,0),(10004,27,0),(10005,28,1),(10032,27,0),(10162,27,0),(10187,27,0),(10188,28,1),(10235,27,0),(10236,28,1),(10241,27,0),(10313,27,0),(10319,27,0),(10340,27,0),(10348,27,0),(10349,28,1),(10371,27,0),(10378,27,0),(10474,27,0),(10499,27,0),(10533,27,0),(10534,28,1),(10624,27,0),(10625,28,1),(10701,27,0),(10745,27,0),(10804,27,0),(10812,27,0),(10875,27,0),(10924,27,0),(11028,27,0),(11029,28,1),(11146,27,0),(11147,28,1),(11449,27,0),(11450,28,1),(11498,27,0),(11499,28,1),(11510,27,0),(11521,27,0),(11588,27,0),(11589,28,1),(11590,29,2),(11591,30,3),(11624,27,0),(11644,27,0),(11704,27,0),(11864,27,0),(11874,27,0),(11898,27,0),(11957,27,0),(12005,27,0),(12006,28,1),(12022,27,0),(12088,27,0),(12177,27,0),(12178,28,1),(12225,27,0),(12226,28,1),(12228,27,0),(12235,27,0),(12251,27,0),(12252,28,1),(12289,27,0),(12332,27,0),(12419,27,0),(12427,27,0),(12428,28,1),(12429,29,2),(12452,27,0),(12453,28,1),(12454,29,2),(12731,27,0),(12732,28,1),(12749,27,0),(12750,28,1),(12823,27,0),(12824,28,1),(12837,27,0),(12880,27,0),(12891,27,0),(12923,27,0),(12924,28,1),(12925,29,2),(12927,27,0),(12934,27,0),(12935,28,1),(12936,29,2),(12944,27,0),(12945,28,1),(13012,27,0),(13167,28,0),(13286,28,0),(13340,28,0),(13358,28,0),(13376,28,0),(13445,28,0),(13501,28,0),(13654,28,0),(13655,29,1),(13740,28,0),(13757,28,0),(13890,28,0),(13891,29,1),(13920,28,0),(13921,29,1),(13965,28,0),(14045,28,0)]

def nt_0111 : BST NodeData :=
  buildND 193 [(14109,28,0),(14458,28,0),(14499,28,0),(14500,29,1),(14501,30,2),(14630,28,0),(14705,28,0),(14915,28,0),(15007,28,0),(15028,28,0),(15048,28,0),(15224,28,0),(15243,28,0),(15268,28,0),(15279,28,0),(15281,28,0),(15282,29,1),(15354,28,0),(15361,28,0),(15362,29,1),(15422,28,0),(15434,28,0),(15499,28,0),(15509,28,0),(15510,29,1),(15515,28,0),(15516,29,1),(15517,30,2),(15567,28,0),(15737,28,0),(15800,28,0),(15801,29,1),(15819,28,0),(15937,28,0),(15943,28,0),(16006,28,0),(16029,28,0),(16030,29,1),(16206,28,0),(16265,28,0),(16385,28,0),(16386,29,1),(16459,28,0),(16508,28,0),(16571,28,0),(16572,29,1),(16603,28,0),(16720,28,0),(16888,28,0),(16889,29,1),(16930,28,0),(16931,29,1),(17022,28,0),(17023,29,1),(17049,28,0),(17082,28,0),(17116,28,0),(17174,28,0),(17175,29,1),(17188,28,0),(17198,28,0),(17210,28,0),(17233,28,0),(17247,28,0),(17248,29,1),(17265,28,0),(17350,28,0),(17363,28,0),(17400,28,0),(17401,29,1),(17501,28,0),(17556,28,0),(17810,28,0),(17811,29,1),(17834,28,0),(17835,29,1),(17847,28,0),(17912,28,0),(18058,28,0),(18073,28,0),(18123,28,0),(18132,28,0),(18266,28,0),(18267,29,1),(18317,28,0),(18320,28,0),(18339,28,0),(18376,28,0),(18377,29,1),(18378,30,2),(18379,31,3),(18433,28,0),(18434,29,1),(18471,28,0),(18520,28,0),(18521,29,1),(18620,28,0),(18642,28,0),(18643,29,1),(18644,30,2),(18656,28,0),(18726,28,0),(18727,29,1),(18889,28,0),(18907,28,0),(19020,28,0),(19021,29,1),(19066,28,0),(19096,28,0),(19097,29,1),(19098,30,2),(19099,31,3),(19109,28,0),(19131,28,0),(19132,29,1),(19235,28,0),(19236,29,1),(19254,28,0),(19255,29,1),(19256,30,2),(19257,31,3),(19258,32,4),(19333,28,0),(19334,29,1),(19341,28,0),(19357,28,0),(19386,28,0),(19387,29,1),(19403,28,0),(19404,29,1),(19417,28,0),(19506,28,0),(19507,29,1),(19716,29,0),(19751,29,0),(19822,29,0),(19929,29,0),(20009,29,0),(20010,30,1),(20037,29,0),(20472,29,0),(20482,29,0),(20626,29,0),(20948,29,0),(20998,29,0),(21067,29,0),(21068,30,1),(21245,29,0),(21249,29,0),(21250,30,1),(21311,29,0),(21373,29,0),(21549,29,0),(21687,29,0),(21750,29,0),(21751,30,1),(22011,29,0),(22057,29,0),(22058,30,1),(22069,29,0),(22293,29,0),(22294,30,1),(22373,29,0),(22619,29,0),(22899,29,0),(22900,30,1),(22931,29,0),(23042,29,0),(23043,30,1),(23133,29,0),(23151,29,0),(23180,29,0),(23181,30,1),(23182,31,2),(23201,29,0),(23248,29,0),(23249,30,1),(23301,29,0),(23471,29,0),(23728,29,0),(23729,30,1),(23914,29,0),(23915,30,1),(24012,29,0),(24044,29,0),(24045,30,1),(24176,29,0),(24201,29,0),(24309,29,0),(24356,29,0),(24451,29,0),(24452,30,1),(24456,29,0)]

def nt_1000 : BST NodeData :=
  buildND 193 [(24470,29,0),(24578,29,0),(24579,30,1),(24664,29,0),(24665,30,1),(24856,29,0),(24857,30,1),(24858,31,2),(24859,32,3),(24906,29,0),(24907,30,1),(24908,31,2),(25464,29,0),(25465,30,1),(25499,29,0),(25500,30,1),(25647,29,0),(25648,30,1),(25782,29,0),(25797,29,0),(25848,29,0),(25849,30,1),(25850,31,2),(25870,29,0),(25871,30,1),(25872,31,2),(25873,32,3),(25889,29,0),(25890,30,1),(26024,29,0),(26025,30,1),(26334,30,0),(26335,31,1),(26461,30,0),(26749,30,0),(26752,30,0),(26753,31,1),(27002,30,0),(27309,30,0),(27310,31,1),(27361,30,0),(27480,30,0),(27514,30,0),(27721,30,0),(27781,30,0),(27782,31,1),(27930,30,0),(27931,31,1),(28216,30,0),(28218,30,0),(28415,30,0),(29000,30,0),(29001,31,1),(29002,32,2),(29107,30,0),(29131,30,0),(29260,30,0),(29261,31,1),(29495,30,0),(30014,30,0),(30015,31,1),(30056,30,0),(30096,30,0),(30097,31,1),(30205,30,0),(30251,30,0),(30486,30,0),(30563,30,0),(30564,31,1),(30565,32,2),(30723,30,0),(30724,31,1),(30939,30,0),(31020,30,0),(31034,30,0),(31113,30,0),(31134,30,0),(31135,31,1),(31601,30,0),(31602,31,1),(31874,30,0),(31875,31,1),(31967,30,0),(32059,30,0),(32060,31,1),(32235,30,0),(32412,30,0),(32530,30,0),(32531,31,1),(32627,30,0),(32772,30,0),(32918,30,0),(33016,30,0),(33017,31,1),(33440,30,0),(33441,31,1),(33517,30,0),(34046,30,0),(34349,30,0),(34350,31,1),(34496,30,0),(34497,31,1),(34530,30,0),(34531,31,1),(34700,30,0),(34726,30,0),(34727,31,1),(34801,30,0),(34802,31,1),(35002,30,0),(35112,30,0),(35113,31,1),(35239,30,0),(35622,30,0),(35759,30,0),(36116,30,0),(36146,30,0),(36264,30,0),(36533,30,0),(36534,31,1),(36678,30,0),(36685,30,0),(36755,30,0),(36756,31,1),(36757,32,2),(36758,33,3),(36867,30,0),(36868,31,1),(36869,32,2),(37240,30,0),(37241,31,1),(37286,30,0),(37287,31,1),(37288,32,2),(37454,30,0),(37621,30,0),(37814,30,0),(38041,30,0),(38042,31,1),(38195,30,0),(38196,31,1),(38197,32,2),(38198,33,3),(38471,30,0),(38472,31,1),(38539,30,0),(38668,30,0),(38669,31,1),(38773,30,0),(38774,31,1),(38775,32,2),(38807,30,0),(38808,31,1),(38809,32,2),(38834,30,0),(38835,31,1),(39014,30,0),(39205,30,0),(39502,31,0),(39644,31,0),(39858,31,0),(40020,31,0),(40074,31,0),(40075,32,1),(40129,31,0),(40335,31,0),(40627,31,0),(40964,31,0),(40965,32,1),(41252,31,0),(41271,31,0),(41513,31,0),(41896,31,0),(42135,31,0),(42136,32,1),(42287,31,0),(42327,31,0),(42499,31,0),(42500,32,1),(42622,31,0),(42623,32,1),(43374,31,0),(43375,32,1),(43501,31,0),(43502,32,1),(43503,33,2),(43589,31,0),(43891,31,0),(44115,31,0),(44116,32,1),(44587,31,0),(44588,32,1),(44746,31,0)]

def nt_1001 : BST NodeData :=
  buildND 193 [(45145,31,0),(45238,31,0),(45729,31,0),(45799,31,0),(45800,32,1),(46085,31,0),(46086,32,1),(46266,31,0),(46267,32,1),(46302,31,0),(46303,32,1),(46363,31,0),(46364,32,1),(46497,31,0),(46498,32,1),(47167,31,0),(47457,31,0),(47458,32,1),(47669,31,0),(47829,31,0),(47830,32,1),(48089,31,0),(48090,32,1),(48618,31,0),(48913,31,0),(48914,32,1),(48940,31,0),(48941,32,1),(49158,31,0),(49330,31,0),(49655,31,0),(49715,31,0),(49716,32,1),(49717,33,2),(49718,34,3),(49809,31,0),(50563,31,0),(50621,31,0),(50971,31,0),(51296,31,0),(51564,31,0),(51565,32,1),(51594,31,0),(51595,32,1),(51699,31,0),(51700,32,1),(51743,31,0),(51744,32,1),(51745,33,2),(51746,34,3),(52019,31,0),(52050,31,0),(52576,31,0),(52668,31,0),(52669,32,1),(52670,33,2),(52921,31,0),(52922,32,1),(53144,31,0),(53432,31,0),(53433,32,1),(53497,31,0),(53498,32,1),(53504,31,0),(53505,32,1),(53506,33,2),(54004,31,0),(54219,31,0),(54619,31,0),(54620,32,1),(54721,31,0),(54722,32,1),(55027,31,0),(55028,32,1),(55302,31,0),(55303,32,1),(55442,31,0),(55562,31,0),(55563,32,1),(55564,33,2),(55860,31,0),(55861,32,1),(55862,33,2),(55932,31,0),(56180,31,0),(56181,32,1),(56431,31,0),(56432,32,1),(56450,31,0),(56667,31,0),(56721,31,0),(57458,31,0),(57551,31,0),(57833,31,0),(58001,31,0),(58002,32,1),(58003,33,2),(58004,34,3),(58023,31,0),(58213,31,0),(58214,32,1),(58261,31,0),(58262,32,1),(58520,31,0),(58521,32,1),(58522,33,2),(58990,31,0),(59787,32,0),(60029,32,0),(60030,33,1),(60031,34,2),(60112,32,0),(60193,32,0),(60194,33,1),(60502,32,0),(60503,33,1),(61130,32,0),(61447,32,0),(61448,33,1),(61878,32,0),(62095,32,0),(62269,32,0),(62270,33,1),(63204,32,0),(63749,32,0),(63750,33,1),(63934,32,0),(64119,32,0),(64120,33,1),(65061,32,0),(65062,33,1),(65063,34,2),(65254,32,0),(65836,32,0),(65837,33,1),(66033,32,0),(66034,33,1),(66207,32,0),(66269,32,0),(66769,32,0),(66881,32,0),(66882,33,1),(67034,32,0),(67289,32,0),(67857,32,0),(68197,32,0),(68699,32,0),(68700,33,1),(68753,32,0),(69062,32,0),(69129,32,0),(69197,32,0),(69359,32,0),(69453,32,0),(69454,33,1),(69455,34,2),(69603,32,0),(69604,33,1),(69605,34,2),(70004,32,0),(70226,32,0),(70478,32,0),(71187,32,0),(71417,32,0),(72232,32,0),(72233,33,1),(72307,32,0),(72528,32,0),(72529,33,1),(72827,32,0),(73068,32,0),(73370,32,0),(73371,33,1),(73736,32,0),(73737,33,1),(73738,34,2),(74574,32,0),(74575,33,1),(74576,34,2),(74577,35,3),(75179,32,0),(75242,32,0),(75323,32,0),(76084,32,0),(76394,32,0),(76395,33,1),(76396,34,2),(77078,32,0),(77347,32,0),(77548,32,0),(77549,33,1),(77550,34,2),(77551,35,3)]

def nt_1010 : BST NodeData :=
  buildND 193 [(77616,32,0),(77617,33,1),(77618,34,2),(77619,35,3),(78028,32,0),(78029,33,1),(79004,33,0),(79005,34,1),(79288,33,0),(80041,33,0),(80149,33,0),(80150,34,1),(80258,33,0),(80259,34,1),(81929,33,0),(81930,34,1),(81931,35,2),(82542,33,0),(83792,33,0),(83793,34,1),(84271,33,0),(84272,34,1),(84654,33,0),(84655,34,1),(85245,33,0),(85246,34,1),(86327,33,0),(86750,33,0),(87004,33,0),(87005,34,1),(87006,35,2),(87393,33,0),(87782,33,0),(87783,34,1),(89176,33,0),(90290,33,0),(90291,34,1),(90476,33,0),(90615,33,0),(91695,33,0),(92171,33,0),(92172,34,1),(92533,33,0),(92534,34,1),(92606,33,0),(92996,33,0),(93339,33,0),(93635,33,0),(94916,33,0),(95659,33,0),(95660,34,1),(96179,33,0),(96180,34,1),(96705,33,0),(97236,33,0),(97237,34,1),(97881,33,0),(97882,34,1),(98316,33,0),(98317,34,1),(100323,33,0),(101126,33,0),(101942,33,0),(103129,33,0),(103130,34,1),(103190,33,0),(103490,33,0),(103491,34,1),(103492,35,2),(104038,33,0),(104039,34,1),(105152,33,0),(105338,33,0),(105339,34,1),(105340,35,2),(105717,33,0),(105844,33,0),(106289,33,0),(106866,33,0),(106996,33,0),(108041,33,0),(108438,33,0),(109240,33,0),(109241,34,1),(109444,33,0),(110056,33,0),(110605,33,0),(110606,34,1),(110607,35,2),(111722,33,0),(111723,34,1),(111724,35,2),(111864,33,0),(111865,34,1),(112863,33,0),(112864,34,1),(113153,33,0),(113442,33,0),(113443,34,1),(115103,33,0),(116006,33,0),(116007,34,1),(116008,35,2),(116427,33,0),(116428,34,1),(117042,33,0),(117043,34,1),(117044,35,2),(119574,34,0),(119575,35,1),(120060,34,0),(120061,35,1),(120062,36,2),(120224,34,0),(120225,35,1),(120388,34,0),(121005,34,0),(121006,35,1),(121881,34,0),(122895,34,0),(122896,35,1),(123325,34,0),(123756,34,0),(123929,34,0),(124539,34,0),(124540,35,1),(126408,34,0),(126861,34,0),(127499,34,0),(127500,35,1),(127501,36,2),(127868,34,0),(127869,35,1),(130124,34,0),(130125,35,1),(130126,36,2),(130508,34,0),(130509,35,1),(131673,34,0),(131674,35,1),(131675,36,2),(132067,34,0),(132068,35,1),(133763,34,0),(133764,35,1),(133765,36,2),(134068,34,0),(134069,35,1),(134578,34,0),(134579,35,1),(134835,34,0),(135714,34,0),(137399,34,0),(137400,35,1),(138258,34,0),(138801,34,0),(138908,34,0),(138909,35,1),(138910,36,2),(140008,34,0),(140009,35,1),(140453,34,0),(141125,34,0),(141577,34,0),(142489,34,0),(143007,34,0),(143645,34,0),(143879,34,0),(144466,34,0),(145057,34,0),(145058,35,1),(145654,34,0),(145655,35,1),(146741,34,0),(146742,35,1),(147474,34,0),(147475,35,1),(147476,36,2),(148965,34,0),(149151,34,0),(149152,35,1),(149153,36,2),(149154,37,3),(149975,34,0),(150484,34,0),(150485,35,1),(152561,34,0),(154156,34,0),(154694,34,0),(154695,35,1),(155099,34,0),(155100,35,1),(155101,36,2)]

def nt_1011 : BST NodeData :=
  buildND 193 [(155235,34,0),(155236,35,1),(155237,36,2),(155238,37,3),(156057,34,0),(156058,35,1),(156059,36,2),(156611,34,0),(157728,34,0),(158008,34,0),(158009,35,1),(158010,36,2),(158575,34,0),(158576,35,1),(159432,34,0),(159433,35,1),(160298,34,0),(160299,35,1),(160300,36,2),(160516,34,0),(160517,35,1),(160518,36,2),(160882,34,0),(160883,35,1),(162657,34,0),(163859,34,0),(163860,35,1),(163861,36,2),(163862,37,3),(165083,34,0),(165084,35,1),(165085,36,2),(165239,34,0),(167584,34,0),(167585,35,1),(167586,36,2),(168542,34,0),(168543,35,1),(168544,36,2),(170001,34,0),(170164,34,0),(170491,34,0),(170492,35,1),(172653,34,0),(172654,35,1),(172655,36,2),(173499,34,0),(173500,35,1),(173501,36,2),(174009,34,0),(174010,35,1),(174011,36,2),(174012,37,3),(174013,38,4),(174356,34,0),(174785,34,0),(174786,35,1),(175565,34,0),(175566,35,1),(176971,34,0),(180581,35,0),(180582,36,1),(180583,37,2),(180952,35,0),(181509,35,0),(184343,35,0),(184344,36,1),(184345,37,2),(187270,35,0),(187271,36,1),(192359,35,0),(192360,36,1),(194474,35,0),(195763,35,0),(195764,36,1),(196634,35,0),(198621,35,0),(199967,35,0),(200646,35,0),(200647,36,1),(202252,35,0),(202253,36,1),(203884,35,0),(204473,35,0),(204591,35,0),(206259,35,0),(206260,36,1),(206983,35,0),(206984,36,1),(208077,35,0),(208078,36,1),(208079,37,2),(208815,35,0),(210678,35,0),(210679,36,1),(210680,37,2),(211434,35,0),(211435,36,1),(211688,35,0),(217945,35,0),(218481,35,0),(218482,36,1),(218483,37,2),(220112,35,0),(220113,36,1),(221212,35,0),(221213,36,1),(221214,37,2),(223447,35,0),(223448,36,1),(223729,35,0),(223730,36,1),(223731,37,2),(225727,35,0),(225728,36,1),(226885,35,0),(226886,36,1),(228793,35,0),(231335,35,0),(232855,35,0),(232856,36,1),(232857,37,2),(234086,35,0),(234087,36,1),(234088,37,2),(234089,38,3),(239149,36,0),(239150,37,1),(240123,36,0),(240124,37,1),(240449,36,0),(240450,37,1),(240776,36,0),(240777,37,1),(245791,36,0),(245792,37,1),(245793,38,2),(247858,36,0),(247859,37,1),(251379,36,0),(252816,36,0),(255001,36,0),(255002,37,1),(255737,36,0),(255738,37,1),(255739,38,2),(260250,36,0),(260251,37,1),(260252,38,2),(261017,36,0),(261018,37,1),(261019,38,2),(262179,36,0),(263348,36,0),(263349,37,1),(263350,38,2),(264136,36,0),(267528,36,0),(267529,37,1),(267530,38,2),(268138,36,0),(271428,36,0),(276516,36,0),(276517,37,1),(277818,36,0),(277819,37,1),(277820,38,2),(280017,36,0),(280018,37,1),(282250,36,0),(282251,37,1),(283154,36,0),(287290,36,0),(287291,37,1),(287758,36,0),(290115,36,0),(290116,37,1),(290117,38,2),(294950,36,0),(294951,37,1),(294952,38,2),(299950,36,0),(299951,37,1),(300969,36,0),(300970,37,1),(300971,38,2),(302515,36,0),(305122,36,0),(305123,37,1),(308312,36,0),(309389,36,0),(309390,37,1),(310204,36,0)]

def nt_1100 : BST NodeData :=
  buildND 193 [(310475,37,1),(310476,38,2),(312117,36,0),(312118,37,1),(313222,36,0),(313223,37,1),(315456,36,0),(315457,37,1),(316019,36,0),(316020,37,1),(317151,36,0),(317152,37,1),(317153,38,2),(318867,36,0),(320598,36,0),(320599,37,1),(320600,38,2),(325314,36,0),(325315,37,1),(327722,36,0),(327723,37,1),(327724,38,2),(330168,36,0),(330169,37,1),(330170,38,2),(335170,36,0),(335171,37,1),(335172,38,2),(335173,39,3),(335809,36,0),(337087,36,0),(337088,37,1),(340328,36,0),(340329,37,1),(340984,36,0),(340985,37,1),(345309,36,0),(345310,37,1),(345647,36,0),(345985,36,0),(347002,36,0),(348022,36,0),(348023,37,1),(348024,38,2),(348025,39,3),(348026,40,4),(351131,36,0),(351132,37,1),(351133,38,2),(353942,36,0),(356797,37,0),(361164,37,0),(361165,38,1),(361166,39,2),(368688,37,0),(368689,38,1),(368690,39,2),(374542,37,0),(388948,37,0),(391527,37,0),(391528,38,1),(391529,39,2),(393268,37,0),(393269,38,1),(395025,37,0),(401293,37,0),(401294,38,1),(401295,39,2),(402207,37,0),(404505,37,0),(404506,38,1),(407768,37,0),(413968,37,0),(421359,37,0),(421360,38,1),(422870,37,0),(423376,37,0),(427467,37,0),(431637,37,0),(436964,37,0),(436965,38,1),(436966,39,2),(440225,37,0),(440226,38,1),(440227,39,2),(442427,37,0),(442428,38,1),(445211,37,0),(446895,37,0),(446896,38,1),(446897,39,2),(447461,37,0),(447462,38,1),(451455,37,0),(451456,38,1),(451457,39,2),(465713,37,0),(465714,38,1),(468175,37,0),(468176,38,1),(468177,39,2),(468178,40,3),(471923,37,0),(473185,37,0),(475728,37,0),(475729,38,1),(478298,37,0),(478299,38,1),(478300,39,2),(478301,40,3),(480248,37,0),(480898,37,0),(480899,38,1),(480900,39,2),(481554,37,0),(485518,37,0),(486184,37,0),(486185,38,1),(491583,37,0),(491584,38,1),(491585,39,2),(491586,40,3),(491587,41,4),(495717,37,0),(495718,38,1),(502757,37,0),(502758,38,1),(502759,39,2),(505631,37,0),(505632,38,1),(510003,37,0),(510004,38,1),(511475,37,0),(511476,38,1),(511477,39,2),(511478,40,3),(515951,37,0),(517460,37,0),(520501,37,0),(520502,38,1),(520503,39,2),(520504,40,3),(522035,37,0),(522036,38,1),(522037,39,2),(522038,40,3),(522039,41,4),(524357,37,0),(524358,38,1),(524359,39,2),(526697,37,0),(526698,38,1),(526699,39,2),(526700,40,3),(542856,38,0),(542857,39,1),(553033,38,0),(553034,39,1),(553035,40,2),(560036,38,0),(574582,38,0),(580234,38,0),(589902,38,0),(589903,39,1),(589904,40,2),(595863,38,0),(599901,38,0),(599902,39,1),(599903,40,2),(601940,38,0),(601941,39,1),(601942,40,2),(601943,41,3),(605030,38,0),(616624,38,0),(616625,39,1),(618779,38,0),(618780,39,1),(618781,40,2),(624235,38,0),(624236,39,1),(624237,40,2),(626445,38,0),(626446,39,1),(626447,40,2),(632039,38,0),(632040,39,1),(634304,38,0),(634305,39,1),(634306,40,2),(641200,38,0),(650629,38,0),(650630,39,1)]

def nt_1101 : BST NodeData :=
  buildND 193 [(655448,39,1),(655449,40,2),(660338,38,0),(660339,39,1),(660340,40,2),(660341,41,3),(670343,38,0),(670344,39,1),(670345,40,2),(670346,41,3),(674176,38,0),(680657,38,0),(680658,39,1),(680659,40,2),(691294,38,0),(702264,38,0),(702265,39,1),(702266,40,2),(702267,41,3),(707884,38,0),(707885,39,1),(713594,39,0),(722330,39,0),(722331,40,1),(722332,41,2),(737378,39,0),(737379,40,1),(737380,41,2),(761167,39,0),(783056,39,0),(783057,40,1),(783058,41,2),(783059,42,3),(786537,39,0),(786538,40,1),(786539,41,2),(790050,39,0),(802588,39,0),(802589,40,1),(802590,41,2),(802591,42,3),(804414,39,0),(804415,40,1),(846752,39,0),(846753,40,1),(863274,39,0),(863275,40,1),(873931,39,0),(873932,40,1),(880454,39,0),(893794,39,0),(902912,39,0),(902913,40,1),(902914,41,2),(902915,42,3),(907545,39,0),(936353,39,0),(936354,40,1),(936355,41,2),(936356,42,3),(943846,39,0),(943847,40,1),(946370,39,0),(946371,40,1),(951457,39,0),(951458,40,1),(951459,41,2),(956601,39,0),(956602,40,1),(961798,39,0),(961799,40,1),(961800,41,2),(961801,42,3),(972370,39,0),(983170,39,0),(983171,40,1),(983172,41,2),(983173,42,3),(983174,43,4),(991436,39,0),(1005516,39,0),(1005517,40,1),(1005518,41,2),(1005519,42,3),(1011263,39,0),(1011264,40,1),(1011265,41,2),(1022954,39,0),(1022955,40,1),(1022956,41,2),(1025921,39,0),(1031902,39,0),(1031903,40,1),(1034920,39,0),(1041006,39,0),(1041007,40,1),(1041008,41,2),(1044073,39,0),(1044074,39,0),(1044075,40,1),(1044076,41,2),(1044077,42,3),(1044078,43,4),(1044079,44,6),(1053397,39,0),(1053398,40,1),(1053399,41,2),(1053400,42,3),(1053401,43,4),(1085714,40,0),(1106068,40,0),(1106069,41,1),(1106070,42,2),(1106071,43,3),(1179806,40,0),(1179807,41,1),(1179808,42,2),(1179809,43,3),(1199806,40,0),(1203883,40,0),(1203884,41,1),(1203885,42,2),(1203886,43,3),(1203887,44,4),(1237562,40,0),(1264079,40,0),(1264080,41,1),(1264081,42,2),(1268610,40,0),(1268611,41,1),(1268612,42,2),(1282401,40,0),(1301260,40,0),(1310896,40,0),(1310897,41,1),(1310898,42,2),(1310899,43,3),(1320679,40,0),(1320680,41,1),(1320681,42,2),(1320682,43,3),(1340689,40,0),(1340690,41,1),(1340691,42,2),(1340692,43,3),(1361318,40,0),(1382588,40,0),(1393475,40,0),(1404532,40,0),(1404533,41,1),(1404534,42,2),(1415769,40,0),(1415770,41,1),(1415771,42,2),(1427187,40,0),(1427188,41,1),(1444664,40,0),(1456554,40,0),(1474757,40,0),(1474758,41,1),(1474759,42,2),(1474760,43,3),(1474761,44,4),(1487154,40,0),(1552380,40,0),(1566114,40,0),(1566115,41,1),(1566116,42,2),(1566117,43,3),(1566118,44,4),(1573075,40,0),(1573076,41,1),(1573077,42,2),(1573078,43,3),(1573079,44,4),(1580099,40,0),(1580100,41,1),(1580101,42,2),(1616177,41,0),(1685441,41,0),(1769713,41,0),(1787589,41,0),(1805827,41,0),(1805828,42,1),(1805829,43,2),(1805830,44,3),(1815090,41,0),(1815091,42,1),(1843451,41,0),(1872709,41,0),(1872710,42,1),(1872711,43,2),(1872712,44,3)]

def nt_1110 : BST NodeData :=
  buildND 193 [(1902916,41,0),(1902917,42,1),(1902918,43,2),(1913204,41,0),(1923600,41,0),(1923601,42,1),(1923602,43,2),(1944740,41,0),(1966345,41,0),(1966346,42,1),(1966347,43,2),(1966348,44,3),(2011035,41,0),(2011036,42,1),(2011037,43,2),(2011038,44,3),(2022528,41,0),(2022529,42,1),(2022530,43,2),(2045912,41,0),(2082016,41,0),(2106798,41,0),(2106799,42,1),(2106800,43,2),(2106801,44,3),(2106802,45,4),(2212139,42,0),(2212140,43,1),(2212141,44,2),(2212142,45,3),(2359616,42,0),(2359617,43,1),(2359618,44,2),(2391505,42,0),(2407770,42,0),(2407771,43,1),(2407772,44,2),(2407773,45,3),(2407774,46,4),(2457935,42,0),(2528161,42,0),(2528162,43,1),(2621795,42,0),(2621796,43,1),(2621797,44,2),(2621798,45,3),(2641362,42,0),(2641363,43,1),(2641364,44,2),(2681382,42,0),(2681383,43,1),(2681384,44,2),(2765176,42,0),(2765177,43,1),(2786950,42,0),(2786951,43,1),(2809066,42,0),(2809067,43,1),(2809068,44,2),(2809069,45,3),(2831540,42,0),(2831541,43,1),(2831542,44,2),(2854375,42,0),(2854376,43,1),(2854377,44,2),(2949517,42,0),(2949518,42,0),(2949519,43,1),(2949520,44,2),(2949521,45,3),(2949522,46,4),(2949523,47,6),(2974308,42,0),(2974309,43,1),(2999515,42,0),(3104760,42,0),(3104761,43,1),(3132231,42,0),(3132232,42,0),(3132233,43,1),(3132234,44,2),(3132235,45,3),(3132236,46,4),(3132237,47,6),(3160200,42,0),(3160201,43,1),(3160202,44,2),(3160203,45,3),(3277247,43,0),(3370882,43,0),(3370883,44,1),(3470027,43,0),(3539426,43,0),(3539427,44,1),(3611657,43,0),(3611658,44,1),(3611659,45,2),(3611660,46,3),(3611661,47,4),(3686902,43,0),(3686903,44,1),(3805834,43,0),(3805835,44,1),(3805836,45,2),(3847203,43,0),(3847204,44,1),(3889480,43,0),(3889481,44,1),(3932694,43,0),(3932695,44,1),(3932696,45,2),(3932697,46,3),(4022073,43,0),(4022074,44,1),(4022075,45,2),(4022076,46,3),(4022077,47,4),(4213600,43,0),(4213601,44,1),(4213602,45,2),(4213603,46,3),(4213604,47,4),(4369662,43,0),(4369663,44,1),(4424280,43,0),(4424281,44,1),(4424282,45,2),(4424283,46,3),(4424284,47,4),(4719233,43,0),(4719234,44,1),(4719235,45,2),(4719236,46,3),(4719237,47,4),(4783010,44,0),(4915870,44,0),(4915871,45,1),(5056323,44,0),(5056324,45,1),(5056325,46,2),(5282728,44,0),(5362767,44,0),(5362768,45,1),(5362769,46,2),(5530353,44,0),(5530354,45,1),(5530355,46,2),(5618135,44,0),(5618136,45,1),(5618137,46,2),(5618138,47,3),(5618139,48,4),(5708752,44,0),(5708753,45,1),(5708754,46,2),(5899040,44,0),(5899041,44,0),(5899042,45,1),(5899043,46,2),(5899044,47,3),(5899045,48,4),(5899046,49,6),(6209522,44,0),(6320403,44,0),(6320404,45,1),(6320405,46,2),(6320406,47,3),(6435323,45,0),(6554494,45,0),(6554495,46,1),(7078853,45,0),(7078854,46,1),(7078855,47,2),(7223320,45,0),(7223321,46,1),(7223322,47,2),(7373805,45,0),(7373806,46,1),(7373807,47,2),(7865391,45,0),(7865392,46,1),(7865393,47,2),(7865394,48,3),(7865395,49,4),(8044150,45,0),(8044151,46,1),(8044152,47,2),(8044153,48,3),(8044154,49,4),(8427203,45,0),(8427204,45,0),(8427205,46,1)]

def nt_1111 : BST NodeData :=
  buildND 193 [(8427207,48,3),(8427208,49,4),(8427209,50,6),(8848563,45,0),(8848564,45,0),(8848565,46,1),(8848566,47,2),(8848567,48,3),(8848568,49,4),(8848569,50,6),(9314283,45,0),(9566020,46,0),(9566021,47,1),(9831741,46,0),(9831742,47,1),(9831743,48,2),(11060708,46,0),(11060709,47,1),(11060710,48,2),(11060711,49,3),(11417506,46,0),(11417507,47,1),(11417508,48,2),(11417509,49,3),(11798088,46,0),(11798089,47,1),(11798090,48,2),(11798091,49,3),(11798092,50,4),(12640809,46,0),(12640810,47,1),(12640811,48,2),(12640812,49,3),(12640813,50,4),(13108988,46,0),(13108989,47,1),(13108990,48,2),(13108991,49,3),(13613183,46,0),(14157707,46,0),(14157708,47,1),(14157709,48,2),(14157710,49,3),(14157711,50,4),(14747612,47,0),(14747613,48,1),(14747614,49,2),(14747615,50,3),(16088305,47,0),(16088306,48,1),(16088307,49,2),(16088308,50,3),(16854412,47,0),(16854413,47,0),(16854414,48,1),(16854415,49,2),(16854416,50,3),(16854417,51,4),(16854418,52,6),(17697130,47,0),(17697131,47,0),(17697132,47,0),(17697133,48,1),(17697134,48,1),(17697135,49,2),(17697136,50,3),(17697137,51,4),(17697138,52,6),(17697139,53,9),(18628566,47,0),(18628567,48,1),(19663484,48,0),(19663485,49,1),(19663486,50,2),(19663487,51,3),(22121419,48,0),(22121420,49,1),(22121421,50,2),(22121422,51,3),(22121423,52,4),(23596181,48,0),(23596182,49,1),(23596183,50,2),(23596184,51,3),(23596185,52,4),(25281621,48,0),(25281622,48,0),(25281623,49,1),(25281624,50,2),(25281625,51,3),(25281626,52,4),(25281627,53,6),(29495227,49,0),(29495228,50,1),(29495229,51,2),(29495230,52,3),(29495231,53,4),(32176615,49,0),(32176616,50,1),(35394269,49,0),(35394270,49,0),(35394271,49,0),(35394272,50,1),(35394273,50,1),(35394274,51,2),(35394275,52,3),(35394276,53,4),(35394277,54,6),(35394278,55,9),(39326969,49,0),(39326970,49,0),(39326971,50,1),(39326972,51,2),(39326973,52,3),(39326974,53,4),(39326975,54,6),(44242841,50,0),(44242842,50,0),(44242843,51,1),(44242844,52,2),(44242845,53,3),(44242846,54,4),(44242847,55,6),(50563251,50,0),(50563252,51,1),(50563253,52,2),(50563254,53,3),(58990457,51,0),(58990458,51,0),(58990459,52,1),(58990460,53,2),(58990461,54,3),(58990462,55,4),(58990463,56,6),(70788550,51,0),(70788551,51,0),(70788552,52,1),(70788553,53,2),(70788554,54,3),(70788555,55,4),(70788556,56,6),(88485686,52,0),(88485687,52,0),(88485688,52,0),(88485689,53,1),(88485690,53,1),(88485691,54,2),(88485692,55,3),(88485693,56,4),(88485694,57,6),(88485695,58,9),(117980915,52,0),(117980917,52,0),(117980918,53,1),(117980919,53,1),(117980920,53,1),(117980921,54,2),(117980922,54,2),(117980923,55,3),(117980924,56,4),(117980925,57,6),(117980926,58,9),(117980927,59,12),(176971379,54,0),(176971381,54,0),(176971382,55,1),(176971383,55,1),(176971384,55,1),(176971385,56,2),(176971386,56,2),(176971387,57,3),(176971388,58,4),(176971389,59,6),(176971390,60,9),(176971391,61,12),(353942764,55,0),(353942766,55,0),(353942767,55,0),(353942768,55,0),(353942769,55,0),(353942770,56,1),(353942771,55,0),(353942772,56,1),(353942773,57,2),(353942774,57,2),(353942775,57,2),(353942776,58,3),(353942777,58,3),(353942778,59,4),(353942779,60,6),(353942780,61,9),(353942781,62,12),(353942782,63,18)]

def nodeTree : BST NodeData :=
  (.N 24457 (30,1,[(37,1),(661,1)]) (.N 2256 (23,0,[(2,4),(3,1),(47,1)]) (.N 635 (19,0,[(5,1),(127,1)]) (.N 280 (17,0,[(2,3),(5,1),(7,1)]) nt_0000 nt_0001) (.N 1218 (21,0,[(2,1),(3,1),(7,1),(29,1)]) nt_0010 nt_0011)) (.N 7611 (27,1,[(3,1),(43,1),(59,1)]) (.N 4151 (25,1,[(7,1),(593,1)]) nt_0100 nt_0101) (.N 14108 (28,0,[(2,2),(3527,1)]) nt_0110 nt_0111))) (.N 310474 (36,0,[(2,1),(29,1),(53,1),(101,1)]) (.N 77585 (32,0,[(5,1),(59,1),(263,1)]) (.N 44945 (31,0,[(5,1),(89,1),(101,1)]) nt_1000 nt_1001) (.N 155102 (37,3,[(2,1),(77551,1)]) nt_1010 nt_1011)) (.N 1872713 (45,4,[(1872713,1)]) (.N 655447 (38,0,[(13,1),(127,1),(397,1)]) nt_1100 nt_1101) (.N 8427206 (47,2,[(2,1),(17,1),(59,1),(4201,1)]) nt_1110 nt_1111))))

set_option maxHeartbeats 4000000 in
lemma check_pt_00 : pt_00.all (checkPrime primeTree) = true := by decide

set_option maxHeartbeats 4000000 in
lemma check_pt_01 : pt_01.all (checkPrime primeTree) = true := by decide

set_option maxHeartbeats 4000000 in
lemma check_pt_10 : pt_10.all (checkPrime primeTree) = true := by decide

set_option maxHeartbeats 4000000 in
lemma check_pt_11 : pt_11.all (checkPrime primeTree) = true := by decide

set_option maxHeartbeats 4000000 in
lemma primeTree_all : primeTree.all (checkPrime primeTree) = true := by
  conv_lhs => arg 2; unfold primeTree
  simp only [BST.all, check_pt_00, check_pt_01, check_pt_10, check_pt_11, Bool.and_true]
  decide

set_option maxHeartbeats 8000000 in
lemma check_nt_0000 : nt_0000.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_0001 : nt_0001.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_0010 : nt_0010.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_0011 : nt_0011.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_0100 : nt_0100.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_0101 : nt_0101.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_0110 : nt_0110.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_0111 : nt_0111.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_1000 : nt_1000.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_1001 : nt_1001.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_1010 : nt_1010.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_1011 : nt_1011.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_1100 : nt_1100.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_1101 : nt_1101.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_1110 : nt_1110.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma check_nt_1111 : nt_1111.all (checkNode primeTree nodeTree) = true := by decide

set_option maxHeartbeats 8000000 in
lemma nodeTree_all : nodeTree.all (checkNode primeTree nodeTree) = true := by
  conv_lhs => arg 2; unfold nodeTree
  simp only [BST.all, check_nt_0000, check_nt_0001, check_nt_0010, check_nt_0011, check_nt_0100, check_nt_0101, check_nt_0110, check_nt_0111, check_nt_1000, check_nt_1001, check_nt_1010, check_nt_1011, check_nt_1100, check_nt_1101, check_nt_1110, check_nt_1111, Bool.and_true]
  decide

lemma prime_353942783 : Nat.Prime 353942783 :=
  isCertPrime_prime primeTree primeTree_all 353942783 (by decide)

lemma bound_353942782 : 63 ≤ complexity 353942782 := by
  apply le_complexity (by decide)
  intro e he
  have hb := boundOf_le_ones primeTree nodeTree primeTree_all nodeTree_all 353942782 e he
  have hval : boundOf nodeTree 353942782 = 63 := by decide
  omega

end OMA.P_oeis_a189125

theorem OMA.solution : type_of% @OMA.S_oeis_a189125.main := by
  refine ⟨353942783, OMA.P_oeis_a189125.prime_353942783, ?_⟩
  have hup : OMA.S_oeis_a189125.complexity 353942783 ≤ 63 := by
    rw [← OMA.P_oeis_a189125.witnessExpr_eval, ← OMA.P_oeis_a189125.witnessExpr_ones]
    exact OMA.P_oeis_a189125.complexity_le_ones OMA.P_oeis_a189125.witnessExpr
  have hlo : 63 ≤ OMA.S_oeis_a189125.complexity (353942783 - 1) :=
    OMA.P_oeis_a189125.bound_353942782
  omega
end
