import OMAReductions.R_mo_485037_R2

-- Credit: @jaltez

open OMA.S_mo_485037 (lucas)

private lemma Lformula (n : ℕ) : lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    rw [lucas, Nat.fib_add_two (n := n + 1), Nat.fib_add_two (n := n)]
    rw [Nat.fib_add_two] at h1
    omega

private lemma fib_twice (n : ℕ) : Nat.fib (2 * n) = Nat.fib n * lucas n := by
  rw [Nat.fib_two_mul, ← Lformula n, Nat.add_sub_cancel]


section Helpers

private def fibPair : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | f + 1, n =>
    if n == 0 then (0, 1)
    else
      let (a, b) := fibPair f (n / 2)
      let c := a * (2 * b - a)
      let d := a * a + b * b
      if n % 2 == 0 then (c, d) else (d, c + d)

private def fibFast (n : ℕ) : ℕ := (fibPair 12 n).1

private def lucasFast (n : ℕ) : ℕ :=
  let (a, b) := fibPair 12 n
  2 * b - a

private lemma fib_double_step (m : ℕ) :
    Nat.fib (2 * m) = Nat.fib m * (2 * Nat.fib (m + 1) - Nat.fib m) ∧
    Nat.fib (2 * m + 1) = Nat.fib m * Nat.fib m + Nat.fib (m + 1) * Nat.fib (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hle : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (Nat.le_succ m)
    have h1 : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.fib_add_two]
    have h2 : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + Nat.fib (2 * (m + 1)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.fib_add_two,
        show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    have hm2 : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    have hsub1 : 2 * Nat.fib (m + 1) - Nat.fib m + Nat.fib m = 2 * Nat.fib (m + 1) := by omega
    have hsub2 : 2 * (Nat.fib m + Nat.fib (m + 1)) - Nat.fib (m + 1) = 2 * Nat.fib m + Nat.fib (m + 1) := by omega
    rw [h2, h1, ih.1, ih.2, hm2, hsub2]
    constructor <;> nlinarith

private lemma fibPair_eq : ∀ f n : ℕ, n < 2 ^ f →
    fibPair f n = (Nat.fib n, Nat.fib (n + 1)) := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; rfl
  | succ f ih =>
    intro n hn
    rw [fibPair]
    by_cases h0 : n = 0
    · subst h0; rfl
    · have hhalf : n / 2 < 2 ^ f := by rw [pow_succ'] at hn; omega
      simp only [beq_iff_eq, h0, ↓reduceIte, ih (n / 2) hhalf]
      have hd := fib_double_step (n / 2)
      by_cases he : n % 2 = 0
      · have hn2 : 2 * (n / 2) = n := by omega
        simp only [he, ↓reduceIte, Prod.mk.injEq]
        exact ⟨by rw [← hd.1, hn2], by rw [← hd.2, hn2]⟩
      · have hn2 : 2 * (n / 2) + 1 = n := by omega
        simp only [he, ↓reduceIte, Prod.mk.injEq]
        refine ⟨by rw [← hd.2, hn2], ?_⟩
        rw [← hd.1, ← hd.2, ← Nat.fib_add_two, show 2 * (n / 2) + 2 = n + 1 by omega]

private lemma fibFast_eq {n : ℕ} (hn : n < 4096) : fibFast n = Nat.fib n := by
  have := fibPair_eq 12 n (by omega)
  simp [fibFast, this]

private lemma lucasFast_eq {n : ℕ} (hn : n < 4096) : lucasFast n = lucas n := by
  have h := fibPair_eq 12 n (by omega)
  have hf := Lformula n
  simp only [lucasFast, h]
  omega

private def strip : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f + 1, a, b =>
    let g := Nat.gcd a b
    if g ≤ 1 then a else strip f (a / g) g

private def smallDivPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def stripAll : ℕ → List ℕ → ℕ
  | n, [] => n
  | n, p :: ps => stripAll (strip 12 n p) ps

private def primeDivs (n : ℕ) : List ℕ :=
  let small := smallDivPrimes.filter (fun p => n % p == 0)
  let rem := stripAll n smallDivPrimes
  if rem > 1 then rem :: small else small

private lemma strip_dvd : ∀ f a b : ℕ, strip f a b ∣ a := by
  intro f
  induction f with
  | zero => intro a _; exact dvd_refl a
  | succ f ih =>
    intro a b
    rw [strip]
    split_ifs
    · exact dvd_refl a
    · exact dvd_trans (ih (a / Nat.gcd a b) (Nat.gcd a b)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b))

private lemma strip_prime_dvd_of_ne : ∀ f a p r : ℕ, r.Prime → p.Prime → r ≠ p →
    r ∣ a → r ∣ strip f a p := by
  intro f
  induction f with
  | zero => intro a _ _ _ _ _ hr; exact hr
  | succ f ih =>
    intro a p r hr hp hne hra
    rw [strip]
    split_ifs with hg
    · exact hra
    · have hgp : Nat.gcd a p = p := by
        rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right a p) with h1 | h2
        · omega
        · exact h2
      rw [hgp]
      refine ih (a / p) p r hr hp hne ?_
      have hpa : p ∣ a := hgp ▸ Nat.gcd_dvd_left a p
      have hmul : r ∣ p * (a / p) := by rwa [Nat.mul_div_cancel' hpa]
      rcases hr.dvd_mul.mp hmul with hrp | hrd
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp) hne
      · exact hrd

private lemma strip_not_dvd_prime : ∀ f a p : ℕ, p.Prime → 0 < a → a < 2 ^ f →
    ¬ p ∣ strip f a p := by
  intro f
  induction f with
  | zero => intro a _ _ ha0 ha; omega
  | succ f ih =>
    intro a p hp ha0 ha
    rw [strip]
    split_ifs with hg
    · intro hpa
      have hle : p ≤ Nat.gcd a p := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hp.pos) (Nat.dvd_gcd hpa (dvd_refl p))
      have := hp.two_le
      omega
    · have hgp : Nat.gcd a p = p := by
        rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right a p) with h1 | h2
        · omega
        · exact h2
      rw [hgp]
      have hpa : p ∣ a := hgp ▸ Nat.gcd_dvd_left a p
      have hpos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha0 hpa) hp.pos
      have hlt : a / p < 2 ^ f := by
        have hp2 := hp.two_le
        have : 2 * (a / p) ≤ p * (a / p) := Nat.mul_le_mul_right _ hp2
        have : p * (a / p) ≤ a := Nat.mul_div_le a p
        rw [pow_succ'] at ha
        omega
      exact ih (a / p) p hp hpos hlt

private lemma stripAll_dvd (ps : List ℕ) : ∀ n : ℕ, stripAll n ps ∣ n := by
  induction ps with
  | nil => intro n; exact dvd_refl n
  | cons p ps ih =>
    intro n
    exact dvd_trans (ih (strip 12 n p)) (strip_dvd 12 n p)

private lemma stripAll_prime_dvd_of_not_mem (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    ∀ n r : ℕ, r.Prime → r ∉ ps → r ∣ n → r ∣ stripAll n ps := by
  induction ps with
  | nil => intro n r _ _ hr; exact hr
  | cons p ps ih =>
    intro n r hr hnot hrn
    simp only [List.mem_cons, not_or] at hnot
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    exact ih hps' (strip 12 n p) r hr hnot.2 (strip_prime_dvd_of_ne 12 n p r hr hp hnot.1 hrn)

private lemma stripAll_not_dvd_mem (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    ∀ n : ℕ, 0 < n → n < 4096 → ∀ p ∈ ps, ¬ p ∣ stripAll n ps := by
  induction ps with
  | nil => intro _ _ _ p hp; simp at hp
  | cons p ps ih =>
    intro n hn0 hn q hq
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ x ∈ ps, x.Prime := fun x hx => hps x (by simp [hx])
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · intro hdvd
      exact strip_not_dvd_prime 12 n q hp hn0 (by omega) (dvd_trans hdvd (stripAll_dvd ps _))
    · have hs_pos : 0 < strip 12 n p := by
        by_contra h0
        have hs0 : strip 12 n p = 0 := by omega
        exact strip_not_dvd_prime 12 n p hp hn0 (by omega) (hs0 ▸ dvd_zero p)
      have hle' : strip 12 n p ≤ n := Nat.le_of_dvd hn0 (strip_dvd 12 n p)
      exact ih hps' (strip 12 n p) hs_pos (by omega) q hq'

private lemma smallDivPrimes_prime : ∀ p ∈ smallDivPrimes, p.Prime := by
  intro p hp
  simp only [smallDivPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma prime_le_46_mem_smallDivPrimes {r : ℕ} (hr : r.Prime) (hle : r ≤ 46) :
    r ∈ smallDivPrimes := by
  interval_cases r <;> simp_all [smallDivPrimes] <;> exact absurd hr (by decide)

private lemma primeDivs_complete {n r : ℕ} (hn0 : 0 < n) (hn : n ≤ 2200)
    (hr : r.Prime) (hrn : r ∣ n) : r ∈ primeDivs n := by
  unfold primeDivs
  dsimp only
  by_cases h46 : r ≤ 46
  · have hmem : r ∈ smallDivPrimes := prime_le_46_mem_smallDivPrimes hr h46
    have hfilt : r ∈ smallDivPrimes.filter (fun p => n % p == 0) :=
      List.mem_filter.mpr ⟨hmem, by simp [Nat.mod_eq_zero_of_dvd hrn]⟩
    split_ifs <;> simp [hfilt]
  · push Not at h46
    have hnot : r ∉ smallDivPrimes := by
      intro hm
      have : r ≤ 43 := by
        simp only [smallDivPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
        omega
      omega
    set rem := stripAll n smallDivPrimes
    have hrrem : r ∣ rem := stripAll_prime_dvd_of_not_mem smallDivPrimes smallDivPrimes_prime n r hr hnot hrn
    have hrem_le : rem ≤ n := Nat.le_of_dvd hn0 (stripAll_dvd smallDivPrimes n)
    have hrem_pos : 0 < rem := by
      by_contra h0
      have hrem0 : rem = 0 := by omega
      have : 2 ∣ rem := hrem0 ▸ dvd_zero 2
      exact stripAll_not_dvd_mem smallDivPrimes smallDivPrimes_prime n hn0 (by omega) 2 (by simp [smallDivPrimes]) this
    have heq : rem = r := by
      obtain ⟨k, hk⟩ := hrrem
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      by_cases hk1 : k = 1
      · subst hk1; omega
      · obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
        have hqrem : q ∣ rem := dvd_trans hqk ⟨r, by rw [hk, mul_comm]⟩
        have hq47 : 47 ≤ q := by
          by_contra hqlt
          push Not at hqlt
          have hqm : q ∈ smallDivPrimes := prime_le_46_mem_smallDivPrimes hq (by omega)
          exact stripAll_not_dvd_mem smallDivPrimes smallDivPrimes_prime n hn0 (by omega) q hqm hqrem
        have hqk_le : q ≤ k := Nat.le_of_dvd hk_pos hqk
        nlinarith
    rw [heq, if_pos hr.one_lt]
    simp

private def powMod (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then acc * b % n else acc
      powMod n f (b * b % n) (e / 2) acc'

private lemma powMod_eq : ∀ f n b e acc : ℕ, e < 2 ^ f → acc < n →
    powMod n f b e acc = (acc * b ^ e) % n := by
  intro f
  induction f with
  | zero =>
    intro n b e acc he hacc
    have : e = 0 := by omega
    subst this
    simp [powMod, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    intro n b e acc he hacc
    rw [powMod]
    by_cases h0 : e = 0
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    · have he' : e / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le acc) hacc
      simp only [beq_iff_eq, h0, ↓reduceIte]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [ih n (b * b % n) (e / 2) (acc * b % n) he' (Nat.mod_lt _ hn0)]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        have hmul_pow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
          rw [← Nat.pow_two, ← Nat.pow_mul]
        calc (acc * b % n * (b * b % n) ^ (e / 2)) % n
            = (acc * b * (b * b) ^ (e / 2)) % n := by
              rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % n := by
              congr 1
              rw [hmul_pow, Nat.mul_assoc, Nat.mul_comm b, ← Nat.pow_succ, Nat.succ_eq_add_one, ← hdecomp]
      · simp only [hodd, ↓reduceIte]
        rw [ih n (b * b % n) (e / 2) acc he' hacc]
        have hdecomp : e = 2 * (e / 2) := by omega
        have hmul_pow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
          rw [← Nat.pow_two, ← Nat.pow_mul]
        calc (acc * (b * b % n) ^ (e / 2)) % n
            = (acc * (b * b) ^ (e / 2)) % n := by
              rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % n := by
              congr 1
              rw [hmul_pow, ← hdecomp]

private lemma not_pow_of_witness {c q k ell : ℕ} (hq : q.Prime) (hell : ell.Prime)
    (hke : ell = k * q + 1) (hndvd : c % ell ≠ 0) (hpow : (c % ell) ^ k % ell ≠ 1) :
    ¬ ∃ x : ℕ, x ^ q = c := by
  rintro ⟨x, rfl⟩
  have : Fact ell.Prime := ⟨hell⟩
  have hx0 : (x : ZMod ell) ≠ 0 := by
    intro h0
    have hd : ell ∣ x := (ZMod.natCast_eq_zero_iff x ell).mp h0
    have hxq : ell ∣ x ^ q := dvd_pow hd hq.ne_zero
    exact hndvd (Nat.mod_eq_zero_of_dvd hxq)
  have hflt : (x : ZMod ell) ^ (ell - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hsub : ell - 1 = q * k := by rw [hke, Nat.add_sub_cancel, mul_comm]
  have hc1 : (((x ^ q % ell) ^ k % ell : ℕ) : ZMod ell) = 1 := by
    rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul, ← hsub, hflt]
  have hlt1 : 1 < ell := hell.one_lt
  have heq : (x ^ q % ell) ^ k % ell = 1 := by
    have : (((x ^ q % ell) ^ k % ell : ℕ) : ZMod ell) = ((1 : ℕ) : ZMod ell) := by simpa using hc1
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rwa [Nat.mod_mod, Nat.mod_eq_of_lt hlt1] at this
  exact hpow heq

private def primes160 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
private def M160 : ℕ := 35375166993717494840635767087951744212057570647889977422429870

private lemma M160_eq_prod : M160 = primes160.prod := by decide +kernel

private lemma primes160_all_prime : ∀ p ∈ primes160, p.Prime := by
  intro p hp
  simp only [primes160, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private def checkNoSmallDiv : ℕ → ℕ → Bool
  | 0, _ => true
  | d + 1, n => (d + 1 < 2 || d + 1 ≥ n || n % (d + 1) != 0) && checkNoSmallDiv d n

private lemma checkNoSmallDiv_of_prime {n : ℕ} (hn : n.Prime) : ∀ d, checkNoSmallDiv d n = true := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [checkNoSmallDiv, ih, Bool.and_true]
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    by_cases h1 : d + 1 < 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : d + 1 ≥ n
      · exact Or.inl (Or.inr h2)
      · refine Or.inr fun hmod => ?_
        rcases hn.eq_one_or_self_of_dvd (d + 1) (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private lemma primes160_cover_check :
    (List.range 160).all (fun n => n < 2 || !checkNoSmallDiv n n || primes160.contains n) = true := by
  decide +kernel

private lemma prime_lt_160_mem {p : ℕ} (hp : p.Prime) (hlt : p < 160) : p ∈ primes160 := by
  have h := List.all_eq_true.mp primes160_cover_check p (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem] at h
  rcases h with (h1 | h2) | h3
  · exact absurd hp.two_le (by omega)
  · rw [checkNoSmallDiv_of_prime hp p] at h2; contradiction
  · exact h3

private def isPrime160 (n : ℕ) : Bool :=
  2 ≤ n && (primes160.contains n || (160 ≤ n && n < 25600 && Nat.gcd n M160 == 1))

private lemma isPrime160_sound {n : ℕ} (h : isPrime160 n = true) : n.Prime := by
  simp only [isPrime160, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_eq_mem, beq_iff_eq] at h
  rcases h with ⟨h2, hmem | ⟨⟨h160, hlt⟩, hgcd⟩⟩
  · exact primes160_all_prime n hmem
  · by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < 160 := by nlinarith
    have hmf_mem : n.minFac ∈ primes160 := prime_lt_160_mem hmf_prime hmf_lt
    have hmf_dvd_M : n.minFac ∣ M160 := by
      rw [M160_eq_prod]; exact List.dvd_prod hmf_mem
    have hmf_dvd_gcd : n.minFac ∣ Nat.gcd n M160 := Nat.dvd_gcd (Nat.minFac_dvd n) hmf_dvd_M
    rw [hgcd] at hmf_dvd_gcd
    exact absurd (Nat.le_of_dvd (by omega) hmf_dvd_gcd) (by have := hmf_prime.two_le; omega)

set_option maxRecDepth 50000 in
private def qTable : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(1, 3), (2, 5), (3, 7), (5, 11), (6, 13), (8, 17), (9, 19), (11, 23), (14, 29), (15, 31), (18, 37), (20, 41), (21, 43), (23, 47), (26, 53), (33, 67), (44, 89)]),
  (3, [(2, 7), (4, 13), (6, 19), (10, 31), (12, 37), (14, 43), (20, 61), (22, 67), (24, 73), (26, 79)]),
  (5, [(2, 11), (6, 31), (8, 41), (12, 61), (14, 71), (20, 101), (26, 131), (30, 151), (36, 181)]),
  (7, [(4, 29), (6, 43), (10, 71), (16, 113), (18, 127)]),
  (11, [(2, 23), (6, 67), (8, 89), (18, 199), (30, 331), (32, 353)]),
  (13, [(4, 53), (6, 79), (10, 131), (12, 157)]),
  (17, [(6, 103), (8, 137), (14, 239), (18, 307)]),
  (19, [(10, 191), (12, 229), (22, 419), (24, 457)]),
  (23, [(2, 47), (6, 139), (12, 277), (26, 599)]),
  (29, [(2, 59), (8, 233), (12, 349), (18, 523)]),
  (31, [(10, 311), (12, 373), (22, 683)]),
  (37, [(4, 149), (6, 223), (16, 593)]),
  (41, [(2, 83), (18, 739), (20, 821)]),
  (43, [(4, 173), (10, 431)]),
  (47, [(6, 283), (14, 659), (20, 941)]),
  (53, [(2, 107), (14, 743), (20, 1061)]),
  (59, [(12, 709), (14, 827), (18, 1063)]),
  (61, [(6, 367), (12, 733), (16, 977)]),
  (67, [(4, 269), (24, 1609), (30, 2011)]),
  (71, [(8, 569), (12, 853), (26, 1847)]),
  (73, [(4, 293), (6, 439), (12, 877), (22, 1607)]),
  (79, [(4, 317), (18, 1423)]),
  (83, [(2, 167), (6, 499), (12, 997)]),
  (89, [(2, 179), (12, 1069), (24, 2137), (30, 2671)]),
  (97, [(4, 389), (10, 971), (16, 1553)]),
  (101, [(6, 607), (8, 809), (12, 1213), (36, 3637)]),
  (103, [(6, 619), (10, 1031), (12, 1237), (22, 2267)]),
  (107, [(6, 643), (8, 857)]),
  (109, [(10, 1091), (22, 2399)]),
  (113, [(2, 227), (14, 1583)]),
  (127, [(4, 509), (18, 2287), (24, 3049)]),
  (131, [(2, 263), (6, 787)]),
  (137, [(6, 823), (8, 1097)]),
  (139, [(4, 557), (12, 1669), (18, 2503)]),
  (149, [(8, 1193), (12, 1789)]),
  (151, [(6, 907), (10, 1511), (16, 2417)]),
  (157, [(10, 1571), (24, 3769)]),
  (163, [(4, 653), (16, 2609), (36, 5869)]),
  (167, [(14, 2339), (30, 5011)]),
  (173, [(2, 347), (6, 1039)]),
  (179, [(2, 359), (8, 1433)]),
  (181, [(6, 1087), (10, 1811), (16, 2897)]),
  (191, [(2, 383), (12, 2293)]),
  (193, [(4, 773), (10, 1931)]),
  (197, [(18, 3547), (24, 4729)]),
  (199, [(4, 797), (12, 2389), (18, 3583)]),
  (211, [(10, 2111), (22, 4643), (42, 8863)]),
  (223, [(12, 2677), (30, 6691)]),
  (227, [(24, 5449), (26, 5903)]),
  (229, [(12, 2749), (22, 5039)]),
  (233, [(2, 467), (6, 1399)]),
  (239, [(2, 479), (8, 1913)]),
  (241, [(6, 1447), (10, 2411)]),
  (251, [(2, 503), (18, 4519)]),
  (257, [(6, 1543), (38, 9767)]),
  (263, [(6, 1579), (20, 5261)]),
  (269, [(8, 2153), (12, 3229), (14, 3767)]),
  (271, [(6, 1627), (10, 2711)]),
  (277, [(4, 1109), (6, 1663)]),
  (281, [(2, 563), (12, 3373)]),
  (283, [(6, 1699), (24, 6793)]),
  (293, [(2, 587), (6, 1759)]),
  (307, [(4, 1229), (18, 5527)]),
  (311, [(6, 1867), (12, 3733)]),
  (313, [(6, 1879), (16, 5009)]),
  (317, [(26, 8243), (30, 9511)]),
  (331, [(6, 1987), (16, 5297)]),
  (337, [(10, 3371), (16, 5393)]),
  (347, [(6, 2083), (8, 2777)]),
  (349, [(10, 3491), (24, 8377)]),
  (353, [(14, 4943)]),
  (359, [(2, 719), (30, 10771)]),
  (367, [(6, 2203)]),
  (373, [(4, 1493), (6, 2239)]),
  (379, [(12, 4549), (18, 6823)]),
  (383, [(12, 4597), (30, 11491)]),
  (389, [(24, 9337), (38, 14783)]),
  (397, [(6, 2383), (16, 6353)]),
  (401, [(8, 3209), (12, 4813)]),
  (409, [(4, 1637), (10, 4091)]),
  (419, [(2, 839), (14, 5867)]),
  (421, [(10, 4211), (16, 6737)]),
  (431, [(2, 863), (8, 3449), (18, 7759)]),
  (433, [(4, 1733), (12, 5197)]),
  (439, [(10, 4391), (30, 13171)]),
  (443, [(2, 887), (6, 2659), (14, 6203)]),
  (449, [(8, 3593)]),
  (457, [(30, 13711), (36, 16453)]),
  (461, [(6, 2767)]),
  (463, [(12, 5557), (24, 11113)]),
  (467, [(6, 2803), (20, 9341)]),
  (479, [(8, 3833)]),
  (487, [(4, 1949), (10, 4871)]),
  (491, [(2, 983), (8, 3929), (18, 8839)]),
  (499, [(4, 1997), (40, 19961)]),
  (503, [(6, 3019)]),
  (509, [(2, 1019), (8, 4073)]),
  (521, [(32, 16673), (36, 18757)]),
  (523, [(10, 5231), (12, 6277)]),
  (541, [(18, 9739)]),
  (547, [(10, 5471), (16, 8753)]),
  (557, [(6, 3343)]),
  (563, [(14, 7883), (20, 11261)]),
  (569, [(12, 6829)]),
  (571, [(10, 5711)]),
  (577, [(4, 2309)]),
  (587, [(14, 8219)]),
  (593, [(2, 1187)]),
  (599, [(8, 4793), (14, 8387)]),
  (601, [(6, 3607)]),
  (607, [(6, 3643)]),
  (613, [(10, 6131), (22, 13487)]),
  (617, [(8, 4937)]),
  (619, [(4, 2477)]),
  (631, [(10, 6311), (12, 7573)]),
  (641, [(2, 1283)]),
  (643, [(12, 7717)]),
  (647, [(14, 9059), (20, 12941)]),
  (653, [(2, 1307)]),
  (659, [(2, 1319)]),
  (661, [(6, 3967)]),
  (673, [(4, 2693), (36, 24229)]),
  (677, [(8, 5417), (14, 9479)]),
  (683, [(2, 1367)]),
  (691, [(10, 6911)]),
  (701, [(18, 12619)]),
  (709, [(4, 2837)]),
  (719, [(2, 1439)]),
  (727, [(4, 2909)]),
  (733, [(10, 7331)]),
  (739, [(4, 2957)]),
  (743, [(2, 1487)]),
  (751, [(6, 4507)]),
  (757, [(16, 12113)]),
  (761, [(2, 1523)]),
  (769, []),
  (773, [])
]

private def hasWitness (c : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (k, ell) :: rest =>
    let r := c % ell
    if r != 0 && powMod ell 6 r k 1 != 1 then true
    else hasWitness c rest

private def checkPrimes (c : ℕ) : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => false
  | (q, ells) :: rest =>
    if c < 2 ^ q then true
    else hasWitness c ells && checkPrimes c rest

private def tableEntriesValid : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (q, ells) :: rest =>
    ells.all (fun p => p.1 < 64 && p.2 == p.1 * q + 1 && isPrime160 p.2) &&
    tableEntriesValid rest

private def tableSorted : ℕ → List (ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | lo, (q, _) :: rest => lo ≤ q && tableSorted (q + 1) rest

set_option maxHeartbeats 10000000 in
private theorem qTable_entries_valid : tableEntriesValid qTable = true := by decide +kernel

private theorem qTable_sorted : tableSorted 2 qTable = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem qTable_covers_primes :
    (List.range 775).all (fun p => p < 2 || !checkNoSmallDiv p p || qTable.any (fun e => e.1 == p)) = true := by
  decide +kernel

private lemma qTable_contains_prime {p : ℕ} (hp : p.Prime) (hlt : p < 775) :
    ∃ ells, (p, ells) ∈ qTable := by
  have h := List.all_eq_true.mp qTable_covers_primes p (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | ⟨⟨q, ells⟩, hmem, hqp⟩
  · exact absurd hp.two_le (by omega)
  · rw [checkNoSmallDiv_of_prime hp p] at h2; contradiction
  · subst hqp; exact ⟨ells, hmem⟩

private lemma hasWitness_sound {c q : ℕ} (hq : q.Prime) {ells : List (ℕ × ℕ)}
    (hvalid : ells.all (fun p => p.1 < 64 && p.2 == p.1 * q + 1 && isPrime160 p.2) = true)
    (hw : hasWitness c ells = true) : ¬ ∃ x : ℕ, x ^ q = c := by
  induction ells with
  | nil => simp [hasWitness] at hw
  | cons ke rest ih =>
    rcases ke with ⟨k, ell⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    rcases hvalid with ⟨⟨⟨hk64, hke⟩, hpr⟩, hrest⟩
    have hell : ell.Prime := isPrime160_sound hpr
    rw [hasWitness] at hw
    split_ifs at hw with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hpm : powMod ell 6 (c % ell) k 1 = (c % ell) ^ k % ell := by
        simpa [one_mul] using powMod_eq 6 ell (c % ell) k 1 (by omega) hell.one_lt
      rw [hpm] at hcond
      exact not_pow_of_witness hq hell hke hcond.1 hcond.2
    · exact ih hrest hw

private lemma tableSorted_le : ∀ (L : List (ℕ × List (ℕ × ℕ))) (lo : ℕ),
    tableSorted lo L = true → ∀ a ∈ L, lo ≤ a.1 := by
  intro L
  induction L with
  | nil => intro _ _ _ ha; simp at ha
  | cons hd tl ih =>
    intro lo hs a ha
    simp only [tableSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [List.mem_cons] at ha
    rcases ha with rfl | htl
    · exact hs.1
    · exact le_trans hs.1 (le_trans (Nat.le_succ _) (ih (hd.1 + 1) hs.2 a htl))

private lemma checkPrimes_sound_aux : ∀ (L : List (ℕ × List (ℕ × ℕ))) (lo c : ℕ),
    1 < c → c < 2 ^ 773 →
    tableEntriesValid L = true →
    tableSorted lo L = true →
    (∀ p : ℕ, p.Prime → lo ≤ p → p ≤ 773 → ∃ ells, (p, ells) ∈ L) →
    checkPrimes c L = true →
    ∀ p : ℕ, p.Prime → lo ≤ p → ¬ ∃ x : ℕ, x ^ p = c := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ _ _ hc; simp [checkPrimes] at hc
  | cons hd tl ih =>
    rcases hd with ⟨q, ells⟩
    intro lo c hc1 hc_hi hval hsort hcov hchk p hp hlo
    by_cases hp773 : 773 < p
    · rintro ⟨x, rfl⟩
      have hx2 : 2 ≤ x := by
        rcases Nat.lt_or_ge x 2 with hx | hx
        · interval_cases x
          · rw [zero_pow hp.ne_zero] at hc1; omega
          · simp at hc1
        · exact hx
      have h1 : 2 ^ 773 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ p ≤ x ^ p := Nat.pow_le_pow_left hx2 p
      exact absurd (le_trans h1 h2) (not_le_of_gt hc_hi)
    push Not at hp773
    simp only [tableEntriesValid, Bool.and_eq_true] at hval
    simp only [tableSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    rw [checkPrimes] at hchk
    split_ifs at hchk with hlt2q
    · obtain ⟨ells', hmem⟩ := hcov p hp hlo hp773
      have hqp : q ≤ p := by
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · cases h1; exact le_rfl
        · exact le_trans (Nat.le_succ q) (tableSorted_le tl (q + 1) hsort.2 (p, ells') h2)
      rintro ⟨x, rfl⟩
      have hx2 : 2 ≤ x := by
        rcases Nat.lt_or_ge x 2 with hx | hx
        · interval_cases x
          · rw [zero_pow hp.ne_zero] at hc1; omega
          · simp at hc1
        · exact hx
      have h1 : 2 ^ q ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hqp
      have h2 : 2 ^ p ≤ x ^ p := Nat.pow_le_pow_left hx2 p
      exact absurd (le_trans h1 h2) (not_le_of_gt hlt2q)
    · simp only [Bool.and_eq_true] at hchk
      by_cases hpq : p = q
      · subst hpq
        exact hasWitness_sound hp hval.1 hchk.1
      · obtain ⟨ells', hmem⟩ := hcov p hp hlo hp773
        have htl_mem : (p, ells') ∈ tl := by
          simp only [List.mem_cons] at hmem
          rcases hmem with h1 | h2
          · cases h1; exact absurd rfl hpq
          · exact h2
        have hqp1 : q + 1 ≤ p := tableSorted_le tl (q + 1) hsort.2 (p, ells') htl_mem
        refine ih (q + 1) c hc1 hc_hi hval.2 hsort.2 ?_ hchk.2 p hp hqp1
        intro r hr hrl hr773
        obtain ⟨er, hrmem⟩ := hcov r hr (le_trans hsort.1 (le_trans (Nat.le_succ q) hrl)) hr773
        simp only [List.mem_cons] at hrmem
        rcases hrmem with h1 | h2
        · cases h1; omega
        · exact ⟨er, h2⟩

private lemma checkPrimes_sound {c : ℕ} (hc1 : 1 < c) (hc_hi : c < 2 ^ 773)
    (hchk : checkPrimes c qTable = true) {q : ℕ} (hq : q.Prime) :
    ¬ ∃ x : ℕ, x ^ q = c :=
  checkPrimes_sound_aux qTable 2 c hc1 hc_hi qTable_entries_valid qTable_sorted
    (fun p hp _ hp773 => qTable_contains_prime hp (by omega)) hchk q hq hq.two_le

private lemma coprime_pow_of_mul_eq_pow {a b x q : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q.Prime) (hcop : Nat.Coprime a b) (h : a * b = x ^ q) :
    ∃ y : ℕ, y ^ q = a := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at h
    exact mul_ne_zero ha hb h
  have hdvd : ∀ p : ℕ, q ∣ a.factorization p := by
    intro p
    have hfac : (a * b).factorization p = (x ^ q).factorization p := congrArg (fun n => n.factorization p) h
    rw [Nat.factorization_mul ha hb, Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfac
    by_cases hpa : p ∈ a.primeFactors
    · have hpb : p ∉ b.primeFactors := by
        intro hmem
        have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hmem)
        rw [hcop.gcd_eq_one] at hd
        exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one hd
      have hb0 : b.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpb)
      rw [hb0, add_zero] at hfac
      exact ⟨x.factorization p, hfac⟩
    · have ha0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpa)
      rw [ha0]
      exact dvd_zero q
  refine ⟨a.factorization.prod (fun p e => p ^ (e / q)), ?_⟩
  rw [Finsupp.prod, ← Finset.prod_pow]
  have heq : ∏ p ∈ a.factorization.support, (p ^ (a.factorization p / q)) ^ q =
      a.factorization.prod (fun p e => p ^ e) := by
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]
  rw [heq, Nat.prod_factorization_pow_eq_self ha]

private def primPartFib (n : ℕ) : ℕ :=
  let fn := fibFast n
  (primeDivs n).foldl (fun acc r => strip 20 acc (fibFast (n / r))) fn

private def checkOneFib (n : ℕ) : Bool :=
  let fn := fibFast n
  let c := primPartFib n
  1 < c && c < 2 ^ 773 && fn % c == 0 && Nat.gcd c (fn / c) == 1 &&
  (primeDivs n).all (fun r => Nat.gcd c (fibFast (n / r)) == 1) &&
  checkPrimes c qTable

private def checkFibRange : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => checkOneFib n && checkFibRange k (n + 1)

private lemma checkFibRange_sound : ∀ k lo : ℕ, checkFibRange k lo = true →
    ∀ n : ℕ, lo ≤ n → n < lo + k → checkOneFib n = true := by
  intro k
  induction k with
  | zero => intro _ _ _ h1 h2; omega
  | succ k ih =>
    intro lo h n hlo hhi
    rw [checkFibRange, Bool.and_eq_true] at h
    by_cases heq : n = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private def primPartLuc (n : ℕ) : ℕ :=
  let ln := lucasFast n
  let c0 := strip 20 ln 2
  (primeDivs (2 * n)).foldl (fun acc r => strip 20 acc (fibFast (2 * n / r))) c0

private def checkOneLuc (n : ℕ) : Bool :=
  let ln := lucasFast n
  let c := primPartLuc n
  1 < c && c < 2 ^ 773 && c % 2 == 1 && ln % c == 0 && Nat.gcd c (ln / c) == 1 &&
  (primeDivs (2 * n)).all (fun r => Nat.gcd c (fibFast (2 * n / r)) == 1) &&
  checkPrimes c qTable

private def checkLucRange : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => checkOneLuc n && checkLucRange k (n + 1)

private lemma checkLucRange_sound : ∀ k lo : ℕ, checkLucRange k lo = true →
    ∀ n : ℕ, lo ≤ n → n < lo + k → checkOneLuc n = true := by
  intro k
  induction k with
  | zero => intro _ _ _ h1 h2; omega
  | succ k ih =>
    intro lo h n hlo hhi
    rw [checkLucRange, Bool.and_eq_true] at h
    by_cases heq : n = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private lemma checkOneFib_sound {m n b q : ℕ} (hm0 : 0 < m) (hmn : m < n) (hn : n ≤ 1100)
    (hq : q.Prime) (hchk : checkOneFib n = true) (hpow : Nat.fib m * Nat.fib n = b ^ q) : False := by
  simp only [checkOneFib, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hc1, hc_hi⟩, hdvd⟩, hcop_g⟩, hdivs⟩, hcp⟩
  set c := primPartFib n
  have hfn_eq : fibFast n = Nat.fib n := fibFast_eq (by omega)
  rw [hfn_eq] at hdvd hcop_g
  have hcdvd : c ∣ Nat.fib n := Nat.dvd_of_mod_eq_zero hdvd
  set g := Nat.fib n / c
  have hfn_mul : Nat.fib n = c * g := (Nat.mul_div_cancel' hcdvd).symm
  have hcop_fm : Nat.Coprime c (Nat.fib m) := by
    have hgdvd : Nat.gcd c (Nat.fib m) ∣ Nat.gcd (Nat.fib n) (Nat.fib m) :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hcdvd) (Nat.gcd_dvd_right _ _)
    rw [← Nat.fib_gcd] at hgdvd
    set d := Nat.gcd n m
    have hd_dvd : d ∣ n := Nat.gcd_dvd_left n m
    have hd_lt : d < n := lt_of_le_of_lt (Nat.gcd_le_right n hm0) hmn
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hm0
    have hnd_ne1 : n / d ≠ 1 := by
      intro h1
      have : d = n := by rw [← Nat.div_mul_cancel hd_dvd, h1, one_mul]
      omega
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hnd_ne1
    have hrn : r ∣ n := dvd_trans hrd (Nat.div_dvd_of_dvd hd_dvd)
    have hrmem : r ∈ primeDivs n := primeDivs_complete (by omega) (by omega) hr hrn
    have hcop_r : Nat.gcd c (Nat.fib (n / r)) = 1 := by
      have := hdivs r hrmem
      rwa [fibFast_eq (by have := Nat.div_le_self n r; omega)] at this
    have hd_dvd_nr : d ∣ n / r := by
      obtain ⟨k, hk⟩ := hrd
      have hmul : n = r * (d * k) := by
        calc n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * (r * k) := by rw [hk]
          _ = r * (d * k) := by ring
      exact ⟨k, by rw [hmul, Nat.mul_div_cancel_left _ hr.pos]⟩
    have hfib_dvd : Nat.fib d ∣ Nat.fib (n / r) := Nat.fib_dvd d (n / r) hd_dvd_nr
    have hfinal : Nat.gcd c (Nat.fib m) ∣ Nat.gcd c (Nat.fib (n / r)) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans hgdvd hfib_dvd)
    rw [hcop_r] at hfinal
    exact Nat.dvd_one.mp hfinal
  have hcop_all : Nat.Coprime c (Nat.fib m * g) := hcop_fm.mul_right hcop_g
  have hmul_eq : c * (Nat.fib m * g) = b ^ q := by
    rw [← hpow, hfn_mul]; ring
  have hfm_pos : 0 < Nat.fib m := Nat.fib_pos.mpr hm0
  have hfn_pos : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
  have hg_ne0 : g ≠ 0 := by
    intro hg0; rw [hg0, mul_zero] at hfn_mul; omega
  obtain ⟨y, hy⟩ := coprime_pow_of_mul_eq_pow (by omega) (mul_ne_zero (by omega) hg_ne0) hq hcop_all hmul_eq
  exact checkPrimes_sound hc1 hc_hi hcp hq ⟨y, hy⟩

private lemma lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [lucas]; omega

private lemma checkOneLuc_sound {m n b q : ℕ} (hmn : m < n) (hn : n ≤ 1100)
    (hq : q.Prime) (hchk : checkOneLuc n = true) (hpow : lucas m * lucas n = b ^ q) : False := by
  simp only [checkOneLuc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hc1, hc_hi⟩, hodd⟩, hdvd⟩, hcop_g⟩, hdivs⟩, hcp⟩
  set c := primPartLuc n
  have hln_eq : lucasFast n = lucas n := lucasFast_eq (by omega)
  rw [hln_eq] at hdvd hcop_g
  have hcdvd : c ∣ lucas n := Nat.dvd_of_mod_eq_zero hdvd
  set g := lucas n / c
  have hln_mul : lucas n = c * g := (Nat.mul_div_cancel' hcdvd).symm
  have hcop_lm : Nat.Coprime c (lucas m) := by
    by_cases hm0 : m = 0
    · subst hm0
      change Nat.Coprime c 2
      exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
    · have hlm_dvd : lucas m ∣ Nat.fib (2 * m) := ⟨Nat.fib m, by rw [fib_twice, mul_comm]⟩
      have hln_dvd : lucas n ∣ Nat.fib (2 * n) := ⟨Nat.fib n, by rw [fib_twice, mul_comm]⟩
      have hgdvd : Nat.gcd c (lucas m) ∣ Nat.gcd (Nat.fib (2 * n)) (Nat.fib (2 * m)) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_trans hcdvd hln_dvd))
          (dvd_trans (Nat.gcd_dvd_right _ _) hlm_dvd)
      rw [← Nat.fib_gcd] at hgdvd
      set d := Nat.gcd (2 * n) (2 * m)
      have hd_dvd : d ∣ 2 * n := Nat.gcd_dvd_left (2 * n) (2 * m)
      have hd_lt : d < 2 * n := lt_of_le_of_lt (Nat.gcd_le_right (2 * n) (by omega)) (by omega)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (2 * n) (by omega)
      have hnd_ne1 : 2 * n / d ≠ 1 := by
        intro h1
        have : d = 2 * n := by rw [← Nat.div_mul_cancel hd_dvd, h1, one_mul]
        omega
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hnd_ne1
      have hr2n : r ∣ 2 * n := dvd_trans hrd (Nat.div_dvd_of_dvd hd_dvd)
      have hrmem : r ∈ primeDivs (2 * n) := primeDivs_complete (by omega) (by omega) hr hr2n
      have hcop_r : Nat.gcd c (Nat.fib (2 * n / r)) = 1 := by
        have := hdivs r hrmem
        rwa [fibFast_eq (by have := Nat.div_le_self (2 * n) r; omega)] at this
      have hd_dvd_nr : d ∣ 2 * n / r := by
        obtain ⟨k, hk⟩ := hrd
        have hmul : 2 * n = r * (d * k) := by
          calc 2 * n = d * (2 * n / d) := (Nat.mul_div_cancel' hd_dvd).symm
            _ = d * (r * k) := by rw [hk]
            _ = r * (d * k) := by ring
        exact ⟨k, by rw [hmul, Nat.mul_div_cancel_left _ hr.pos]⟩
      have hfib_dvd : Nat.fib d ∣ Nat.fib (2 * n / r) := Nat.fib_dvd d (2 * n / r) hd_dvd_nr
      have hfinal : Nat.gcd c (lucas m) ∣ Nat.gcd c (Nat.fib (2 * n / r)) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans hgdvd hfib_dvd)
      rw [hcop_r] at hfinal
      exact Nat.dvd_one.mp hfinal
  have hcop_all : Nat.Coprime c (lucas m * g) := hcop_lm.mul_right hcop_g
  have hmul_eq : c * (lucas m * g) = b ^ q := by
    rw [← hpow, hln_mul]; ring
  have hlm_pos : 0 < lucas m := lucas_pos m
  have hln_pos : 0 < lucas n := lucas_pos n
  have hg_ne0 : g ≠ 0 := by
    intro hg0; rw [hg0, mul_zero] at hln_mul; omega
  obtain ⟨y, hy⟩ := coprime_pow_of_mul_eq_pow (by omega) (mul_ne_zero (by omega) hg_ne0) hq hcop_all hmul_eq
  exact checkPrimes_sound hc1 hc_hi hcp hq ⟨y, hy⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_0 : checkFibRange 88 13 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_1 : checkFibRange 100 101 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_2 : checkFibRange 100 201 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_3 : checkFibRange 100 301 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_4 : checkFibRange 100 401 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_5 : checkFibRange 100 501 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_6 : checkFibRange 100 601 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_7 : checkFibRange 100 701 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_8 : checkFibRange 100 801 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_9 : checkFibRange 100 901 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem fib_chunk_10 : checkFibRange 100 1001 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_0 : checkLucRange 94 7 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_1 : checkLucRange 100 101 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_2 : checkLucRange 100 201 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_3 : checkLucRange 100 301 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_4 : checkLucRange 100 401 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_5 : checkLucRange 100 501 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_6 : checkLucRange 100 601 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_7 : checkLucRange 100 701 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_8 : checkLucRange 100 801 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_9 : checkLucRange 100 901 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 200000 in
private theorem luc_chunk_10 : checkLucRange 100 1001 = true := by decide +kernel


private lemma fib_13_1100 {n : ℕ} (h13 : 13 ≤ n) (hn : n ≤ 1100) : checkOneFib n = true :=
  if h0 : n ≤ 100 then checkFibRange_sound 88 13 fib_chunk_0 n (by omega) (by omega)
  else
  if h1 : n ≤ 200 then checkFibRange_sound 100 101 fib_chunk_1 n (by omega) (by omega)
  else
  if h2 : n ≤ 300 then checkFibRange_sound 100 201 fib_chunk_2 n (by omega) (by omega)
  else
  if h3 : n ≤ 400 then checkFibRange_sound 100 301 fib_chunk_3 n (by omega) (by omega)
  else
  if h4 : n ≤ 500 then checkFibRange_sound 100 401 fib_chunk_4 n (by omega) (by omega)
  else
  if h5 : n ≤ 600 then checkFibRange_sound 100 501 fib_chunk_5 n (by omega) (by omega)
  else
  if h6 : n ≤ 700 then checkFibRange_sound 100 601 fib_chunk_6 n (by omega) (by omega)
  else
  if h7 : n ≤ 800 then checkFibRange_sound 100 701 fib_chunk_7 n (by omega) (by omega)
  else
  if h8 : n ≤ 900 then checkFibRange_sound 100 801 fib_chunk_8 n (by omega) (by omega)
  else
  if h9 : n ≤ 1000 then checkFibRange_sound 100 901 fib_chunk_9 n (by omega) (by omega)
  else
  if h10 : n ≤ 1100 then checkFibRange_sound 100 1001 fib_chunk_10 n (by omega) (by omega)
  else
  absurd hn (by omega)

private lemma luc_7_1100 {n : ℕ} (h7 : 7 ≤ n) (hn : n ≤ 1100) : checkOneLuc n = true :=
  if h0 : n ≤ 100 then checkLucRange_sound 94 7 luc_chunk_0 n (by omega) (by omega)
  else
  if h1 : n ≤ 200 then checkLucRange_sound 100 101 luc_chunk_1 n (by omega) (by omega)
  else
  if h2 : n ≤ 300 then checkLucRange_sound 100 201 luc_chunk_2 n (by omega) (by omega)
  else
  if h3 : n ≤ 400 then checkLucRange_sound 100 301 luc_chunk_3 n (by omega) (by omega)
  else
  if h4 : n ≤ 500 then checkLucRange_sound 100 401 luc_chunk_4 n (by omega) (by omega)
  else
  if h5 : n ≤ 600 then checkLucRange_sound 100 501 luc_chunk_5 n (by omega) (by omega)
  else
  if h6 : n ≤ 700 then checkLucRange_sound 100 601 luc_chunk_6 n (by omega) (by omega)
  else
  if h7 : n ≤ 800 then checkLucRange_sound 100 701 luc_chunk_7 n (by omega) (by omega)
  else
  if h8 : n ≤ 900 then checkLucRange_sound 100 801 luc_chunk_8 n (by omega) (by omega)
  else
  if h9 : n ≤ 1000 then checkLucRange_sound 100 901 luc_chunk_9 n (by omega) (by omega)
  else
  if h10 : n ≤ 1100 then checkLucRange_sound 100 1001 luc_chunk_10 n (by omega) (by omega)
  else
  absurd hn (by omega)

private def checkSmallFib : Bool :=
  (List.range 13).all fun n =>
    (List.range n).all fun m =>
      m ≤ 2 || (let x := fibFast m * fibFast n; x == 16 || (1 < x && x < 2 ^ 773 && checkPrimes x qTable))

private def checkSmallLuc : Bool :=
  (List.range 7).all fun n =>
    (List.range n).all fun m =>
      let x := lucasFast m * lucasFast n
      x == 8 || x == 36 || x == 4 || (1 < x && x < 2 ^ 773 && checkPrimes x qTable)

set_option maxHeartbeats 10000000 in
private theorem small_fib_ok : checkSmallFib = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem small_luc_ok : checkSmallLuc = true := by decide +kernel

end Helpers

theorem OMA.solution : OMA.R_mo_485037_R2.H2 := by
  constructor
  · intro m n b q hm hmn hn hq hpow
    by_cases h13 : 13 ≤ n
    · exact (checkOneFib_sound (by omega) hmn hn hq (fib_13_1100 h13 hn) hpow).elim
    · have h1 := List.all_eq_true.mp small_fib_ok n (List.mem_range.mpr (by omega))
      have h2 := List.all_eq_true.mp h1 m (List.mem_range.mpr hmn)
      rw [fibFast_eq (by omega), fibFast_eq (by omega)] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true] at h2
      rcases h2 with hle | (heq | ⟨⟨hx1, hxhi⟩, hcp⟩)
      · omega
      · exact heq
      · exact (checkPrimes_sound hx1 hxhi hcp hq ⟨b, hpow.symm⟩).elim
  · intro m n b q hmn hn hq hpow
    by_cases h7 : 7 ≤ n
    · exact (checkOneLuc_sound hmn hn hq (luc_7_1100 h7 hn) hpow).elim
    · have h1 := List.all_eq_true.mp small_luc_ok n (List.mem_range.mpr (by omega))
      have h2 := List.all_eq_true.mp h1 m (List.mem_range.mpr hmn)
      rw [lucasFast_eq (by omega), lucasFast_eq (by omega)] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true] at h2
      rcases h2 with ((h8 | h36) | h4) | ⟨⟨hx1, hxhi⟩, hcp⟩
      · exact Or.inl h8
      · exact Or.inr (Or.inl h36)
      · exact Or.inr (Or.inr h4)
      · exact (checkPrimes_sound hx1 hxhi hcp hq ⟨b, hpow.symm⟩).elim

