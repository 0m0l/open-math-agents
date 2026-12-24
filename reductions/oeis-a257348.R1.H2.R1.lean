import OMAReductions.R_oeis_a257348_R1

-- Credit: @kimihiro64
/-!
The two sigma trajectories are checked below a common value cutoff of 10^15.
All transitions are certified by coprime prime-power products. Strict growth
then excludes meetings between one certified prefix and the entire other
tail, not merely meetings inside a finite rectangle. A007497 and A051572
are the two OEIS trajectory references.
-/

namespace OMA.R_oeis_a257348_R1_H2_R1

open OMA.S_oeis_a257348

-- The modular squaring and Lucas verifier are adapted from @i-kacba's
-- merged reduction oeis-a253176.R1.
private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)



private structure Cert where
  p : ℕ
  base : ℕ
  fs : List ℕ

private def checkPrimes : List Cert → List ℕ → Bool
  | [], _ => true
  | r :: rs, known =>
    decide (1 < r.p ∧ r.fs.prod = r.p - 1 ∧ (∀ a ∈ r.fs, a ∈ known) ∧
      modPower r.base (r.p - 1) r.p = 1 ∧
      (∀ a ∈ r.fs, modPower r.base ((r.p - 1) / a) r.p ≠ 1)) &&
    checkPrimes rs (r.p :: known)

private theorem checkPrimes_sound (table : List Cert) (known : List ℕ)
    (hk : ∀ p ∈ known, Nat.Prime p) (h : checkPrimes table known = true) :
    ∀ p ∈ table.map Cert.p ++ known, Nat.Prime p := by
  induction table generalizing known with
  | nil => simpa using hk
  | cons r rs ih =>
    simp only [checkPrimes, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hr⟩ := h
    have hprime := prime_from_factors r.p r.base r.fs h1 h2
      (fun a ha => hk a (h3 a ha)) h4 h5
    have hs : ∀ p ∈ r.p :: known, Nat.Prime p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hprime
      · exact hk p hp
    intro p hp
    apply ih (r.p :: known) hs hr p
    simpa only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append,
      or_assoc, or_comm, or_left_comm] using hp


private def certs : List Cert := [
  ⟨3, 2, [2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨8191, 17, [2, 3, 3, 5, 7, 13]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨3221, 10, [2, 2, 5, 7, 23]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨262657, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨131071, 3, [2, 3, 5, 17, 257]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨178481, 3, [2, 2, 2, 2, 5, 23, 97]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩]

private def certified : List ℕ := certs.map Cert.p ++ [2]

set_option maxRecDepth 10000 in
private theorem certified_primes : ∀ p ∈ certified, Nat.Prime p :=
  checkPrimes_sound certs [2] (by intro p hp; simp at hp; subst p; exact Nat.prime_two)
    (by decide +kernel)

private theorem sigma_mul {a b : ℕ} (hc : a.Coprime b) : sigma (a * b) = sigma a * sigma b :=
  hc.sum_divisors_mul

private theorem sigma_power {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_one_apply_prime_pow hp

private def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * prodF xs

private def sumF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => (∑ i ∈ Finset.range (e + 1), p ^ i) * sumF xs

private def validF : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: xs => decide (p ∈ certified ∧ (p ^ e).Coprime (prodF xs)) && validF xs

private theorem validF_sound (fs : List (ℕ × ℕ)) (h : validF fs = true) :
    sigma (prodF fs) = sumF fs := by
  induction fs with
  | nil => simp [prodF, sumF, sigma]
  | cons u xs ih =>
    obtain ⟨p, e⟩ := u
    simp only [validF, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hc⟩, hx⟩ := h
    change sigma (p ^ e * prodF xs) = _
    rw [sigma_mul hc, sigma_power (certified_primes p hp), ih hx]
    rfl

private structure Row where
  input : ℕ
  output : ℕ
  fs : List (ℕ × ℕ)

private def certTrace : ℕ → List Row → Bool
  | _, [] => true
  | seed, r :: rs =>
    decide (seed = r.input ∧ prodF r.fs = r.input ∧ sumF r.fs = r.output) &&
      validF r.fs && certTrace r.output rs

private def values : ℕ → List Row → List ℕ
  | seed, [] => [seed]
  | seed, r :: rs => seed :: values r.output rs

private theorem trace_eval (seed : ℕ) (rs : List Row) (i : ℕ)
    (hi : i < (values seed rs).length) (h : certTrace seed rs = true) :
    (sigma^[i]) seed = (values seed rs)[i]?.getD 0 := by
  induction rs generalizing seed i with
  | nil =>
    have hi0 : i = 0 := by simpa [values] using hi
    subst i
    rfl
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [certTrace, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hsi, hprod, hsum⟩, hvalid⟩, hrest⟩ := h
      have hs : sigma seed = r.output := by
        rw [hsi, ← hprod, validF_sound r.fs hvalid, hsum]
      have hbound : i < (values r.output rs).length := by
        simpa only [values, List.length_cons, Nat.succ_lt_succ_iff] using hi
      rw [Function.iterate_succ_apply, hs]
      exact ih r.output i hbound hrest

private def rows2 : List Row := [
  ⟨2, 3, [(2, 1)]⟩,
  ⟨3, 4, [(3, 1)]⟩,
  ⟨4, 7, [(2, 2)]⟩,
  ⟨7, 8, [(7, 1)]⟩,
  ⟨8, 15, [(2, 3)]⟩,
  ⟨15, 24, [(3, 1), (5, 1)]⟩,
  ⟨24, 60, [(2, 3), (3, 1)]⟩,
  ⟨60, 168, [(2, 2), (3, 1), (5, 1)]⟩,
  ⟨168, 480, [(2, 3), (3, 1), (7, 1)]⟩,
  ⟨480, 1512, [(2, 5), (3, 1), (5, 1)]⟩,
  ⟨1512, 4800, [(2, 3), (3, 3), (7, 1)]⟩,
  ⟨4800, 15748, [(2, 6), (3, 1), (5, 2)]⟩,
  ⟨15748, 28672, [(2, 2), (31, 1), (127, 1)]⟩,
  ⟨28672, 65528, [(2, 12), (7, 1)]⟩,
  ⟨65528, 122880, [(2, 3), (8191, 1)]⟩,
  ⟨122880, 393192, [(2, 13), (3, 1), (5, 1)]⟩,
  ⟨393192, 1098240, [(2, 3), (3, 2), (43, 1), (127, 1)]⟩,
  ⟨1098240, 4124736, [(2, 9), (3, 1), (5, 1), (11, 1), (13, 1)]⟩,
  ⟨4124736, 15605760, [(2, 6), (3, 3), (7, 1), (11, 1), (31, 1)]⟩,
  ⟨15605760, 50328576, [(2, 13), (3, 1), (5, 1), (127, 1)]⟩,
  ⟨50328576, 149873152, [(2, 10), (3, 2), (43, 1), (127, 1)]⟩,
  ⟨149873152, 371226240, [(2, 9), (11, 1), (13, 1), (23, 1), (89, 1)]⟩,
  ⟨371226240, 1710858240, [(2, 7), (3, 5), (5, 1), (7, 1), (11, 1), (31, 1)]⟩,
  ⟨1710858240, 7926750720, [(2, 13), (3, 3), (5, 1), (7, 1), (13, 1), (17, 1)]⟩,
  ⟨7926750720, 33463001088, [(2, 9), (3, 4), (5, 1), (7, 1), (43, 1), (127, 1)]⟩,
  ⟨33463001088, 109760857440, [(2, 13), (3, 2), (11, 4), (31, 1)]⟩,
  ⟨109760857440, 384120963072, [(2, 5), (3, 1), (5, 1), (13, 1), (43, 1), (127, 1), (3221, 1)]⟩,
  ⟨384120963072, 1468475386560, [(2, 14), (3, 5), (7, 2), (11, 1), (179, 1)]⟩,
  ⟨1468475386560, 7157589626880, [(2, 6), (3, 4), (5, 1), (7, 2), (13, 1), (19, 1), (31, 1), (151, 1)]⟩,
  ⟨7157589626880, 33151875434496, [(2, 12), (3, 2), (5, 1), (7, 1), (11, 2), (19, 2), (127, 1)]⟩,
  ⟨33151875434496, 125038913126400, [(2, 11), (3, 2), (7, 1), (13, 1), (19, 1), (127, 1), (8191, 1)]⟩,
  ⟨125038913126400, 564210119465811, [(2, 26), (3, 2), (5, 2), (7, 2), (13, 2)]⟩,
  ⟨564210119465811, 1122936998543360, [(3, 2), (7, 1), (13, 1), (19, 1), (31, 1), (61, 1), (73, 1), (262657, 1)]⟩]

private def rows5 : List Row := [
  ⟨5, 6, [(5, 1)]⟩,
  ⟨6, 12, [(2, 1), (3, 1)]⟩,
  ⟨12, 28, [(2, 2), (3, 1)]⟩,
  ⟨28, 56, [(2, 2), (7, 1)]⟩,
  ⟨56, 120, [(2, 3), (7, 1)]⟩,
  ⟨120, 360, [(2, 3), (3, 1), (5, 1)]⟩,
  ⟨360, 1170, [(2, 3), (3, 2), (5, 1)]⟩,
  ⟨1170, 3276, [(2, 1), (3, 2), (5, 1), (13, 1)]⟩,
  ⟨3276, 10192, [(2, 2), (3, 2), (7, 1), (13, 1)]⟩,
  ⟨10192, 24738, [(2, 4), (7, 2), (13, 1)]⟩,
  ⟨24738, 61440, [(2, 1), (3, 1), (7, 1), (19, 1), (31, 1)]⟩,
  ⟨61440, 196584, [(2, 12), (3, 1), (5, 1)]⟩,
  ⟨196584, 491520, [(2, 3), (3, 1), (8191, 1)]⟩,
  ⟨491520, 1572840, [(2, 15), (3, 1), (5, 1)]⟩,
  ⟨1572840, 5433480, [(2, 3), (3, 2), (5, 1), (17, 1), (257, 1)]⟩,
  ⟨5433480, 20180160, [(2, 3), (3, 5), (5, 1), (13, 1), (43, 1)]⟩,
  ⟨20180160, 94859856, [(2, 6), (3, 2), (5, 1), (7, 2), (11, 1), (13, 1)]⟩,
  ⟨94859856, 355532800, [(2, 4), (3, 3), (7, 1), (13, 1), (19, 1), (127, 1)]⟩,
  ⟨355532800, 1040179456, [(2, 16), (5, 2), (7, 1), (31, 1)]⟩,
  ⟨1040179456, 2143289344, [(2, 8), (31, 1), (131071, 1)]⟩,
  ⟨2143289344, 4966055344, [(2, 22), (7, 1), (73, 1)]⟩,
  ⟨4966055344, 10092086208, [(2, 4), (37, 1), (47, 1), (178481, 1)]⟩,
  ⟨10092086208, 31800637440, [(2, 6), (3, 2), (19, 1), (31, 1), (151, 1), (197, 1)]⟩,
  ⟨31800637440, 137371852800, [(2, 11), (3, 2), (5, 1), (11, 1), (13, 1), (19, 1), (127, 1)]⟩,
  ⟨137371852800, 641012414823, [(2, 13), (3, 4), (5, 2), (7, 2), (13, 2)]⟩,
  ⟨641012414823, 1188901683200, [(3, 3), (11, 2), (19, 1), (31, 1), (43, 1), (61, 1), (127, 1)]⟩,
  ⟨1188901683200, 3994317680640, [(2, 20), (5, 2), (7, 1), (11, 1), (19, 1), (31, 1)]⟩,
  ⟨3994317680640, 15513138561024, [(2, 12), (3, 1), (5, 1), (7, 2), (31, 1), (127, 1), (337, 1)]⟩,
  ⟨15513138561024, 51088246210560, [(2, 16), (3, 2), (13, 2), (19, 1), (8191, 1)]⟩,
  ⟨51088246210560, 178942786928640, [(2, 15), (3, 1), (5, 1), (13, 1), (61, 1), (131071, 1)]⟩,
  ⟨178942786928640, 777887204050944, [(2, 22), (3, 2), (5, 1), (7, 1), (17, 1), (31, 1), (257, 1)]⟩,
  ⟨777887204050944, 2614903400229120, [(2, 11), (3, 4), (13, 1), (43, 1), (47, 1), (178481, 1)]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check2 : certTrace 2 rows2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check5 : certTrace 5 rows5 = true := by decide +kernel

private theorem sigma_gt {n : ℕ} (hn : 1 < n) : n < sigma n := by
  unfold sigma
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : 1 ≤ ∑ d ∈ n.properDivisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  omega

private theorem orbit_gt_one {seed : ℕ} (hs : 1 < seed) (i : ℕ) :
    1 < (sigma^[i]) seed := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (sigma_gt ih)

private theorem orbit_mono {seed : ℕ} (hs : 1 < seed) :
    StrictMono (fun i : ℕ => (sigma^[i]) seed) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [Function.iterate_succ_apply']
  exact sigma_gt (orbit_gt_one hs i)

private theorem val2 (i : ℕ) (hi : i < 34) :
    (sigma^[i]) 2 = (values 2 rows2)[i]?.getD 0 :=
  trace_eval 2 rows2 i hi check2

private theorem val5 (j : ℕ) (hj : j < 33) :
    (sigma^[j]) 5 = (values 5 rows5)[j]?.getD 0 :=
  trace_eval 5 rows5 j hj check5

private theorem list_disjoint :
    (values 2 rows2).all (fun n => !(values 5 rows5).contains n) = true := by decide +kernel

private theorem get_mem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i]?.getD 0 ∈ l := by
  rw [List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem finite_disjoint (i : Fin 33) (j : Fin 32) :
    (values 2 rows2)[i.val]?.getD 0 ≠ (values 5 rows5)[j.val]?.getD 0 := by
  intro e
  have hi : i.val < (values 2 rows2).length := Nat.lt_trans i.isLt (by decide)
  have hj : j.val < (values 5 rows5).length := Nat.lt_trans j.isLt (by decide)
  have ha := List.all_eq_true.mp list_disjoint _ (get_mem hi)
  have hb := List.contains_iff_mem.mpr (get_mem hj)
  rw [e, hb] at ha
  contradiction

theorem early_disjoint (i j : ℕ) (h : i < 33 ∨ j < 32) :
    (sigma^[i]) 2 ≠ (sigma^[j]) 5 := by
  have aLo := val2 32 (by decide)
  have aHi := val2 33 (by decide)
  have bLo := val5 31 (by decide)
  have bHi := val5 32 (by decide)
  change (sigma^[32]) 2 = 564210119465811 at aLo
  change (sigma^[33]) 2 = 1122936998543360 at aHi
  change (sigma^[31]) 5 = 777887204050944 at bLo
  change (sigma^[32]) 5 = 2614903400229120 at bHi
  have ma := (orbit_mono (by decide : 1 < (2 : ℕ))).monotone
  have mb := (orbit_mono (by decide : 1 < (5 : ℕ))).monotone
  by_cases hi : i < 33
  · by_cases hj : j < 32
    · rw [val2 i (by omega), val5 j (by omega)]
      exact finite_disjoint ⟨i, hi⟩ ⟨j, hj⟩
    · have h1 := ma (show i ≤ 32 by omega)
      have h2 := mb (show 32 ≤ j by omega)
      change (sigma^[i]) 2 ≤ (sigma^[32]) 2 at h1
      change (sigma^[32]) 5 ≤ (sigma^[j]) 5 at h2
      omega
  · have hj : j < 32 := h.resolve_left hi
    have h1 := ma (show 33 ≤ i by omega)
    have h2 := mb (show j ≤ 31 by omega)
    change (sigma^[33]) 2 ≤ (sigma^[i]) 2 at h1
    change (sigma^[j]) 5 ≤ (sigma^[31]) 5 at h2
    omega

def H1 : Prop :=
  ∀ i j : ℕ, 33 ≤ i → 32 ≤ j → i ≤ j → (sigma^[i]) 2 ≠ (sigma^[j]) 5

def H2 : Prop :=
  ∀ i j : ℕ, 33 ≤ i → 32 ≤ j → j < i → (sigma^[i]) 2 ≠ (sigma^[j]) 5

theorem main : H1 → H2 → OMA.R_oeis_a257348_R1.H2 := by
  intro h1 h2 i j _
  by_cases h : i < 33 ∨ j < 32
  · exact early_disjoint i j h
  · by_cases hij : i ≤ j
    · exact h1 i j (by omega) (by omega) hij
    · exact h2 i j (by omega) (by omega) (by omega)

end OMA.R_oeis_a257348_R1_H2_R1