import OMAReductions.R_oeis_a007675_R1_H1_R1
import Mathlib

-- Step oeis-a007675.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a007675.R1.H1.R1
-- Credit: @58trgrgy2s-oss
-- Squarefreeness of primorial p - 1 for primes p ≤ 101: each value is a product of distinct primes
-- (explicit factorizations, primality by trial division below 10^6 and Pratt certificates above).
-- The Bool Pratt checker and wheel trial division are reused from this account's proof of
-- (oeis-a172125.R1.H1).

namespace OMA.P_oeis_a007675_R1_H1_R1_H1

/-- trial division by `d, d + 2, d + 6, d + 8, …` (the numbers `≡ ±1 mod 6` from `d ≡ 5`) -/
def pw (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt n (d * d) ||
      (!(Nat.beq (n % d) 0) && !(Nat.beq (n % (d + 2)) 0) && pw n f (d + 6))

theorem pw_sound (n : ℕ) : ∀ (f d : ℕ), d % 6 = 5 → pw n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → (e % 6 = 1 ∨ e % 6 = 5) → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ h; simp [pw] at h
  | succ f ih =>
    intro d hd h e hde hen he6
    simp only [pw, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, Nat.beq_eq, ne_eq] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · have hc : e = d ∨ e = d + 2 ∨ d + 6 ≤ e := by omega
      rcases hc with rfl | rfl | hc
      · exact h1
      · exact h2
      · exact ih (d + 6) (by omega) h3 e hc hen he6

/-- primality from the 6-wheel trial division -/
def pt (n : ℕ) : Bool :=
  Nat.ble 5 n && !(Nat.beq (n % 2) 0) && !(Nat.beq (n % 3) 0) && pw n 32000 5

theorem pt_sound (n : ℕ) (h : pt n = true) : n.Prime := by
  simp only [pt, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.eq_false_iff, Nat.beq_eq,
    ne_eq] at h
  obtain ⟨⟨⟨h5, h2⟩, h3⟩, hw⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have hm2 : n.minFac ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm3 : n.minFac ≠ 3 := fun h => h3 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm5 : 5 ≤ n.minFac := by
    have := hmp.two_le
    rcases (show n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ 5 ≤ n.minFac by omega) with
      h | h | h | h
    · exact absurd h hm2
    · exact absurd h hm3
    · exfalso; rw [h] at hmp; norm_num at hmp
    · exact h
  have h6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by
    have a2 : ¬ 2 ∣ n.minFac := fun hd =>
      hm2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hd).symm
    have a3 : ¬ 3 ∣ n.minFac := fun hd =>
      hm3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp hd).symm
    omega
  exact pw_sound n 32000 5 rfl hw n.minFac hm5 (by nlinarith) h6
    (Nat.mod_eq_zero_of_dvd hdvd)

def pt' (n : ℕ) : Bool := Nat.beq n 2 || Nat.beq n 3 || pt n

theorem pt'_sound (n : ℕ) (h : pt' n = true) : n.Prime := by
  simp only [pt', Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with (rfl | rfl) | h
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact pt_sound n h

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Lucas (Pratt) primality certificate; `E` lists the prime factorization of `p - 1` as
(prime, exponent) pairs. -/
theorem lucas_cert (p a f : ℕ) (E : List (ℕ × ℕ)) (hp : 1 < p) (hL : ∀ x ∈ E, x.1.Prime)
    (hfac : (E.map (fun x => x.1 ^ x.2)).prod = p - 1) (hf : p - 1 < 256 ^ f)
    (ha : powMod p f a (p - 1) = 1)
    (hd : ∀ x ∈ E, powMod p f a ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p f a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    have hqx : q = x.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqb)
    subst hqx
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p f a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd x hx

/-- One Pratt step: `p` with base `a` and factorization `E` of `p - 1`, whose primes pass `ok`. -/
def chkEntry (ok : ℕ → Bool) (p a : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  let f := Nat.log2 p / 8 + 1
  Nat.blt 1 p && Nat.blt (p - 1) (256 ^ f) && Nat.beq (E.map (fun x => x.1 ^ x.2)).prod (p - 1) &&
    E.all (fun x => ok x.1) && Nat.beq (powMod p f a (p - 1)) 1 &&
    E.all (fun x => !(Nat.beq (powMod p f a ((p - 1) / x.1)) 1))

theorem prime_of_chkEntry (ok : ℕ → Bool) (hok : ∀ q, ok q = true → q.Prime) (p a : ℕ)
    (E : List (ℕ × ℕ)) (h : chkEntry ok p a E = true) : p.Prime := by
  simp only [chkEntry, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, hf⟩, hfac⟩, hL⟩, ha⟩, hd⟩ := h
  exact lucas_cert p a _ E h1 (fun x hx => hok _ (hL x hx)) hfac hf ha hd

/-- Check a list of Pratt entries in order; each may use small primes (`base`) or earlier entries. -/
def chkList (base : ℕ → Bool) : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | (p, a, E) :: rest, acc =>
      chkEntry (fun q => base q || acc.contains q) p a E && chkList base rest (p :: acc)

theorem chkList_sound (base : ℕ → Bool) (hb : ∀ q, base q = true → q.Prime) :
    ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), (∀ q ∈ acc, q.Prime) →
      chkList base L acc = true → ∀ x ∈ L, x.1.Prime := by
  intro L
  induction L with
  | nil => intro _ _ _ x hx; simp at hx
  | cons e rest ih =>
    obtain ⟨p, a, E⟩ := e
    intro acc hacc h x hx
    simp only [chkList, Bool.and_eq_true] at h
    have hp : p.Prime := prime_of_chkEntry _ (fun q hq => by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hq
      rcases hq with hq | hq
      · exact hb q hq
      · exact hacc q hq) p a E h.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact ih (p :: acc) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact hacc q hq) h.2 x hx


def CERTS : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (81894851, 2, [(2, 1), (5, 2), (151, 1), (10847, 1)]),
  (222535301, 2, [(2, 2), (5, 2), (13, 1), (71, 1), (2411, 1)]),
  (38031282940901, 2, [(2, 2), (5, 2), (1709, 1), (222535301, 1)]),
  (304250263527209, 3, [(2, 3), (38031282940901, 1)]),
  (92608862041, 26, [(2, 3), (3, 2), (5, 1), (17, 1), (47, 1), (321961, 1)]),
  (13458889, 7, [(2, 3), (3, 2), (107, 1), (1747, 1)]),
  (53835557, 2, [(2, 2), (13458889, 1)]),
  (59799107, 2, [(2, 1), (2437, 1), (12269, 1)]),
  (1143707681, 3, [(2, 5), (5, 1), (659, 1), (10847, 1)]),
  (9055159, 3, [(2, 1), (3, 1), (7, 1), (37, 1), (5827, 1)]),
  (27600124633, 5, [(2, 3), (3, 1), (127, 1), (9055159, 1)]),
  (17416228873, 5, [(2, 3), (3, 1), (7, 1), (131, 1), (179, 1), (4421, 1)]),
  (69664915493, 2, [(2, 2), (17416228873, 1)]),
  (85738903, 3, [(2, 1), (3, 1), (1901, 1), (7517, 1)]),
  (308243329, 19, [(2, 7), (3, 1), (617, 1), (1301, 1)]),
  (1232973317, 2, [(2, 2), (308243329, 1)]),
  (1146665184811, 2, [(2, 1), (3, 1), (5, 1), (31, 1), (1232973317, 1)]),
  (2682037, 2, [(2, 2), (3, 2), (7, 1), (29, 1), (367, 1)]),
  (3663952901803, 3, [(2, 1), (3, 4), (41, 1), (67, 1), (2531, 1), (3253, 1)]),
  (17975352936245519, 11, [(2, 1), (11, 1), (223, 1), (3663952901803, 1)]),
  (260681003321, 3, [(2, 3), (5, 1), (823, 1), (1013, 1), (7817, 1)]),
  (2140320249725509, 6, [(2, 2), (3, 3), (17, 1), (47, 1), (109, 1), (1319, 1), (172519, 1)]),
  (2619441889562419, 3, [(2, 1), (3, 1), (79, 1), (1231, 1), (5701, 1), (787447, 1)]),
  (5164580690485510422647, 5, [(2, 1), (7, 1), (140831, 1), (2619441889562419, 1)]),
  (130126775077472920609013813, 2, [(2, 2), (6299, 1), (5164580690485510422647, 1)]),
  (1283753, 3, [(2, 3), (37, 1), (4337, 1)]),
  (15405037, 2, [(2, 2), (3, 1), (1283753, 1)]),
  (154050371, 10, [(2, 1), (5, 1), (15405037, 1)]),
  (4535159, 13, [(2, 1), (17, 1), (133387, 1)]),
  (346710928220677, 5, [(2, 2), (3, 2), (79, 1), (26881, 1), (4535159, 1)]),
  (45072420668688011, 6, [(2, 1), (5, 1), (13, 1), (346710928220677, 1)]),
  (14149661161, 7, [(2, 3), (3, 1), (5, 1), (719, 1), (163997, 1)]),
  (396254083, 2, [(2, 1), (3, 1), (7, 2), (19, 1), (70937, 1)]),
  (4507916250522667371853, 2, [(2, 2), (3, 1), (67, 1), (396254083, 1), (14149661161, 1)]),
  (72730720785932715377476303, 6, [(2, 1), (3, 1), (2689, 1), (4507916250522667371853, 1)]),
  (87394343, 7, [(2, 1), (7, 3), (23, 1), (29, 1), (191, 1)]),
  (35221517, 2, [(2, 2), (11, 1), (19, 1), (42131, 1)]),
  (289813429, 2, [(2, 2), (3, 2), (59, 1), (136447, 1)]),
  (4087579236069144692507, 2, [(2, 1), (7, 1), (28603, 1), (35221517, 1), (289813429, 1)]),
  (67992793012774152815161439, 11, [(2, 1), (8317, 1), (4087579236069144692507, 1)]),
  (23768741896345550770650537601358309, 2, [(2, 2), (87394343, 1), (67992793012774152815161439, 1)]),
  (1160749, 2, [(2, 2), (3, 2), (19, 1), (1697, 1)]),
  (4642997, 2, [(2, 2), (1160749, 1)]),
  (18119091500633, 3, [(2, 3), (23, 1), (127, 1), (167, 1), (4642997, 1)]),
  (15441781, 10, [(2, 2), (3, 1), (5, 1), (17, 1), (15139, 1)]),
  (92650687, 17, [(2, 1), (3, 1), (15441781, 1)]),
  (637345002379871, 11, [(2, 1), (5, 1), (687901, 1), (92650687, 1)]),
  (34575048572282567142346657278943, 13, [(2, 1), (3, 1), (499, 1), (18119091500633, 1), (637345002379871, 1)]),
  (498348672643, 2, [(2, 1), (3, 3), (1021, 1), (1987, 1), (4549, 1)]),
  (2990092035859, 2, [(2, 1), (3, 1), (498348672643, 1)]),
  (187838879, 7, [(2, 1), (43, 1), (71, 1), (30763, 1)]),
  (31088770643609114251, 3, [(2, 1), (3, 1), (5, 3), (1399, 1), (157739, 1), (187838879, 1)]),
  (12622040881305300385907, 2, [(2, 1), (7, 1), (29, 1), (31088770643609114251, 1)]),
  (77877992237653703381046191, 7, [(2, 1), (5, 1), (617, 1), (12622040881305300385907, 1)])]

def T : List (ℕ × List ℕ) := [
  (2, []),
  (3, [5]),
  (5, [29]),
  (7, [11, 19]),
  (11, [2309]),
  (13, [30029]),
  (17, [61, 8369]),
  (19, [53, 197, 929]),
  (23, [37, 131, 46027]),
  (29, [79, 81894851]),
  (31, [228737, 876817]),
  (37, [229, 541, 1549, 38669]),
  (41, [304250263527209]),
  (43, [141269, 92608862041]),
  (47, [191, 53835557, 59799107]),
  (53, [87337, 326257, 1143707681]),
  (59, [27600124633, 69664915493]),
  (61, [1193, 85738903, 1146665184811]),
  (67, [163, 2682037, 17975352936245519]),
  (71, [260681003321, 2140320249725509]),
  (73, [313, 130126775077472920609013813]),
  (79, [163, 2843, 154050371, 45072420668688011]),
  (83, [139, 26417, 72730720785932715377476303]),
  (89, [23768741896345550770650537601358309]),
  (97, [66683, 34575048572282567142346657278943]),
  (101, [2990092035859, 77877992237653703381046191])]

/-- trial division, only attempted below `10 ^ 6` -/
def ptS (n : ℕ) : Bool := Nat.blt n 1000000 && pt' n

theorem ptS_sound (n : ℕ) (h : ptS n = true) : n.Prime := by
  simp only [ptS, Bool.and_eq_true] at h
  exact pt'_sound n h.2

theorem certs_ok : chkList ptS CERTS [] = true := by decide +kernel

theorem certs_prime (v : ℕ) (h : (CERTS.map (·.1)).contains v = true) : v.Prime := by
  rw [List.contains_iff_mem, List.mem_map] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact chkList_sound ptS ptS_sound CERTS [] (by simp) certs_ok x hx

def isP (v : ℕ) : Bool := (Nat.blt v 1000000 && pt' v) || (CERTS.map (·.1)).contains v

theorem isP_sound (v : ℕ) (h : isP v = true) : v.Prime := by
  simp only [isP, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact pt'_sound v h.2
  · exact certs_prime v h

theorem sq_of_list (n : ℕ) (L : List ℕ) (hprod : L.prod = n) (hp : ∀ q ∈ L, q.Prime)
    (hnd : L.Nodup) : Squarefree n := by
  have hn : n ≠ 0 := by
    rw [← hprod]
    exact List.prod_ne_zero (fun h => Nat.not_prime_zero (hp 0 h))
  rw [Nat.squarefree_iff_nodup_primeFactorsList hn]
  exact (Nat.primeFactorsList_unique hprod hp).nodup_iff.mp hnd

theorem tab_ok : ∀ e ∈ T, e.2.prod = primorial e.1 - 1 ∧ e.2.Nodup ∧ ∀ q ∈ e.2, isP q = true := by
  decide +kernel

theorem cover : ∀ p, p < 102 → p.Prime → p ∈ T.map Prod.fst := by
  decide +kernel

end OMA.P_oeis_a007675_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a007675_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a007675_R1_H1_R1.H1
  intro p hp hle
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (OMA.P_oeis_a007675_R1_H1_R1_H1.cover p (by omega) hp)
  obtain ⟨hprod, hnd, hpr⟩ := OMA.P_oeis_a007675_R1_H1_R1_H1.tab_ok e he
  exact OMA.P_oeis_a007675_R1_H1_R1_H1.sq_of_list _ e.2 hprod (fun q hq => OMA.P_oeis_a007675_R1_H1_R1_H1.isP_sound q (hpr q hq)) hnd
