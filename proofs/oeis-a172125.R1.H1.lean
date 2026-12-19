import OMAReductions.R_oeis_a172125_R1

-- Step oeis-a172125.R1.H1: hypothesis H1 of reduction oeis-a172125.R1
-- Credit: @58trgrgy2s-oss
-- 1 <= n <= 100: a table of block lengths k; block n k - 1 is prime by kernel trial division
-- (< 10^6) or a kernel-checked list of Pratt (Lucas) certificates.

namespace OMA.P_oeis_a172125_R1_H1

open OMA.S_oeis_a172125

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


def C0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (336621041, 3, [(2, 4), (5, 1), (7, 1), (97, 1), (6197, 1)]),
  (659103998279, 11, [(2, 1), (11, 1), (89, 1), (336621041, 1)]),
  (554965566550919, 17, [(2, 1), (421, 1), (659103998279, 1)]),
  (104333526511572773, 2, [(2, 2), (47, 1), (554965566550919, 1)]),
  (208667053023145547, 2, [(2, 1), (104333526511572773, 1)]),
  (53916693990528892723199999, 47, [(2, 1), (131, 1), (986207, 1), (208667053023145547, 1)]),
  (484165439, 7, [(2, 1), (863, 1), (280513, 1)]),
  (968330879, 23, [(2, 1), (484165439, 1)]),
  (24107944793, 3, [(2, 3), (7873, 1), (382763, 1)]),
  (5339572260422399, 23, [(2, 1), (59, 1), (1877, 1), (24107944793, 1)]),
  (1784353, 15, [(2, 5), (3, 1), (18587, 1)]),
  (243153783311, 17, [(2, 1), (5, 1), (13627, 1), (1784353, 1)]),
  (257256702743039, 23, [(2, 1), (23, 2), (243153783311, 1)]),
  (3916439, 7, [(2, 1), (83, 1), (23593, 1)]),
  (1624349, 2, [(2, 2), (11, 1), (19, 1), (29, 1), (67, 1)]),
  (3248699, 2, [(2, 1), (1624349, 1)]),
  (6497399, 19, [(2, 1), (3248699, 1)]),
  (91964449, 7, [(2, 5), (3, 2), (319321, 1)]),
  (77285267579519, 41, [(2, 1), (420191, 1), (91964449, 1)]),
  (7696123, 2, [(2, 1), (3, 1), (7, 1), (23, 1), (31, 1), (257, 1)]),
  (4648458293, 2, [(2, 2), (151, 1), (7696123, 1)]),
  (1515397403519, 17, [(2, 1), (163, 1), (4648458293, 1)]),
  (10716421099, 3, [(2, 1), (3, 1), (29, 1), (239, 1), (439, 1), (587, 1)]),
  (40422340385429, 2, [(2, 2), (23, 1), (41, 1), (10716421099, 1)]),
  (51104428900363238399, 19, [(2, 1), (53, 1), (11927, 1), (40422340385429, 1)]),
  (102208857800726476799, 19, [(2, 1), (51104428900363238399, 1)]),
  (7584413, 2, [(2, 2), (11, 1), (172373, 1)]),
  (1562389079, 11, [(2, 1), (103, 1), (7584413, 1)]),
  (8060497, 15, [(2, 4), (3, 1), (31, 1), (5417, 1)]),
  (131093273123, 2, [(2, 1), (7, 1), (31, 1), (2011, 1), (150203, 1)])]

def C1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (483958036105479935999, 31, [(2, 1), (229, 1), (8060497, 1), (131093273123, 1)]),
  (1399609, 11, [(2, 3), (3, 2), (7, 1), (2777, 1)]),
  (30791399, 7, [(2, 1), (11, 1), (1399609, 1)]),
  (160808357, 2, [(2, 2), (151, 1), (266239, 1)]),
  (3859400569, 7, [(2, 3), (3, 1), (160808357, 1)]),
  (20925669885119, 17, [(2, 1), (2711, 1), (3859400569, 1)]),
  (3410507, 2, [(2, 1), (11, 2), (17, 1), (829, 1)]),
  (22828003511039, 11, [(2, 1), (11, 1), (19, 1), (67, 1), (239, 1), (3410507, 1)]),
  (1742063759, 7, [(2, 1), (2539, 1), (343061, 1)]),
  (3484127519, 11, [(2, 1), (1742063759, 1)]),
  (23154011, 2, [(2, 1), (5, 1), (11, 1), (210491, 1)]),
  (46308023, 5, [(2, 1), (23154011, 1)]),
  (13622467, 2, [(2, 1), (3, 1), (11, 1), (13, 1), (15877, 1)]),
  (81734803, 3, [(2, 1), (3, 1), (13622467, 1)]),
  (54512867, 2, [(2, 1), (29, 1), (199, 1), (4723, 1)]),
  (2493053, 2, [(2, 2), (623263, 1)]),
  (3520190837, 2, [(2, 2), (353, 1), (2493053, 1)]),
  (9733957, 2, [(2, 2), (3, 1), (811163, 1)]),
  (1150242230777, 3, [(2, 3), (14771, 1), (9733957, 1)]),
  (41408720307973, 2, [(2, 2), (3, 2), (1150242230777, 1)]),
  (1803450806689775604121, 7, [(2, 3), (3, 2), (5, 1), (311, 1), (389, 1), (41408720307973, 1)]),
  (13233229, 2, [(2, 2), (3, 1), (59, 1), (18691, 1)]),
  (6252209855569933, 2, [(2, 2), (3, 1), (89, 1), (149, 1), (2969, 1), (13233229, 1)]),
  (12928719680778263933113, 5, [(2, 3), (3, 1), (86161, 1), (6252209855569933, 1)]),
  (1202070371, 2, [(2, 1), (5, 1), (1321, 1), (90997, 1)]),
  (2404140743, 5, [(2, 1), (1202070371, 1)]),
  (277375334082883, 5, [(2, 1), (3, 1), (7, 1), (41, 1), (67, 1), (2404140743, 1)]),
  (3992540558789017903, 3, [(2, 1), (3, 1), (2399, 1), (277375334082883, 1)]),
  (14430857277281225436774452411449222962020919693877153, 15, [(2, 5), (3, 4), (17, 2), (373211, 1), (3992540558789017903, 1), (12928719680778263933113, 1)]),
  (146134147516542355172186967515724358241663029381756547410463402379573752707195234229944319999999999999, 79, [(2, 1), (179, 1), (54512867, 1), (81734803, 1), (3520190837, 1), (1803450806689775604121, 1), (14430857277281225436774452411449222962020919693877153, 1)])]

def C2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (47747057117759, 17, [(2, 1), (3643, 1), (55663, 1), (117731, 1)]),
  (66381441983, 5, [(2, 1), (47, 1), (1213, 1), (582181, 1)]),
  (2788020563287, 3, [(2, 1), (3, 1), (7, 1), (66381441983, 1)]),
  (470489622136934399, 29, [(2, 1), (84377, 1), (2788020563287, 1)]),
  (3659401, 71, [(2, 3), (3, 2), (5, 2), (19, 1), (107, 1)]),
  (36594011, 2, [(2, 1), (5, 1), (3659401, 1)]),
  (73188023, 5, [(2, 1), (36594011, 1)]),
  (76405079, 7, [(2, 1), (1583, 1), (24133, 1)]),
  (86694719, 11, [(2, 1), (11, 1), (59, 1), (66791, 1)]),
  (500502608147959, 3, [(2, 1), (3, 1), (13, 1), (467, 1), (28843, 1), (476381, 1)]),
  (20924440085561, 6, [(2, 3), (5, 1), (11, 1), (61, 1), (1471, 1), (529979, 1)]),
  (20945473673717965747415039999, 29, [(2, 1), (20924440085561, 1), (500502608147959, 1)])]

def CERTS : List (ℕ × ℕ × List (ℕ × ℕ)) := C0 ++ C1 ++ C2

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

/-- block length `k` for each `n` -/
def KS : List ℕ := [0, 3, 2, 1, 1, 2, 1, 3, 1, 2, 2, 2, 1, 2, 1, 2, 2, 3, 1, 2, 1, 2, 3, 3, 1, 17, 2, 4, 2, 6, 1, 2, 1, 10, 3, 2, 9, 3, 1, 2, 3, 2, 1, 4, 1, 2, 2, 3, 1, 4, 2, 8, 7, 2, 1, 2, 2, 3, 3, 2, 1, 11, 1, 3, 2, 2, 2, 5, 1, 3, 2, 11, 1, 4, 1, 3, 2, 7, 7, 5, 1, 4, 50, 2, 1, 2, 2, 7, 9, 2, 1, 4, 4, 2, 2, 4, 2, 3, 1, 14, 2]

def ok (n : ℕ) : Bool := Nat.ble 1 (KS.getD n 0) && isP (block n (KS.getD n 0) - 1)

def ok' (n : ℕ) : Bool := Nat.beq n 0 || ok n

theorem ok_all : ∀ n < 101, ok' n = true := by decide +kernel

end OMA.P_oeis_a172125_R1_H1

theorem OMA.solution : OMA.R_oeis_a172125_R1.H1 := by
  intro n h1 h2
  have h := OMA.P_oeis_a172125_R1_H1.ok_all n (by omega)
  simp only [OMA.P_oeis_a172125_R1_H1.ok', OMA.P_oeis_a172125_R1_H1.ok, Bool.or_eq_true,
    Nat.beq_eq, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with h | ⟨hk, hp⟩
  · omega
  · exact ⟨_, hk, OMA.P_oeis_a172125_R1_H1.isP_sound _ hp⟩
