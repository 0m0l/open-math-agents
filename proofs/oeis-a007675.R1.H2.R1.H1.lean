import OMAReductions.R_oeis_a007675_R1_H2_R1
import Mathlib

-- Step oeis-a007675.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a007675.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- Squarefreeness of primorial p + 1 for primes p ≤ 103: each value is a product of distinct primes
-- (explicit factorizations, primality by trial division below 10^6 and Pratt certificates above).
-- The Bool Pratt checker and wheel trial division are reused from this account's proof of
-- (oeis-a172125.R1.H1).

namespace OMA.P_oeis_a007675_R1_H2_R1_H1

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
  (200560490131, 34, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1)]),
  (11072701, 2, [(2, 2), (3, 4), (5, 2), (1367, 1)]),
  (4896243013349, 2, [(2, 2), (4139, 1), (4933, 1), (59951, 1)]),
  (9792486026699, 2, [(2, 1), (4896243013349, 1)]),
  (78339888213593, 3, [(2, 3), (9792486026699, 1)]),
  (13808181181, 6, [(2, 2), (3, 1), (5, 1), (1109, 1), (207517, 1)]),
  (3437918863, 3, [(2, 1), (3, 1), (7, 1), (19, 1), (37, 1), (116437, 1)]),
  (185647618603, 2, [(2, 1), (3, 3), (3437918863, 1)]),
  (18564761860301, 2, [(2, 2), (5, 2), (185647618603, 1)]),
  (19026377261, 2, [(2, 2), (5, 1), (11, 1), (67, 1), (113, 1), (11423, 1)]),
  (2206123, 2, [(2, 1), (3, 1), (367687, 1)]),
  (120409385898983, 5, [(2, 1), (461, 1), (59197, 1), (2206123, 1)]),
  (525956867082542470777, 7, [(2, 3), (3, 1), (37, 1), (4919, 1), (120409385898983, 1)]),
  (42230501, 2, [(2, 2), (5, 3), (13, 1), (73, 1), (89, 1)]),
  (54730729297, 7, [(2, 4), (3, 4), (42230501, 1)]),
  (143581524529603, 2, [(2, 1), (3, 1), (1373, 1), (41161, 1), (423439, 1)]),
  (1873195913, 3, [(2, 3), (7, 2), (353, 1), (13537, 1)]),
  (2892214489673, 3, [(2, 3), (193, 1), (1873195913, 1)]),
  (29360389, 6, [(2, 2), (3, 1), (37, 1), (89, 1), (743, 1)]),
  (6701284981, 10, [(2, 2), (3, 3), (5, 1), (13, 1), (954599, 1)]),
  (74866755807733, 2, [(2, 2), (3, 1), (7, 2), (19, 1), (6701284981, 1)]),
  (16156160491570418147806951, 3, [(2, 1), (3, 1), (5, 2), (7, 2), (29360389, 1), (74866755807733, 1)]),
  (1503181961, 13, [(2, 3), (5, 1), (7, 1), (19, 1), (43, 1), (6571, 1)]),
  (7609688771, 2, [(2, 1), (5, 1), (9199, 1), (82723, 1)]),
  (15219377543, 5, [(2, 1), (7609688771, 1)]),
  (96888414202798247, 5, [(2, 1), (7, 1), (454723, 1), (15219377543, 1)]),
  (16074431, 7, [(2, 1), (5, 1), (31, 1), (51853, 1)]),
  (146827781, 2, [(2, 2), (5, 1), (11, 1), (31, 1), (21529, 1)]),
  (23601730345676111, 13, [(2, 1), (5, 1), (16074431, 1), (146827781, 1)]),
  (347370267227661001699, 3, [(2, 1), (3, 1), (11, 1), (223, 1), (23601730345676111, 1)]),
  (1004988035964897329167431269, 7, [(2, 2), (11, 1), (47, 1), (1399, 1), (347370267227661001699, 1)]),
  (180962261, 2, [(2, 2), (5, 1), (337, 1), (26849, 1)]),
  (21098028085469, 2, [(2, 2), (29147, 1), (180962261, 1)]),
  (29366851644838352357, 2, [(2, 2), (347981, 1), (21098028085469, 1)]),
  (64225891884294373371806141, 2, [(2, 2), (5, 1), (11, 1), (9941, 1), (29366851644838352357, 1)]),
  (2336993, 3, [(2, 5), (7, 1), (10433, 1)]),
  (13848803, 2, [(2, 1), (11, 1), (629491, 1)]),
  (5339109779, 2, [(2, 1), (11593, 1), (230273, 1)]),
  (106782195581, 2, [(2, 2), (5, 1), (5339109779, 1)]),
  (71237436024091007473549, 6, [(2, 2), (3, 1), (37, 1), (2029, 1), (740533, 1), (106782195581, 1)]),
  (19581193, 5, [(2, 3), (3, 2), (431, 1), (631, 1)]),
  (149817559, 11, [(2, 1), (3, 1), (11, 1), (1229, 1), (1847, 1)]),
  (6620951893, 2, [(2, 2), (3, 1), (97, 1), (137, 1), (41519, 1)]),
  (3967739403462756749, 2, [(2, 2), (149817559, 1), (6620951893, 1)]),
  (242387464553038099079594127301057, 5, [(2, 6), (3, 1), (16249, 1), (19581193, 1), (3967739403462756749, 1)]),
  (9700398839, 17, [(2, 1), (13, 1), (139, 1), (397, 1), (6761, 1)]),
  (4839613, 5, [(2, 2), (3, 1), (403301, 1)]),
  (179365737007, 5, [(2, 1), (3, 2), (29, 1), (71, 1), (4839613, 1)]),
  (6001315443334531, 2, [(2, 1), (3, 2), (5, 1), (11, 1), (71, 1), (179, 1), (541, 1), (881663, 1)])]

def T : List (ℕ × List ℕ) := [
  (2, [3]),
  (3, [7]),
  (5, [31]),
  (7, [211]),
  (11, [2311]),
  (13, [59, 509]),
  (17, [19, 97, 277]),
  (19, [347, 27953]),
  (23, [317, 703763]),
  (29, [331, 571, 34231]),
  (31, [200560490131]),
  (37, [181, 60611, 676421]),
  (41, [61, 450451, 11072701]),
  (43, [167, 78339888213593]),
  (47, [953, 46727, 13808181181]),
  (53, [73, 139, 173, 18564761860301]),
  (59, [277, 3467, 105229, 19026377261]),
  (61, [223, 525956867082542470777]),
  (67, [54730729297, 143581524529603]),
  (71, [1063, 303049, 598841, 2892214489673]),
  (73, [2521, 16156160491570418147806951]),
  (79, [22093, 1503181961, 96888414202798247]),
  (83, [265739, 1004988035964897329167431269]),
  (89, [131, 1039, 2719, 64225891884294373371806141]),
  (97, [2336993, 13848803, 71237436024091007473549]),
  (101, [960703, 242387464553038099079594127301057]),
  (103, [2297, 9700398839, 179365737007, 6001315443334531])]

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

theorem tab_ok : ∀ e ∈ T, e.2.prod = primorial e.1 + 1 ∧ e.2.Nodup ∧ ∀ q ∈ e.2, isP q = true := by
  decide +kernel

theorem cover : ∀ p, p < 104 → p.Prime → p ∈ T.map Prod.fst := by
  decide +kernel

end OMA.P_oeis_a007675_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a007675_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a007675_R1_H2_R1.H1
  intro p hp hle
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (OMA.P_oeis_a007675_R1_H2_R1_H1.cover p (by omega) hp)
  obtain ⟨hprod, hnd, hpr⟩ := OMA.P_oeis_a007675_R1_H2_R1_H1.tab_ok e he
  exact OMA.P_oeis_a007675_R1_H2_R1_H1.sq_of_list _ e.2 hprod (fun q hq => OMA.P_oeis_a007675_R1_H2_R1_H1.isP_sound q (hpr q hq)) hnd
