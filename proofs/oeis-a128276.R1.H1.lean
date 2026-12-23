import OMAReductions.R_oeis_a128276_R1

namespace FactorPairSieve

private def divisors : List ℕ := [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]
private def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
private def rows : List (ℕ × ℕ × ℕ) := [(2, 1, 24),
  (3, 1, 23),
  (5, 1, 22),
  (7, 1, 22),
  (11, 1476, 21),
  (13, 2532, 21),
  (17, 23784, 21),
  (19, 324876, 20),
  (23, 8047776, 20),
  (29, 332472978, 20),
  (31, 303843250, 20),
  (37, 94858384922, 19),
  (41, 212644923158, 19),
  (43, 27319341348, 19),
  (47, 90247140182, 19),
  (53, 3413496327049228, 19),
  (59, 2570761507274776, 19),
  (61, 360680031985947152, 19),
  (67, 83304496296739733924, 19),
  (71, 162130690443645048, 19),
  (73, 37075393825187824154, 18),
  (79, 154144623383982767079624, 18),
  (83, 1301086153836599074398464, 18),
  (89, 2725100752812143330725668, 18),
  (97, 10524946001417334297492462152, 18),
  (101, 643728820443531052419702065408, 18),
  (103, 5724255806988798354449368090624, 18),
  (107, 9671406557762018451929618, 18),
  (109, 79267453342316576030398095620, 18),
  (113, 730327876351517386830150847504528, 18),
  (127, 183809337033094416296929328335120, 18),
  (131, 2658780510123509089674977069970307080, 18),
  (137, 45597837169941210066267004872107477401600, 18),
  (139, 11239994771387436629145642167045504237568, 18),
  (149, 5614762906471220323261028853687995990528, 17),
  (151, 1393797909328550832817879112827034954375168, 17),
  (157, 2854495427947246050848436511206830316561891488, 17),
  (163, 730934801350015179058000704721581733274144210944, 17),
  (167, 23014369066192789558316017894226553883397718016, 17),
  (173, 187438321000839001375363329809003201733230405435408, 17),
  (179, 1497310211684965173837618268493302020530497505986560, 17),
  (181, 561313726353928230083392660599576712023777384398880, 17),
  (191, 6734600258444647000407322439502030287446395135853568, 17),
  (193, 95781017065345218979729347175301562733400137154953216, 17),
  (197, 24520022920709829576972182223363594437024661163598684160, 17),
  (199, 392510427711828571991945880742089237093183791965724213760, 17),
  (211, 100433629262764568848217219013163582034897674135059990856210, 17),
  (223, 102844821004284488024367401590127813866192428834393175065894912, 17),
  (227, 196159429231547441612646772811448525317936328363089199104, 17),
  (229, 210650300675053233696776729665725844632358552629975139909571706880, 17)]
private def factors : List (List ℕ) := [[19, 43, 1087],
  [1389001],
  [13, 17, 6451],
  [29, 157, 337],
  [17, 23, 5279],
  [103, 20047],
  [29, 41, 1783],
  [2231623],
  [13, 174599],
  [193, 12553],
  [1049, 2357],
  [173, 15583],
  [73, 107, 421],
  [41, 53, 1601],
  [13, 17, 17, 23, 41],
  [3553463],
  [3578249],
  [11, 13, 109, 239],
  [11, 157, 2281],
  [19, 397, 571],
  [37, 331, 367],
  [11, 421163],
  [37, 128819],
  [17, 287557],
  [17, 89, 3343],
  [5432839],
  [23, 243851],
  [23, 245899],
  [5746217],
  [43, 146383],
  [29, 29, 7901],
  [13, 107, 4799],
  [7654271],
  [11, 704303],
  [17, 19, 107, 227],
  [53, 159779],
  [31, 277231],
  [79, 241, 463],
  [17, 61, 8537],
  [19, 127, 3697],
  [13, 79, 9013],
  [11, 19, 44851],
  [17, 89, 6311],
  [9826961],
  [1451, 7079],
  [11, 960017],
  [11040901],
  [73, 83, 1901],
  [1427, 8311],
  [11, 53, 20611],
  [67, 67, 2707],
  [13, 953053],
  [17, 17, 73, 593],
  [929, 13487],
  [17, 19, 37, 1049],
  [107, 119159],
  [2897, 4519],
  [19, 23, 157, 193],
  [3169, 4211],
  [11, 37, 79, 419],
  [11, 19, 29, 31, 73],
  [97, 142157],
  [17, 832933],
  [14301197],
  [19, 41, 19009],
  [19, 785501],
  [31, 67, 7283],
  [71, 221401],
  [29, 43, 12637],
  [17106989],
  [11, 1564309],
  [11, 1573357],
  [13, 17, 19, 59, 73],
  [19, 89, 10711],
  [13, 17, 37, 2281],
  [23, 823553]]
private def exceptions : List ℕ := factors.map List.prod

/-- Double a periodic mask, shifting by a whole number of periods each time. -/
private def tile (p seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | j+1 => let v := tile p seed j; v ||| (v <<< (2^j*p))

private lemma tile_sound {p seed : ℕ} (hs : seed < 2^p) (j i : ℕ)
    (h : (tile p seed j).testBit i = true) : seed.testBit (i % p) = true := by
  induction j generalizing i with
  | zero =>
    have hi : i < p := by
      by_contra! hn
      have hz := Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) hn))
      exact Bool.noConfusion (hz.symm.trans h)
    simpa only [tile, Nat.mod_eq_of_lt hi] using h
  | succ j ih =>
    simp only [tile, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih i h
    · have he : i = (i-2^j*p) + 2^j*p := (Nat.sub_add_cancel hle).symm
      have hmod := congrArg (· % p) he
      rw [Nat.add_mul_mod_self_right] at hmod
      rw [hmod]; exact ih _ h

private def unionMask : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (p,seed,j)::rs => tile p seed j ||| unionMask rs

private lemma hit_row {rs i} (h : (unionMask rs).testBit i = true) :
    ∃ row ∈ rs, (tile row.1 row.2.1 row.2.2).testBit i = true := by
  induction rs with
  | nil => simp [unionMask] at h
  | cons r rs ih =>
    rcases r with ⟨p,s,j⟩
    simp only [unionMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨u,hu,hit⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ hu,hit⟩

private def points : List ℕ → ℕ
  | [] => 0
  | m::ms => (1 <<< m) ||| points ms

private lemma hit_point {ms i} (h : (points ms).testBit i = true) : i ∈ ms := by
  induction ms with
  | nil => simp [points] at h
  | cons m ms ih =>
    simp only [points,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
      simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

private theorem coverage :
    ((unionMask rows ||| points exceptions) &&& ((1 <<< 19047620)-1)) =
        (1 <<< 19047620)-1 := by decide +kernel

private theorem rows_valid : ∀ r ∈ rows,
    r.1.Prime ∧ r.1 ≤ 229 ∧ r.2.1 < 2^r.1 ∧ ∀ i : Fin r.1,
      r.2.1.testBit i.val = true →
      (r.1 ≤ 7 ∧ i.val = 0) ∨ ∃ a ∈ divisors, r.1 ∣ a + (210/a)*i.val := by
  decide +kernel

private theorem divisors_valid : ∀ a ∈ divisors, a*(210/a) = 210 := by decide
private theorem primes_valid : ∀ t ∈ primes, 2 ≤ t ∧ t ≤ 229 := by decide

/-- Trial division over a balanced interval keeps the kernel stack logarithmic. -/
private def clear (p : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (p < lo*lo ∨ p % lo ≠ 0)
  | j+1, lo => decide (p < lo*lo) || (clear p j lo && clear p j (lo+2^j))

private lemma clear_sound {p : ℕ} (j lo d : ℕ) (h : clear p j lo = true)
    (hl : lo ≤ d) (hu : d < lo+2^j) (hs : d*d ≤ p) : ¬ d ∣ p := by
  have hb := (Nat.mul_le_mul hl hl).trans hs
  induction j generalizing lo with
  | zero =>
    have he : d = lo := by simp only [pow_zero] at hu; omega
    subst d
    simpa [clear,not_lt_of_ge hb,Nat.dvd_iff_mod_eq_zero] using h
  | succ j ih =>
    simp only [clear,decide_eq_false (not_lt_of_ge hb),Bool.false_or,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases hm : d < lo+2^j
    · exact ih lo h.1 hl hm hb
    · have hh : lo+2^j ≤ d := by omega
      exact ih _ h.2 hh (by omega) ((Nat.mul_le_mul hh hh).trans hs)

private theorem factor_data : ∀ l ∈ factors, ∀ p ∈ l,
    2 ≤ p ∧ p < 8192*8192 ∧ clear p 13 2 = true := by decide +kernel

private lemma factor_primes {l p} (hl : l ∈ factors) (hp : p ∈ l) : p.Prime := by
  obtain ⟨hlo,hhi,hc⟩ := factor_data l hl p hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hlo,fun d hd hs => ?_⟩
  have hsq : d*d ≤ p := Nat.le_sqrt.mp hs
  have hl : d < 8192 := by
    by_contra! hn
    have := Nat.mul_le_mul hn hn
    omega
  exact clear_sound 13 2 d hc hd (by omega) hsq

private theorem split_valid : ∀ l ∈ factors, ∀ r ∈ l,
    7 < r → r < l.prod/r →
    ∃ a ∈ divisors, ∃ t ∈ primes, t ∣ a*r + (210/a)*(l.prod/r) := by
  decide +kernel

private lemma proper {d e t r q : ℕ} (h : d*e = 210*r*q) (hr : 7 < r) (hq : r < q)
    (ht : t ≤ 229) : t < d+e := by
  have hm : 72 ≤ r*q := Nat.mul_le_mul (by omega : 8 ≤ r) (by omega : 9 ≤ q)
  have he : 15120 ≤ d*e := by rw [h,Nat.mul_assoc]; omega
  by_contra! ha
  have hb := Nat.mul_le_mul (show d+e ≤ 229 by omega) (show d+e ≤ 229 by omega)
  zify at he hb
  nlinarith [sq_nonneg ((d : ℤ) - (e : ℤ))]

private lemma mask_hit {a b n i : ℕ}
    (hc : ((a ||| b) &&& ((1 <<< n)-1)) = (1 <<< n)-1) (hi : i < n) :
    a.testBit i = true ∨ b.testBit i = true := by
  have hlo : (((1 : ℕ) <<< n)-1).testBit i = true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact hi
  have h := congrArg (fun z : ℕ => z.testBit i) hc
  simpa only [Nat.testBit_and, Nat.testBit_or, hlo, Bool.and_true, Bool.or_eq_true] using h

private lemma prime_not_dvd {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h : p < r) : ¬p ∣ r :=
  fun hd => h.ne (((Nat.dvd_prime hr).mp hd).resolve_left hp.ne_one)

end FactorPairSieve

open FactorPairSieve in
theorem OMA.solution : OMA.R_oeis_a128276_R1.H1 := by
  intro r q hr hq h7 hlt hbound
  let m := r*q
  have hm : m < 19047620 := by dsimp [m]; rw [Nat.mul_assoc] at hbound; omega
  rcases mask_hit coverage hm with hit | hit
  · obtain ⟨⟨p,seed,j⟩,hrow,hbit⟩ := hit_row hit
    obtain ⟨hpp,h229,hseed,hs⟩ := rows_valid _ hrow
    obtain hsmall | ⟨a,ha,hd⟩ := hs ⟨m%p,Nat.mod_lt _ hpp.pos⟩ (tile_sound hseed j m hbit)
    · obtain hdvd := Nat.dvd_of_mod_eq_zero hsmall.2
      rcases hpp.dvd_mul.mp (show p ∣ r*q from hdvd) with hd | hd
      · exact (prime_not_dvd hpp hr (lt_of_le_of_lt hsmall.1 h7) hd).elim
      · exact (prime_not_dvd hpp hq (lt_of_le_of_lt hsmall.1 (h7.trans hlt)) hd).elim
    · change p ∣ a + (210/a)*(m%p) at hd
      have he : a*((210/a)*m) = 210*r*q := by rw [← Nat.mul_assoc,divisors_valid a ha]; exact (Nat.mul_assoc ..).symm
      refine ⟨a,(210/a)*m,p,he,hpp.two_le,h229,proper he h7 hlt h229,?_⟩
      exact ((((Nat.mod_modEq m p).mul_left (210/a)).add_left a).dvd_iff (dvd_refl p)).mp hd
  · have hmem := hit_point hit
    have hdiv : r ∣ m := ⟨q,rfl⟩
    obtain ⟨l,hl,heq⟩ := List.mem_map.mp hmem
    have hrd : r ∣ l.prod := heq.symm ▸ hdiv
    obtain ⟨u,hu,hru⟩ := (Nat.prime_iff.mp hr).dvd_prod_iff.mp hrd
    have heur : r = u := ((Nat.dvd_prime (factor_primes hl hu)).mp hru).resolve_left hr.ne_one
    have hrf : r ∈ l := heur.symm ▸ hu
    have hquot : l.prod/r = q := by rw [heq]; exact Nat.mul_div_cancel_left q hr.pos
    obtain ⟨a,ha,t,ht,hd⟩ := split_valid l hl r hrf h7 (hquot.symm ▸ hlt)
    rw [hquot] at hd
    have he : (a*r)*((210/a)*q) = 210*r*q := by
      calc
        _ = (a*(210/a))*r*q := by ring
        _ = _ := by rw [divisors_valid a ha]
    obtain ⟨ht2,ht229⟩ := primes_valid t ht
    exact ⟨a*r,(210/a)*q,t,he,ht2,ht229,proper he h7 hlt ht229,hd⟩
