import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H4_R1

-- Credit: @para1lel

/-!
The divisors of 26325 have subset sums covering [12,10000].
For each new prime power, write a target sum in base p. Choose the units
from the original divisors and multiply the inductive representation of
the quotient by p. The units cannot overlap this scaled set. The bound
on n ensures that each new radix is small enough for the preceding interval.

The excess is at most 10000 times the product of the four large prime
powers by the geometric sum bound. Excesses 4, 6, 8 and 10 each have a
proper divisor pair. To exclude 2, deficiency of 26325·601·p forces
p ≥ 1082. Size and residues modulo 3 reduce to first powers of
601, p, q, r with p ≡ 1 mod 6. The excess equation then determines
q·r modulo 63226856·(p+1), greater than q·r itself. Each possible
residue either violates size or gives a quadratic without integer roots.
-/

namespace PrimeSixOhOne

open Finset ArithmeticFunction

private def Covers (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 12 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 48) : List ℕ :=
  [[3,9], [13], [1,13], [15], [1,15], [1,3,13],
    [3,15], [1,3,15], [5,15], [1,5,15], [9,13], [1,9,13],
    [9,15], [25], [1,25], [3,9,15], [3,25], [1,3,25],
    [5,25], [1,5,25], [1,3,13,15], [3,5,25], [9,25], [1,9,25],
    [3,5,13,15], [3,9,25], [13,25], [1,13,25], [15,25], [1,15,25],
    [1,3,13,25], [3,15,25], [1,3,15,25], [5,15,25], [1,5,15,25], [9,13,25],
    [1,9,13,25], [9,15,25], [1,9,15,25], [1,3,9,13,25], [3,9,15,25], [13,15,25],
    [1,13,15,25], [1,5,9,15,25], [3,13,15,25], [1,3,13,15,25], [5,13,15,25], [1,5,13,15,25]][i.val]!

private lemma seed_cover : Covers 26325 25 59 := by
  have check : ∀ i : Fin 48, (seed i).Nodup ∧
      (∀ d ∈ seed i, d ∣ 26325 ∧ d ≤ 25) ∧ (seed i).sum = i.val + 12 := by
    decide +kernel
  intro t hlo hhi
  let i : Fin 48 := ⟨t - 12, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]
  exact Nat.sub_add_cancel hlo

private lemma extend {m cap hi : ℕ} (h : Covers m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 11 ≤ hi) : Covers m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private lemma base_cover : Covers 26325 5265 10000 := by
  have h := extend seed_cover 45 (by decide)
  have h := extend h 81 (by decide)
  have h := extend h 135 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 405 (by decide)
  have h := extend h 675 (by decide)
  have h := extend h 1053 (by decide)
  have h := extend h 2025 (by decide)
  have h := extend h 2925 (by decide)
  have h := extend h 5265 (by decide)
  exact fun t hl hu => h t hl (le_trans hu (by decide))

private lemma scale {m cap hi p : ℕ} (h : Covers m cap hi) (hp : 0 < p)
    (hpm : ¬ p ∣ m) (hb : 12 * p + 12 ≤ hi) (e : ℕ) :
    Covers (m * p ^ e) (cap * p ^ e) (hi * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    intro t hlo hhi
    have lift {d : ℕ} (hd : d ∣ m ∧ d ≤ cap) : d ∣ m * p ^ e * p ∧ d ≤ cap * p ^ e * p :=
      ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd.1 _) _,
        (hd.2.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e))).trans
          (Nat.le_mul_of_pos_right _ hp)⟩
    by_cases hsmall : t ≤ hi
    · obtain ⟨s, hd, hs⟩ := h t hlo hsmall
      exact ⟨s, fun d hds => lift (hd d hds), hs⟩
    have hlo' : 12 ≤ (t - 12) / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hhi' : (t - 12) / p ≤ hi * p ^ e :=
      Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans (by omega)) hp
    have hr := Nat.mod_lt (t - 12) hp
    obtain ⟨s, hd, hs⟩ := h ((t - 12) % p + 12) (by omega) (by omega)
    obtain ⟨u, hu, hv⟩ := ih ((t - 12) / p) hlo' hhi'
    have hdisj : Disjoint s (u.image (· * p)) := by
      refine disjoint_left.mpr fun d hds hdu => ?_
      obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
      exact hpm (dvd_trans (dvd_mul_left _ _) (hd _ hds).1)
    refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
    · intro d hds
      rcases mem_union.mp hds with hm | hm
      · exact lift (hd d hm)
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
      exact ⟨Nat.mul_dvd_mul_right (hu a ha).1 p, Nat.mul_le_mul_right p (hu a ha).2⟩
    · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
        ← sum_mul, hv, hs, mul_comm]
      have := Nat.mod_add_div (t - 12) p
      omega

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

private lemma sigma_base : sigma 1 26325 = 52514 := by
  have h₁ : sigma 1 (3 ^ 4) = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  have h₂ : sigma 1 (5 ^ 2) = 31 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)
  have h₃ := sigma_mul (by decide : Nat.Coprime 81 25) h₁ h₂
  have h₄ := sigma_mul (by decide : Nat.Coprime 2025 13) h₃ (sigma_prime (by decide))
  exact h₄

private lemma coprime_base {p : ℕ} (hp : p.Prime) (pl : 601 ≤ p) :
    p.Coprime 26325 := by
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 81 * 25 * 13
  simp only [hp.dvd_mul]
  intro h
  rcases h with (h | h) | h <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (pl : 601 ≤ p) (e : ℕ) :
    100 * sigma 1 (p ^ e) ≤ 101 * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p - 1)
  have coeff : 100 * p ≤ 101 * (p - 1) := by omega
  calc
    _ = 100 * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ 100 * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = 100 * p * p ^ e := by ring
    _ ≤ 101 * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma upper {a b c d A B C D : ℕ}
    (ha : 100 * A ≤ 101 * a) (hb : 100 * B ≤ 101 * b)
    (hc : 100 * C ≤ 101 * c) (hd : 100 * D ≤ 101 * d) :
    52514 * A * B * C * D ≤ 2 * (26325 * a * b * c * d) + 10000 * a * b * c * d := by
  have aux := Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)
  linarith only [aux, Nat.zero_le (a * b * c * d)]

-- For each p = 1087 + 6i, z witnesses the unique possible qr modulo b.
-- For surviving products, w separates the discriminant from adjacent squares.
private abbrev certificate (p z w : ℕ) : Prop :=
  let a := 15821325 * p
  let b := 63226856 * (p + 1)
  let s := 4 * ((a * z + 1) / b) - z - 1
  b.gcd a ≠ 1 ∨ (z < b ∧ (a * z + 1) % b = 0 ∧
    (10^21 ≤ a * z ∨ s*s < 4*z ∨
      (w*w+4*z < s*s ∧ s*s < (w+1)*(w+1)+4*z)))

private def run (p : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (z, w)::xs => decide (certificate p z w) && run (p + 6) xs

private lemma run_sound (p : ℕ) (xs : List (ℕ × ℕ)) (h : run p xs = true)
    (i : ℕ) (hi : i < xs.length) : ∃ z w, certificate (p + 6*i) z w := by
  induction xs generalizing p i with
  | nil => simp at hi
  | cons pair xs ih =>
    obtain ⟨z, w⟩ := pair
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact ⟨z, w, by simpa using h.1⟩
    | succ i =>
      rw [show p + 6 * (i + 1) = p + 6 + 6*i by omega]
      exact ih (p+6) h.2 i (by simpa using hi)

private def residues : List (ℕ × ℕ) :=
  [(45416867333,0), (15153943199,0), (0,0), (2546444667,0), (0,0), (0,0),
   (27479392585,869143), (0,0), (34002878325,1423934), (0,0), (0,0), (51295766139,2888656),
   (0,0), (46924833047,3063189), (34182758937,2375223), (0,0), (0,0), (0,0),
   (0,0), (0,0), (73353712349,0), (54156777351,0), (0,0), (0,0),
   (71310113109,0), (63092713791,0), (0,0), (0,0), (1698488909,200145), (34225513367,4476097),
   (0,0), (0,0), (0,0), (50199347519,0), (54475474481,0), (73930649819,0),
   (15972257661,2491244), (0,0), (29243674793,4777102), (6176013587,1020754), (75278055733,0), (0,0),
   (0,0), (54552957707,0), (0,0), (83996369335,0), (86135369049,0), (0,0),
   (0,0), (46367104831,0), (84646016913,0), (0,0), (0,0), (80165964279,0),
   (47744547241,0), (28987687555,6324171), (28810189077,6371200), (0,0), (0,0), (0,0),
   (56469560205,0), (54429645255,0), (0,0), (84075472787,0), (7961407877,1937392), (0,0),
   (18546213809,4626255), (0,0), (89987404093,0), (81866755671,0), (0,0), (30033365827,7898426),
   (0,0), (90092821039,0), (22462572449,6080177), (83506163691,0), (76040787565,0), (0,0),
   (97307293401,0), (0,0), (48902062437,0), (0,0), (0,0), (0,0),
   (0,0), (21448654951,6384840), (0,0), (0,0), (42879693397,0), (57764756895,0),
   (36967758689,11436374), (61535782635,0), (0,0), (0,0), (91622859577,0), (8139497235,2603767),
   (0,0), (0,0), (36795900433,12031434), (71193198331,0), (0,0), (25624525623,8539512),
   (0,0), (0,0), (55546569653,0), (77342005935,0), (61365996737,0), (0,0),
   (28159221997,9787593), (0,0), (4575987737,1603873), (41874846595,0), (0,0), (3422975839,1218377),
   (0,0), (28220938155,10193636), (31454193437,11421731), (0,0), (80139021257,0), (22442464819,8273648),
   (17005455253,6299297), (0,0), (0,0), (64679985099,0), (79512988365,0), (0,0),
   (4003483993,1522291), (0,0), (0,0), (43523844879,0), (24885764689,9663648), (89384463867,0),
   (0,0), (57751563847,0), (0,0), (0,0), (0,0), (0,0),
   (75658067393,0), (90639255323,0), (10880189549,4403739), (106383472695,0), (0,0), (62380480131,0),
   (49818535909,0), (37200704127,0), (57840996529,0), (0,0), (0,0), (0,0),
   (105084166793,0), (28787843555,12154844), (0,0), (8358671679,3550979), (57423994465,0), (112161608107,0),
   (0,0), (0,0), (0,0), (53851300803,0), (56264105157,0), (0,0),
   (0,0), (0,0), (91486347453,0), (0,0), (91168378377,0), (0,0),
   (105426589749,0), (0,0), (0,0), (3866131595,1738718), (0,0), (28218326695,12794077),
   (0,0), (51521206259,0), (56298442917,0), (0,0), (2843993233,1304175), (26816074315,12368380),
   (0,0), (19981885575,9266228), (0,0), (1311807619,607621), (0,0), (101646094687,0),
   (45233508161,0), (0,0), (27973775565,13218226), (98638893687,0), (114688621561,0), (0,0),
   (0,0), (90609114031,0), (92445291665,0), (139972033419,0), (0,0), (0,0),
   (0,0), (128747440931,0), (0,0), (98381362351,0), (0,0), (81677401083,0),
   (106963796397,0), (0,0), (139030864025,0), (0,0), (53949799525,0), (115352890479,0),
   (9153524049,4555040), (65428042123,0), (0,0), (0,0), (60588383529,0), (47900569779,0),
   (93431876693,0), (0,0), (119795582945,0), (0,0), (65732435661,0), (43282007911,0),
   (0,0), (106147946451,0), (0,0), (66379211055,0), (0,0), (0,0),
   (22637882045,11695647), (61692290071,0), (7631140105,3955125), (27880143667,0), (0,0), (0,0),
   (79665066401,0), (0,0), (43220433325,0), (0,0), (94400174265,0), (0,0),
   (0,0), (158897939855,0), (0,0), (132582458315,0), (8975228893,4772338), (14849621575,7912019),
   (0,0), (0,0), (101241385109,0), (34005504479,0), (99418465089,0), (143158758891,0),
   (0,0), (54792650167,0), (0,0), (82733961699,0), (0,0), (0,0),
   (0,0), (153669451899,0), (25447473789,0), (0,0), (0,0), (154108013747,0),
   (114279916533,0), (0,0), (144114567777,0), (0,0), (0,0), (73022865479,0),
   (57985533657,0), (90443059587,0), (0,0), (166337527823,0), (141400382833,0), (0,0),
   (49567863069,0), (0,0), (0,0), (0,0), (17137233237,9640395), (40265168863,0),
   (0,0), (45235775099,0), (41422302861,0), (159994498439,0), (64480420985,0), (0,0),
   (27551042501,0), (0,0), (0,0), (0,0), (0,0), (82200326055,0),
   (51972998537,0), (90986335555,0), (0,0), (0,0), (36515292417,0), (0,0),
   (133229598125,0), (0,0), (0,0), (0,0), (0,0), (157007165247,0),
   (86031906449,0), (0,0), (39826533661,0), (10778482263,6292663), (0,0), (167364454947,0),
   (0,0), (62765472223,0), (103717104289,0), (170683617963,0), (15421705869,9078809), (0,0),
   (101070790937,0), (7645236755,4514450), (0,0), (133960344687,0), (0,0), (0,0),
   (0,0), (6690212855,3976548), (113812529161,0), (0,0), (172513360629,0), (59310334991,0),
   (0,0), (0,0), (0,0), (109221034183,0), (0,0), (177541778835,0),
   (52477792869,0), (0,0), (0,0), (187218784043,0), (116191056669,0), (101263542855,0),
   (0,0), (0,0), (24854627157,0), (0,0), (67549821441,0), (0,0),
   (58276115085,0), (172638805095,0), (39237027065,0), (0,0), (0,0), (86535640223,0),
   (164833527665,0), (38812358395,0), (0,0), (0,0), (92807126793,0), (0,0),
   (50691339829,0)]

set_option maxRecDepth 4096 in
private lemma residues_ok : run 1087 residues = true := by decide +kernel

private lemma bound_p {p q r : ℕ} (pq : p < q) (qr : q < r)
    (h : 31613428 * (p+1) * (q+1) * (r+1) = 2 * (15821325 * p * q * r) + 2) :
    p < 3248 := by
  by_contra! hl
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3248 * (p+1) ≤ 3249 * p)
    (by omega : 3248 * (q+1) ≤ 3249 * q)) (by omega : 3248 * (r+1) ≤ 3249 * r)
  linarith only [hm, h, Nat.zero_le (p*q*r)]

private lemma singular {a b z t : ℕ} (hz : z < b) (ht : t < b)
    (hdz : (a * z + 1) % b = 0) (hdt : b ∣ a * t + 1) (hc : b.gcd a = 1) : z = t := by
  have h₁ : a*z+1 ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hdz)
  have h₂ := Nat.modEq_zero_iff_dvd.mpr hdt
  have h₃ : a*z ≡ a*t [MOD b] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h₁.trans h₂.symm)
  exact (Nat.ModEq.cancel_left_of_coprime hc h₃).eq_of_lt_of_lt hz ht

private lemma no_square {q r w : ℕ} (qr : q < r)
    (h : (q+r)*(q+r) < 4*(q*r) ∨ (w*w + 4*(q*r) < (q+r)*(q+r) ∧
      (q+r)*(q+r) < (w+1)*(w+1) + 4*(q*r))) : False := by
  have eq : (q+r)*(q+r) = (r-q)*(r-q) + 4*(q*r) := by
    have := Nat.sub_add_cancel qr.le
    nlinarith [congrArg (fun a => a*a) this, congrArg (fun a => q*a) this]
  rw [eq] at h
  rcases h with h | ⟨hl, hu⟩
  · omega
  by_cases le : r-q ≤ w
  · have := Nat.mul_le_mul le le
    omega
  · have lt : w+1 ≤ r-q := by omega
    have := Nat.mul_le_mul lt lt
    omega

private lemma obstruction {p q r : ℕ} (pl : 1082 ≤ p) (pq : p < q) (qr : q < r)
    (hpm : p % 6 = 1) (hn : 15821325*p*q*r < 10^21) (hq : Odd q) (hr : Odd r)
    (h : 31613428 * (p+1) * (q+1) * (r+1) = 2 * (15821325 * p * q * r) + 2) : False := by
  have pu := bound_p pq qr h
  obtain ⟨i, hi, hpi⟩ : ∃ i : ℕ, i < 361 ∧ p = 1087 + 6*i :=
    ⟨p / 6 - 181, by omega, by omega⟩
  have len : residues.length = 361 := by decide +kernel
  obtain ⟨z,w,hw⟩ := run_sound 1087 residues residues_ok i (by omega)
  rw [← hpi] at hw
  let a := 15821325*p
  let b := 63226856*(p+1)
  have bp : 0 < b := by unfold b; positivity
  have nz : a*(q*r) < 10^21 := by simpa only [a, mul_assoc] using hn
  have bb : q*r < b := by
    by_contra! hh
    have h₁ : 15821325*1082 ≤ a := Nat.mul_le_mul_left _ pl
    have h₂ : 63226856*1083 ≤ b := Nat.mul_le_mul_left _ (by omega)
    exact (by decide : ¬15821325*1082*(63226856*1083) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul h₁ (h₂.trans hh)) nz)
  obtain ⟨u, hu⟩ := hq
  obtain ⟨v, hv⟩ := hr
  have hq₁ : q + 1 = 2 * (u + 1) := by omega
  have hr₁ : r + 1 = 2 * (v + 1) := by omega
  have hdiv : a * (q*r) + 1 = b * ((u+1)*(v+1)) := by
    rw [hq₁, hr₁] at h
    unfold a b
    linarith only [h]
  have hd : b ∣ a*(q*r)+1 := ⟨_, hdiv⟩
  have hc : b.gcd a = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b a) (q*r))).mpr
      ((Nat.gcd_dvd_left b a).trans hd)
  rcases hw with ng | ⟨hz, hdz, rest⟩
  · exact ng hc
  have hzt := singular hz bb hdz hd hc
  subst z
  have he : 4 * ((a*(q*r)+1) / b) - q*r - 1 = q+r := by
    rw [hdiv, Nat.mul_div_cancel_left _ bp]
    have hs : 4*((u+1)*(v+1)) = (q+1)*(r+1) := by rw [hq₁, hr₁]; ring
    rw [hs, show (q+1)*(r+1) = q*r+(q+r)+1 by ring]
    omega
  rcases rest with bad | rest
  · exact nz.not_ge bad
  · apply no_square (w := w) qr
    rw [← he]
    exact rest

private lemma cutoff {p n : ℕ} (hp : p.Prime) (pl : 603 ≤ p)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hdiv : 26325 * 601 * p ∣ n) (hlt : 26325 * 601 * p < n) : 1082 ≤ p := by
  have h₁ := sigma_mul (by decide : Nat.Coprime 26325 601) sigma_base
    (sigma_prime (by norm_num : Nat.Prime 601))
  have cp := (coprime_base hp (by omega)).mul_right
    ((Nat.coprime_primes hp (by norm_num : Nat.Prime 601)).mpr (by omega))
  have h₂ := sigma_mul cp.symm h₁ (sigma_prime hp)
  have h₃ := hd _ (Nat.mem_properDivisors.mpr ⟨hdiv, hlt⟩)
  unfold Nat.Deficient at h₃
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h₂
  omega

private lemma exponent_bounds {e p q r i j k : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (pl : 1082 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * 601 ^ e * p ^ i * q ^ j * r ^ k < 10 ^ 21) :
    e ≤ 2 ∧ i + j + k ≤ 4 := by
  have hb : 26325 * 601 ^ e * 1082 ^ (i + j + k) < 10 ^ 21 := by
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left pl i)) (Nat.pow_le_pow_left (by omega : 1082 ≤ q) j))
        (Nat.pow_le_pow_left (by omega : 1082 ≤ r) k)) hn
  have eu : e ≤ 2 := by
    by_contra! h
    exact (by decide : ¬26325 * 601 ^ 3 * 1082 ^ 3 < 10 ^ 21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
        (Nat.pow_le_pow_right (by decide) (by omega))) hb)
  have tu : i + j + k ≤ 4 := by
    by_contra! h
    exact (by decide : ¬26325 * 601 ^ 1 * 1082 ^ 5 < 10 ^ 21) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) h)) hb)
  omega

private lemma residue_prime {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    (p + 1) % 3 = 0 ∨ (p + 1) % 3 = 2 := by
  have : ¬3 ∣ p := by rw [Nat.dvd_prime hp]; omega
  omega

private lemma square_mod {p : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ 2) % 3 = 0 ∨ sigma 1 (p ^ 2) % 3 = 1 := by
  have hs : sigma 1 (p ^ 2) = 1 + p + p*p := by
    rw [sigma_one_apply_prime_pow hp]
    simp [sum_range_succ, pow_two]
  rw [hs, Nat.add_mod, Nat.mul_mod, Nat.add_mod 1 p]
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> decide

private lemma repeated_mod {x y z : ℕ} (hx : x % 3 = 0 ∨ x % 3 = 1)
    (hy : y % 3 = 0 ∨ y % 3 = 2) (hz : z % 3 = 0 ∨ z % 3 = 2) :
    31613428 * x * y * z % 3 ≠ 2 := by
  rw [Nat.mul_mod, Nat.mul_mod _ y, Nat.mul_mod _ x]
  rcases hx with h₁ | h₁ <;> rcases hy with h₂ | h₂ <;> rcases hz with h₃ | h₃ <;>
    rw [h₁, h₂, h₃] <;> decide

private lemma no_two {e p q r i j k : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 1082 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * 601 ^ e * p ^ i * q ^ j * r ^ k < 10^21) :
    52514 * sigma 1 (601 ^ e) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) ≠
      2 * (26325 * 601 ^ e * p ^ i * q ^ j * r ^ k) + 2 := by
  intro h
  obtain ⟨eu, iu⟩ := exponent_bounds he hi hj hk pl pq qr hn
  have three : 3 ∣ 2 * (26325 * 601 ^ e * p ^ i * q ^ j * r ^ k) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
  have hm : 52514 * sigma 1 (601 ^ e) * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) % 3 = 2 := by
    rw [h]; omega
  have ht : Nat.Prime 601 := by norm_num
  rcases (by omega : e = 2 ∨ e = 1) with rfl | rfl
  · have hs : sigma 1 (601 ^ 2) = 361803 :=
      (sigma_one_apply_prime_pow (i := 2) ht).trans (by decide)
    rw [hs] at hm
    have hd : 3 ∣ 52514 * 361803 * sigma 1 (p ^ i) * sigma 1 (q ^ j) * sigma 1 (r ^ k) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    omega
  rw [pow_one, sigma_prime ht] at hm h
  have rsp := residue_prime hp (by omega)
  have rsq := residue_prime hq (by omega)
  have rsr := residue_prime hr (by omega)
  have cases : i = 1 ∧ j = 1 ∧ k = 1 ∨ i = 2 ∧ j = 1 ∧ k = 1 ∨
      i = 1 ∧ j = 2 ∧ k = 1 ∨ i = 1 ∧ j = 1 ∧ k = 2 := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simp only [pow_one, sigma_prime hp, sigma_prime hq, sigma_prime hr] at hm h hn
    change 31613428 * (p+1) * (q+1) * (r+1) % 3 = 2 at hm
    have pm : p % 6 = 1 := by
      obtain ⟨u,hu⟩ := op
      rcases rsp with rsp | rsp
      · have hd : 3 ∣ 31613428 * (p+1) * (q+1) * (r+1) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (Nat.dvd_of_mod_eq_zero rsp) _) _) _
        omega
      · omega
    exact obstruction pl pq qr pm hn oq or' h
  · rw [pow_one, pow_one, sigma_prime hq, sigma_prime hr] at hm
    exact repeated_mod (square_mod hp) rsq rsr hm
  · rw [pow_one, pow_one, sigma_prime hp, sigma_prime hr, mul_right_comm _ (p+1)] at hm
    exact repeated_mod (square_mod hq) rsp rsr hm
  · rw [pow_one, pow_one, sigma_prime hp, sigma_prime hq,
      mul_right_comm _ (q+1), mul_right_comm _ (p+1)] at hm
    exact repeated_mod (square_mod hr) rsp rsq hm

private lemma contradict_weird {a b c d A B C D : ℕ}
    (ha : 100 * A ≤ 101 * a) (hb : 100 * B ≤ 101 * b)
    (hc : 100 * C ≤ 101 * c) (hd : 100 * D ≤ 101 * d)
    (hne : 52514 * A * B * C * D ≠ 2 * (26325 * a * b * c * d) + 2)
    (hpos : 0 < a * b * c * d)
    (hcover : Covers (26325 * a * b * c * d) (5265 * a * b * c * d) (10000 * a * b * c * d))
    (hsig : sigma 1 (26325 * a * b * c * d) = 52514 * A * B * C * D)
    (hw : (26325 * a * b * c * d).Weird) : False := by
  have hlu : 5265 * a * b * c * d < 26325 * a * b * c * d := by
    simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right (by decide : 5265 < 26325) hpos
  have ha' : 26325 * a * b * c * d < ∑ x ∈ (26325 * a * b * c * d).properDivisors, x := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t : ℕ, 0 < t ∧
      52514 * A * B * C * D = 2 * (26325 * a * b * c * d) + t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
    exact ⟨52514 * A * B * C * D - 2 * (26325 * a * b * c * d), by omega, by omega⟩
  have tu : t ≤ 10000 * a * b * c * d := by
    have := upper ha hb hc hd
    omega
  by_cases hl : 12 ≤ t
  · obtain ⟨s, hdiv, hs⟩ := hcover t hl tu
    apply represented_excess hw (hsig.trans he) _ hs
    intro x hx
    exact Nat.mem_properDivisors.mpr ⟨(hdiv x hx).1, (hdiv x hx).2.trans_lt hlu⟩
  have even : 2 ∣ 52514 * A * B * C * D :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _) _
  have rep : ∃ x y : ℕ, x < y ∧ x ∣ 26325 ∧ y ∣ 26325 ∧ y ≤ 9 ∧ x + y = t := by
    have : t = 4 ∨ t = 6 ∨ t = 8 ∨ t = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨1, 3, by decide⟩
    · exact ⟨1, 5, by decide⟩
    · exact ⟨3, 5, by decide⟩
    · exact ⟨1, 9, by decide⟩
  obtain ⟨x, y, xy, hx, hy, yl, hsum⟩ := rep
  have hlarge : 9 < 26325 * a * b * c * d := by
    have := Nat.le_mul_of_pos_right 26325 hpos
    simp only [← mul_assoc] at this
    omega
  have proper (z : ℕ) (h : z ∣ 26325) (hl : z ≤ 9) :
      z ∈ (26325 * a * b * c * d).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨?_, hl.trans_lt hlarge⟩
    simpa only [mul_assoc] using dvd_mul_of_dvd_left h (a*b*c*d)
  apply represented_excess hw (hsig.trans he) (s := {x, y})
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact proper _ hx (by omega)
    · exact proper _ hy yl
  · simpa only [sum_insert (show x ∉ ({y} : Finset ℕ) by simpa using xy.ne), sum_singleton]
      using hsum

private lemma size_bounds {a b c d p q r : ℕ}
    (ha : 601 ≤ a) (hb : p ≤ b) (hc : q ≤ c) (hd : r ≤ d)
    (pl : 603 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * a * b * c * d < 10 ^ 21) :
    q < 410000 ∧ r < 400000000 := by
  have lower {w x y z : ℕ} (hw : w ≤ a) (hx : x ≤ b) (hy : y ≤ c) (hz : z ≤ d) :
      26325 * w * x * y * z < 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26325 hw) hx) hy) hz) hn
  have mb : 603 ≤ b := pl.trans hb
  have mc : 603 ≤ c := (pl.trans pq.le).trans hc
  have md : 603 ≤ d := ((pl.trans pq.le).trans qr.le).trans hd
  constructor
  · by_contra! h
    exact (by decide : ¬ 26325 * 601 * 603 * 410000 * 410000 < 10 ^ 21)
      (lower ha mb (h.trans hc) ((h.trans qr.le).trans hd))
  · by_contra! h
    exact (by decide : ¬ 26325 * 601 * 603 * 603 * 400000000 < 10 ^ 21)
      (lower ha mb mc (h.trans hd))

private lemma radix_bounds {a b c p q r : ℕ}
    (ha : 601 ≤ a) (hb : 603 ≤ b) (hc : 603 ≤ c)
    (pq : p < q) (qh : q < 410000) (rh : r < 400000000) :
    12 * p + 12 ≤ 10000 * a ∧ 12 * q + 12 ≤ 10000 * a * b ∧
      12 * r + 12 ≤ 10000 * a * b * c := by
  have hb' := Nat.mul_le_mul (Nat.mul_le_mul_left 10000 ha) hb
  have hc' := Nat.mul_le_mul hb' hc
  omega

private lemma exclude {e i j k p q r : ℕ}
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 603 ≤ p) (pq : p < q) (qr : q < r)
    (hn : 26325 * 601 ^ e * p ^ i * q ^ j * r ^ k < 10 ^ 21)
    (hw : (26325 * 601 ^ e * p ^ i * q ^ j * r ^ k).Weird)
    (hd : ∀ d ∈ (26325 * 601 ^ e * p ^ i * q ^ j * r ^ k).properDivisors, d.Deficient) : False := by
  have hb : Nat.Prime 601 := by norm_num
  have ha := Nat.le_self_pow (by omega : e ≠ 0) 601
  have pi' := Nat.le_self_pow hi.ne' p
  have qj := Nat.le_self_pow hj.ne' q
  have rk := Nat.le_self_pow hk.ne' r
  have pp : 1082 ≤ p := by
    apply cutoff hp pl hd
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul_left _ (dvd_pow_self 601 (by omega : e ≠ 0)))
          (dvd_pow_self p hi.ne')) _) _
    · have hp₀ : 0 < p := hp.pos
      have hq₀ : 0 < q := hq.pos
      have hr₀ : 0 < r := hr.pos
      have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 26325 ha) pi'
      have h₂ : 1 < q ^ j * r ^ k := lt_of_lt_of_le (by omega : 1 < q ^ j)
        (Nat.le_mul_of_pos_right _ (by positivity))
      rw [mul_assoc _ (q ^ j) _]
      exact h₁.trans_lt (lt_mul_of_one_lt_right (by positivity) h₂)
  obtain ⟨qh, rh⟩ := size_bounds ha pi' qj rk pl pq qr hn
  obtain ⟨bp, bq, br⟩ := radix_bounds ha (pl.trans pi') ((pl.trans pq.le).trans qj) pq qh rh
  have pb : 601 < p := by omega
  have qb := pb.trans pq
  have rb := qb.trans qr
  have cb := coprime_base hb le_rfl
  have cp := (coprime_base hp pb.le).mul_right (((Nat.coprime_primes hp hb).mpr pb.ne').pow_right e)
  have cq := ((coprime_base hq qb.le).mul_right (((Nat.coprime_primes hq hb).mpr qb.ne').pow_right e)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((coprime_base hr rb.le).mul_right (((Nat.coprime_primes hr hb).mpr rb.ne').pow_right e)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
      (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cov₁ := scale base_cover hb.pos (hb.coprime_iff_not_dvd.mp cb) (by decide) e
  have cov₂ := scale cov₁ hp.pos (hp.coprime_iff_not_dvd.mp cp) bp i
  have cov₃ := scale cov₂ hq.pos (hq.coprime_iff_not_dvd.mp cq) bq j
  have cov₄ := scale cov₃ hr.pos (hr.coprime_iff_not_dvd.mp cr) br k
  have sig₁ := sigma_mul (cb.pow_left e).symm sigma_base rfl
  have sig₂ := sigma_mul (cp.pow_left i).symm sig₁ rfl
  have sig₃ := sigma_mul (cq.pow_left j).symm sig₂ rfl
  have sig₄ := sigma_mul (cr.pow_left k).symm sig₃ rfl
  exact contradict_weird (upper_one hb le_rfl e) (upper_one hp pb.le i)
    (upper_one hq qb.le j) (upper_one hr rb.le k) (no_two he hi hj hk hp hq hr op oq or' pp pq qr hn)
    (by have := hp.pos; have := hq.pos; have := hr.pos; positivity) cov₄ sig₄ hw

end PrimeSixOhOne

open PrimeSixOhOne

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H4_R1.H1 := by
  intro xs ys h _
  obtain ⟨slot, hy, hl⟩ := h
  obtain ⟨⟨p, i⟩, ⟨q, j⟩, ⟨r, k⟩, rfl⟩ := List.length_eq_three.mp hl
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨pl, _, hp, op, hi, pq, _, hq, oq, hj, qr, _, hr, or', hk, _⟩ := hy
  obtain ⟨⟨a, u⟩, xs, ha, s₁, rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨b, v⟩, xs, hb, s₂, rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨c, w⟩, xs, hc, s₃, rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨d, e⟩, xs, hd, s₄, rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  have hx := List.forall₂_nil_left_iff.mp s₄
  obtain rfl := hx
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = b := hb.2.1
  obtain rfl : 13 = c := hc.2.1
  obtain rfl : 601 = d := hd.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  obtain rfl : 2 = v := hb.2.2.2 rfl
  obtain rfl : 1 = w := hc.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = 26325 * 601 ^ e * p ^ i * q ^ j * r ^ k := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hd.2.2.1 hi hj hk hp hq hr op oq or' pl (by omega) (by omega) hn hw hdef

