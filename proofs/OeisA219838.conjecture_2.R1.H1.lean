import OMAReductions.R_OeisA219838_conjecture_2_R1
import Mathlib

namespace A219838H1

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (b % m)) % m

lemma powModAux_eq : ∀ fuel b e m : ℕ, e < 2 ^ fuel → powModAux fuel b e m = b ^ e % m
  | 0, b, e, m, h => by
    have he : e = 0 := by omega
    subst he; simp [powModAux]
  | fuel + 1, b, e, m, h => by
    simp only [powModAux]
    split_ifs with he hpar
    · subst he; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h; omega
      rw [powModAux_eq fuel b (e / 2) m hlt]
      have he2 : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he2, pow_add]
      rw [← Nat.mul_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at h; omega
      rw [powModAux_eq fuel b (e / 2) m hlt]
      have he2 : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he2, pow_succ, pow_add]
      rw [Nat.mul_mod ((b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m),
        Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod (b ^ (e / 2)),
        Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2) % m), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod_mod]

lemma pocklington_prime {p g F fuel : ℕ} (hp2 : 2 ≤ p) (hpfuel : p < 2 ^ fuel)
    (hF : F ∣ p - 1) (hF2 : p < F * F)
    (hfermat : powModAux fuel g (p - 1) p = 1)
    (factors : List (ℕ × ℕ))
    (hprod : (factors.map fun qe => qe.1 ^ qe.2).prod = F)
    (hprimes : ∀ qe ∈ factors, qe.1.Prime)
    (hpair : factors.Pairwise fun a b => Nat.Coprime a.1 b.1)
    (hgcd : ∀ qe ∈ factors, 1 ≤ powModAux fuel g ((p - 1) / qe.1) p ∧
      Nat.gcd (powModAux fuel g ((p - 1) / qe.1) p - 1) p = 1) :
    p.Prime := by
  by_contra hnot
  set r := p.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrdvd : r ∣ p := Nat.minFac_dvd p
  have hrsq : r * r ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnot
    simpa [sq] using this
  have : Fact r.Prime := ⟨hrp⟩
  let a : ZMod r := (g : ZMod r)
  have hpow1 : a ^ (p - 1) = 1 := by
    have h1 : g ^ (p - 1) % p = 1 := by
      rw [← powModAux_eq fuel g (p - 1) p (by omega), hfermat]
    have h2 : g ^ (p - 1) ≡ 1 [MOD p] := by
      rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)]
    have h3 : g ^ (p - 1) ≡ 1 [MOD r] := h2.of_dvd hrdvd
    have h4 : ((g ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h3
    simpa [a] using h4
  have hord_dvd_pm1 : orderOf a ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow1
  have hane : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow (by omega : p - 1 ≠ 0)] at hpow1
    exact zero_ne_one hpow1
  have hord_dvd_rm1 : orderOf a ∣ r - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hane
  have hqe_dvd : ∀ qe ∈ factors, qe.1 ^ qe.2 ∣ orderOf a := by
    intro qe hqe
    have hqp : qe.1.Prime := hprimes qe hqe
    have hqe_F : qe.1 ^ qe.2 ∣ F := by
      rw [← hprod]
      exact List.dvd_prod (List.mem_map.mpr ⟨qe, hqe, rfl⟩)
    have hqe_pm1 : qe.1 ^ qe.2 ∣ p - 1 := dvd_trans hqe_F hF
    by_contra hndvd
    rcases hord_dvd_pm1 with ⟨t, ht⟩
    have hqt : qe.1 ∣ t := by
      have : Fact qe.1.Prime := ⟨hqp⟩
      have hord_pos : 0 < orderOf a := by
        rcases Nat.eq_zero_or_pos (orderOf a) with h0 | hpos
        · rw [h0, zero_mul] at ht; omega
        · exact hpos
      have ht_pos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · simp at ht; omega
        · exact hpos
      have hv_le : qe.2 ≤ padicValNat qe.1 (p - 1) :=
        (padicValNat_dvd_iff_le (by omega)).mp hqe_pm1
      have hv_lt : padicValNat qe.1 (orderOf a) < qe.2 := by
        by_contra hge
        push Not at hge
        exact hndvd ((padicValNat_dvd_iff_le hord_pos.ne').mpr hge)
      have hv_add : padicValNat qe.1 (p - 1) =
          padicValNat qe.1 (orderOf a) + padicValNat qe.1 t := by
        rw [ht, padicValNat.mul hord_pos.ne' ht_pos.ne']
      have hv_t : 1 ≤ padicValNat qe.1 t := by omega
      have hpow1_dvd : qe.1 ^ 1 ∣ t := (padicValNat_dvd_iff_le ht_pos.ne').mpr hv_t
      simpa using hpow1_dvd
    rcases hqt with ⟨t', rfl⟩
    have hdvd_quot : orderOf a ∣ (p - 1) / qe.1 := by
      refine ⟨t', ?_⟩
      have heq : p - 1 = qe.1 * (orderOf a * t') := by rw [ht]; ring
      rw [heq, Nat.mul_div_cancel_left _ hqp.pos]
    have haq : a ^ ((p - 1) / qe.1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd_quot
    have hpm := hgcd qe hqe
    set v := powModAux fuel g ((p - 1) / qe.1) p
    have hq_lt : (p - 1) / qe.1 < 2 ^ fuel :=
      lt_of_le_of_lt (Nat.div_le_self (p - 1) qe.1) (by omega)
    have hv_eq : v = g ^ ((p - 1) / qe.1) % p := powModAux_eq fuel g ((p - 1) / qe.1) p hq_lt
    have hv_mod : g ^ ((p - 1) / qe.1) ≡ v [MOD r] := by
      have : g ^ ((p - 1) / qe.1) ≡ v [MOD p] := by
        rw [Nat.ModEq, hv_eq, Nat.mod_mod]
      exact this.of_dvd hrdvd
    have hv_zmod : (v : ZMod r) = 1 := by
      have hcast : ((g ^ ((p - 1) / qe.1) : ℕ) : ZMod r) = (v : ZMod r) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv_mod
      rw [← hcast]
      simpa [a] using haq
    have hrdvd_v1 : r ∣ v - 1 := by
      have h1 : ((v - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub hpm.1, hv_zmod, Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff (v - 1) r).mp h1
    have hrdvd_gcd : r ∣ Nat.gcd (v - 1) p := Nat.dvd_gcd hrdvd_v1 hrdvd
    rw [hpm.2] at hrdvd_gcd
    exact hrp.not_dvd_one hrdvd_gcd
  have hF_dvd_ord : F ∣ orderOf a := by
    rw [← hprod]
    clear hprod hF hF2 hfermat hpow1 hord_dvd_pm1 hord_dvd_rm1 hane hgcd hpfuel
    induction factors with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [List.pairwise_cons] at hpair
      have hcop : Nat.Coprime (hd.1 ^ hd.2) ((tl.map fun qe => qe.1 ^ qe.2).prod) := by
        refine Nat.Coprime.pow_left hd.2 ?_
        have hall : ∀ y ∈ tl.map (fun qe => qe.1 ^ qe.2), Nat.Coprime hd.1 y := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨qe, hqe, rfl⟩
          exact (hpair.1 qe hqe).pow_right qe.2
        clear ih hpair hqe_dvd hprimes
        generalize tl.map (fun qe => qe.1 ^ qe.2) = L at hall ⊢
        induction L with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.prod_cons]
          exact Nat.Coprime.mul_right (hall x (by simp))
            (ihx fun y hy => hall y (by simp [hy]))
      exact hcop.mul_dvd_of_dvd_of_dvd (hqe_dvd hd (by simp))
        (ih (fun qe h => hprimes qe (by simp [h])) hpair.2 (fun qe h => hqe_dvd qe (by simp [h])))
  have hF_le : F ≤ r - 1 := Nat.le_of_dvd (by have := hrp.two_le; omega) (dvd_trans hF_dvd_ord hord_dvd_rm1)
  have hFr : F < r := by have := hrp.two_le; omega
  have hF2_le : F * F < r * r := Nat.mul_lt_mul'' hFr hFr
  omega


theorem prime_of_gcd_fact {q B : ℕ} (h2 : 2 ≤ q) (hlt : q < (B + 1) * (B + 1))
    (hg : Nat.gcd q B.factorial = 1) : q.Prime := by
  by_contra hnp
  have hr := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hrB : q.minFac ≤ B := by
    by_contra h
    push Not at h
    have : (B + 1) * (B + 1) ≤ q.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul h h
    omega
  have h1 : q.minFac ∣ Nat.gcd q B.factorial :=
    Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hr.pos hrB)
  rw [hg] at h1
  exact hr.one_lt.ne' (Nat.dvd_one.mp h1)

def isSP (q : ℕ) : Bool :=
  q == 2 || q == 3 || q == 5 || q == 7 ||
  (2 ≤ q && q < 64 && Nat.gcd q (Nat.factorial 7) == 1) ||
  (2 ≤ q && q < 2809 && Nat.gcd q (Nat.factorial 52) == 1) ||
  (2 ≤ q && q < 6255001 && Nat.gcd q (Nat.factorial 2500) == 1)

theorem isSP_sound {q : ℕ} (h : isSP q = true) : q.Prime := by
  simp only [isSP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((((((rfl | rfl) | rfl) | rfl) | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨h2, h3⟩, h4⟩)
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_five
  · norm_num
  · exact prime_of_gcd_fact (B := 7) h2 (by omega) h4
  · exact prime_of_gcd_fact (B := 52) h2 (by omega) h4
  · exact prime_of_gcd_fact (B := 2500) h2 (by omega) h4

def Fof (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun qe => qe.1 ^ qe.2).prod

def pockCheck (p g : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  2 ≤ p && p < 2 ^ 64 && (p - 1) % Fof fs == 0 && p < Fof fs * Fof fs &&
  powModAux 64 g (p - 1) p == 1 && fs.all (fun qe => isSP qe.1) &&
  decide (fs.Pairwise fun a b => Nat.Coprime a.1 b.1) &&
  fs.all (fun qe => 1 ≤ powModAux 64 g ((p - 1) / qe.1) p &&
    Nat.gcd (powModAux 64 g ((p - 1) / qe.1) p - 1) p == 1)

theorem pockCheck_sound {p g : ℕ} {fs : List (ℕ × ℕ)} (h : pockCheck p g fs = true) :
    p.Prime := by
  simp only [pockCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h2, hfuel⟩, hdiv⟩, hsq⟩, hferm⟩, hsp⟩, hpw⟩, hg⟩ := h
  exact pocklington_prime h2 hfuel (Nat.dvd_of_mod_eq_zero hdiv) hsq hferm fs rfl
    (fun qe hq => isSP_sound (hsp qe hq)) hpw hg

abbrev Entry := ℕ × ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ)

def checkEntry (n : ℕ) (e : Entry) : Bool :=
  0 < e.1 && e.1 < n &&
  pockCheck ((e.1 * (n - e.1)) ^ 2 + e.1 * (n - e.1) - 1) e.2.2.2.1 e.2.2.2.2 &&
  pockCheck ((e.1 * (n - e.1)) ^ 2 + e.1 * (n - e.1) + 1) e.2.1 e.2.2.1

def Good (n : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
  Nat.Prime ((x * y) ^ 2 + x * y - 1) ∧ Nat.Prime ((x * y) ^ 2 + x * y + 1)

theorem checkEntry_sound {n : ℕ} {e : Entry} (h : checkEntry n e = true) : Good n := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, ha⟩, hb⟩ := h
  exact ⟨e.1, n - e.1, h0, by omega, by omega, pockCheck_sound ha, pockCheck_sound hb⟩

def checkAll : ℕ → List Entry → Bool
  | _, [] => true
  | n, e :: es => checkEntry n e && checkAll (n + 1) es

theorem checkAll_sound : ∀ (es : List Entry) (n : ℕ), checkAll n es = true →
    ∀ i < es.length, Good (n + i)
  | [], _, _, i, hi => by simp at hi
  | e :: es, n, h, i, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    cases i with
    | zero => exact checkEntry_sound h.1
    | succ i =>
      have := checkAll_sound es (n + 1) h.2 i (by simpa using hi)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this


def mlt : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, d, n => if n % d = 0 then mlt f d (n / d) + 1 else 0

def fct : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | f + 1, d, n =>
    if n < d * d then (if 1 < n then [(n, 1)] else [])
    else if n % d = 0 then (d, mlt 23 d n) :: fct f (d + 1 + d % 2) (n / d ^ mlt 23 d n)
    else fct f (d + 1 + d % 2) n

def ent (n c : ℕ) : Entry :=
  (c % 10000, c / 1000000 + 2, fct 1300 2 (c % 10000 * (n - c % 10000) + 1), c / 10000 % 100 + 2,
    fct 1300 2 (c % 10000 * (n - c % 10000) + 2))

def mkE : ℕ → List ℕ → List Entry
  | _, [] => []
  | n, c :: cs => ent n c :: mkE (n + 1) cs

def C0 : List Entry := mkE 1158 [50020, 196, 254, 75, 50016, 140, 74, 7, 15, 202, 40354, 14, 57, 18, 27, 84, 255, 75, 26, 451, 5, 172, 94, 150, 15, 499, 390, 22, 90346, 546, 54, 22, 363, 61, 3000411, 563, 585, 444, 77, 92, 55, 10294, 122, 3, 17, 284, 39, 47, 435, 301, 554, 70, 49, 498, 50216, 10154, 63, 196, 510, 86, 105, 10078, 15, 76, 1000417, 419, 226, 6, 89, 2, 50004, 119, 90434, 10030, 50480, 43, 165, 17, 231, 10066, 15, 58, 402, 110, 90070, 49, 33, 175, 583, 261, 434, 4, 29, 49, 82, 380, 435, 82, 626, 67, 13, 26, 6, 1, 1000005, 74, 110396, 21, 50040, 436, 393, 604, 50004, 29, 82, 10379, 170198, 1, 463, 41, 435, 124, 2, 11, 481, 9, 602, 60, 479, 532, 10, 68, 90196, 28, 431, 14, 39, 266, 54, 10007, 45, 15, 50300, 14, 50016, 114, 338, 28, 210126, 10005, 78, 76, 51, 36, 550, 563, 90558, 7, 2, 86, 90280, 18, 5000015, 13, 377, 23, 66, 12, 87, 66, 54, 587, 57, 65, 30, 508, 210578, 28, 58, 21, 50654, 4, 38, 84, 535, 323, 502, 27, 29, 25, 45, 572, 663, 60, 506, 428, 21, 50003, 93, 6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0 : checkAll 1158 C0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l0 : C0.length = 200 := by decide +kernel

def C1 : List Entry := mkE 1358 [15, 43, 546, 27, 1000085, 105, 347, 1, 351, 2, 3010039, 91, 90002, 36, 30241, 353, 110102, 52, 518, 341, 25, 66, 21, 1, 50620, 4, 646, 92, 621, 7, 65, 94, 50204, 612, 50376, 213, 393, 23, 69, 71, 50118, 13, 78, 259, 4000235, 458, 273, 481, 243, 10, 90160, 36, 90014, 50003, 90, 55, 19, 27, 2, 406, 50414, 401, 477, 540, 5000001, 28, 462, 109, 409, 71, 63, 9, 210018, 3, 22, 84, 50018, 42, 135, 420, 50508, 371, 98, 28, 45, 498, 7, 62, 315, 301, 414, 6, 181, 2, 66, 49, 90098, 308, 178, 10015, 90070, 276, 239, 492, 50166, 50, 70, 21, 305, 295, 3, 105, 135, 28, 27000345, 4, 133, 257, 58, 396, 50464, 109, 46, 11, 150052, 330, 3, 22, 123, 90336, 178, 222, 333, 9, 355, 14, 459, 10001, 654, 35, 90010, 407, 2, 150, 15, 83, 46, 467, 30009, 10117, 378, 17, 75, 10006, 22, 3, 9, 63, 213, 87, 50058, 12, 50, 5, 181, 50003, 250, 268, 143, 10, 414, 10567, 21, 244, 6, 55, 51, 12, 38, 10130, 90584, 34, 18, 12, 747, 658, 40746, 542, 261, 161, 603, 1, 90048, 98, 486, 78, 405, 55, 18, 6]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1 : checkAll 1358 C1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l1 : C1.length = 200 := by decide +kernel

def C2 : List Entry := mkE 1558 [255, 107, 30, 78, 257, 68, 699, 14, 483, 10001, 50080, 3, 361, 20, 567, 313, 75, 29, 234, 5, 273, 1000217, 26, 49, 351, 83, 82, 277, 365, 2, 505, 23, 87, 42, 66, 10074, 90210, 92, 62, 105, 383, 339, 330, 10402, 50002, 4, 42, 700, 391, 276, 98, 12, 50054, 255, 751, 150504, 90644, 19, 6, 12, 50460, 33, 38, 87, 111, 19, 126, 99, 261, 10, 659, 23, 90028, 12, 6, 93, 437, 570, 570, 10015, 50144, 85, 546, 574, 297, 10038, 18, 7, 35, 91, 5000055, 11, 93, 562, 150, 174, 150490, 11, 746, 91, 50494, 20, 1, 369, 27, 3, 8000173, 5, 609, 71, 554, 433, 339, 2, 366, 78, 90806, 7, 41, 710, 159, 11, 42, 22, 65, 39, 3, 68, 50716, 772, 50524, 36, 321, 50003, 626, 50040, 275, 13, 298, 11, 50010, 817, 50, 28, 471, 90159, 322, 21, 737, 12, 63, 71, 399, 202, 5000045, 5, 525, 89, 10, 135, 170024, 74, 3000117, 68, 477, 370, 93, 87, 90004, 12, 658, 373, 629, 2, 7, 40140, 110002, 82, 342, 36, 90424, 63, 99, 126, 50660, 804, 262, 203, 90332, 1, 54, 41, 151, 308, 662, 475, 269, 108, 69, 156]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2 : checkAll 1558 C2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l2 : C2.length = 200 := by decide +kernel

def C3 : List Entry := mkE 1758 [159, 21, 846, 52, 90810, 218, 657, 862, 627, 11, 610, 147, 369, 50003, 345, 10179, 727, 10017, 266, 421, 149, 90112, 93, 10179, 15, 3, 198, 77, 93, 641, 10003, 1, 479, 154, 42, 69, 110004, 28, 134, 742, 10043, 2, 282, 252, 21, 39, 49, 126, 699, 27, 614, 67, 361, 233, 405, 15, 243, 92, 50384, 36, 90460, 247, 333, 68, 567, 893, 74, 597, 90014, 1, 105, 119, 50648, 339, 510, 278, 13, 65, 15, 150, 735, 461, 286, 206, 50006, 225, 6, 217, 415, 330, 30, 21, 90012, 426, 127, 50125, 50162, 45, 726, 107, 50690, 74, 366, 25, 215, 19, 306, 116, 120064, 180, 90008, 17, 283, 107, 90476, 90049, 453, 826, 6, 50005, 543, 130, 14, 19, 50436, 450, 622, 4, 59, 10001, 678, 10047, 90714, 612, 795, 10003, 50358, 602, 250, 52, 90168, 4, 25, 273, 51, 19, 254, 83, 50022, 10237, 94, 63, 23, 131, 142, 165, 50146, 543, 689, 6, 63, 44, 70, 3, 21, 49, 21, 884, 87, 10670, 90024, 46, 817, 9, 182, 10378, 107, 34, 10, 5, 33, 127, 335, 502, 7, 10585, 2, 21, 90006, 36, 15, 84, 50022, 66, 6, 430, 9, 10005, 45, 22]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3 : checkAll 1758 C3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l3 : C3.length = 200 := by decide +kernel

def C4 : List Entry := mkE 1958 [3, 317, 50388, 555, 13000557, 18, 497, 23, 19, 75, 50180, 4, 221, 865, 6, 20, 10039, 259, 182, 262, 50078, 65, 142, 7, 50062, 68, 6, 11, 150056, 522, 14, 31, 90312, 10942, 50036, 10199, 845, 18, 58, 191, 50004, 50064, 978, 790, 50016, 113, 333, 364, 270060, 52, 40118, 59, 681, 9, 50552, 4, 87, 40057, 782, 6, 1000035, 49, 609, 33, 195, 964, 98, 11, 10109, 897, 38, 57, 50002, 981, 270, 50209, 50442, 52, 75, 887, 50094, 26, 818, 309, 150962, 60, 10, 23, 15, 21, 3000029, 28, 937, 842, 106, 60, 270038, 10001, 574, 50201, 933, 783, 581, 28, 7, 10009, 214, 355, 90008, 10750, 10, 806, 111, 10462, 50192, 69, 189, 441, 15, 121, 359, 4, 282, 29, 50482, 15, 23, 54, 123, 10006, 210, 147, 357, 2, 145, 534, 87, 36, 90476, 102, 1000003, 228, 2, 705, 975, 50263, 42, 6, 50004, 700, 35, 113, 50496, 171, 62, 763, 89, 721, 70, 342, 50008, 156, 74, 219, 897, 44, 3, 220, 255, 340, 330, 254, 50064, 487, 770, 55, 27, 3, 6, 75, 110024, 4, 31, 15, 435, 10009, 2, 69, 829, 986, 39, 9, 51, 674, 706, 50248, 741, 162, 54, 110]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4 : checkAll 1958 C4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l4 : C4.length = 200 := by decide +kernel

def C5 : List Entry := mkE 2158 [243, 42, 350, 996, 141, 119, 6, 774, 50398, 171, 674, 35, 805, 9, 646, 279, 10035, 5, 730, 45, 50388, 151, 14, 617, 31, 924, 246, 61, 113, 41, 18, 12, 123, 133, 3030171, 4, 49, 10077, 3, 36, 243, 348, 786, 20, 50050, 58, 285, 1, 1000001, 51, 350, 108, 90056, 722, 111, 150, 50512, 28, 18, 5, 229, 47, 42, 1092, 1000021, 309, 222, 10002, 50002, 282, 98, 6, 3, 27, 982, 80094, 50030, 10014, 66, 95, 1000149, 40006, 398, 54, 90096, 129, 39, 118, 50908, 930, 118, 5, 50998, 31, 47, 4, 63, 51, 46, 1001110, 105, 863, 37, 23, 50842, 588, 770, 630, 90366, 2, 14, 9, 15, 76, 51072, 878, 50688, 207, 57, 1, 110010, 707, 254, 37, 221, 553, 102, 10098, 50010, 10286, 170, 507, 117, 788, 126, 4, 891, 4, 366, 731, 50358, 90003, 15, 10146, 51, 810, 2, 99, 81, 281, 70, 6, 90008, 940, 3000161, 35, 997, 9, 9, 7, 50174, 12, 70, 59, 1017, 340, 6, 63, 999, 10521, 38, 933, 177, 2, 111, 15, 87, 50064, 318, 11, 129, 143, 369, 769, 50176, 100, 50004, 11, 177, 282, 45, 15, 90796, 2, 22, 100, 921, 76, 3, 50405]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5 : checkAll 2158 C5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l5 : C5.length = 200 := by decide +kernel

def C6 : List Entry := mkE 2358 [39, 58, 198, 5, 637, 10533, 747, 39, 11035, 1077, 690, 62, 50036, 180, 62, 759, 50016, 98, 202, 21, 50678, 34, 207, 41, 90586, 18, 90956, 30, 277, 41, 854, 876, 50006, 29, 90096, 50033, 50710, 79, 863, 262, 843, 906, 670, 22, 5, 4, 27, 959, 387, 50096, 1190, 670, 1, 50347, 826, 153, 131, 13, 50160, 966, 90378, 4, 5, 41, 90106, 20, 698, 60, 50344, 17, 189, 566, 1035, 1000018, 110360, 259, 49, 57, 693, 100, 1170984, 28, 42, 3, 285, 4, 99, 137, 10031, 60, 10, 189, 50002, 1, 1, 39, 90186, 84, 986, 10131, 145, 281, 826, 63, 287, 90, 498, 36, 369, 90, 1074, 817, 50030, 165, 86, 294, 50102, 767, 34, 222, 75, 13, 30, 27, 50036, 954, 225, 28, 90006, 525, 17000325, 413, 50090, 903, 2, 50069, 50330, 10669, 22, 10402, 50114, 39, 541, 303, 207, 271008, 38, 43, 265, 10006, 274, 822, 90018, 3, 130, 123, 50024, 58, 741, 367, 91164, 876, 146, 10583, 150572, 10389, 442, 62, 50018, 141, 50020, 28, 349, 98, 902, 33, 671, 148, 298, 10167, 210060, 12, 14, 14, 411, 44, 122, 211, 989, 55, 235, 33, 51002, 469, 5000267, 180, 513, 321, 9, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6 : checkAll 2358 C6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l6 : C6.length = 200 := by decide +kernel

def C7 : List Entry := mkE 2558 [50368, 963, 378, 5, 837, 63, 470, 7, 7, 21, 14, 84, 17, 967, 55, 833, 147, 27, 50144, 36, 150550, 641, 98, 7, 75, 20, 5000019, 29, 165, 51011, 243, 625, 159, 93, 50, 10255, 185, 591, 333, 12, 91224, 10201, 794, 259, 145, 10189, 33, 10027, 10023, 76, 90340, 531, 981, 9, 41, 4, 147, 10158, 1154, 270, 525, 2, 102, 14, 50626, 3, 182, 102, 57, 1082, 14, 1, 90054, 28, 6, 1238, 621, 132, 38, 47, 775, 36, 50, 46, 45, 665, 33, 156, 50108, 90, 134, 979, 1, 10006, 50040, 28, 50002, 10046, 5000151, 10071, 1245, 55, 5, 575, 90336, 10158, 40050, 174, 41, 271, 150, 702, 50020, 60, 2, 149, 145, 474, 357, 270805, 399, 189, 874, 10002, 90100, 39, 230, 406, 7, 492, 18, 6, 93, 196, 906, 54, 471, 301, 122, 10002, 90724, 57, 297, 6, 27, 154, 274, 3, 21, 10, 50428, 28, 247, 18, 146, 10234, 5, 170, 69, 17, 1000309, 66, 438, 964, 37, 39, 798, 79, 50186, 890, 9000283, 261, 21, 1, 11, 49, 207, 146, 638, 90001, 713, 450, 42, 10011, 150040, 10238, 218, 30, 270016, 20, 550, 817, 51374, 40377, 226, 558, 50020, 444, 14, 10627]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7 : checkAll 2558 C7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l7 : C7.length = 200 := by decide +kernel

def C8 : List Entry := mkE 2758 [99, 45, 2, 4, 1361, 314, 357, 90008, 90162, 110511, 120104, 4, 573, 242, 40710, 30, 135, 52, 798, 75, 50774, 50024, 30, 22, 150220, 40129, 250, 123, 1000119, 930, 1001230, 756, 1000011, 978, 26, 35, 69, 183, 531, 31, 3000009, 5, 514, 12, 50120, 34, 14, 33, 50492, 21, 498, 4, 77, 42, 6, 10098, 675, 538, 330, 395, 109, 10045, 154, 508, 50002, 35, 346, 294, 549, 121, 90, 1, 90658, 11, 886, 19, 5, 9, 265, 10002, 50004, 421, 6, 940, 85, 110008, 453, 697, 143, 835, 438, 10026, 10021, 25, 402, 15, 87, 389, 40046, 862, 90228, 409, 43, 444, 50662, 34, 306, 29, 49, 81, 514, 1428, 471, 892, 90016, 90105, 129, 426, 201, 865, 50024, 2, 714, 150, 5, 20, 87, 68, 91052, 301, 50, 3, 13, 98, 381, 228, 63, 381, 154, 60, 90524, 1, 9, 1175, 1000021, 293, 34, 10714, 90012, 1010, 1383, 10011, 90124, 40012, 186, 694, 25, 879, 10, 10051, 875, 396, 114, 78, 1000025, 4, 219, 4, 375, 290, 3000249, 403, 129, 34, 21, 10090, 303, 82, 50944, 11, 489, 23, 2, 126, 291, 130, 150, 149, 621, 7, 50128, 4, 55, 10038, 142, 4, 9, 49, 222, 140]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8 : checkAll 2758 C8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l8 : C8.length = 200 := by decide +kernel

def C9 : List Entry := mkE 2958 [15, 12, 1478, 12, 645, 10653, 658, 7, 151370, 1205, 3000019, 36, 1281, 4, 1425, 79, 799, 173, 110008, 61, 120690, 143, 279, 90005, 51, 898, 602, 83, 90910, 40342, 159, 39, 507, 4, 1182, 99, 90028, 12, 35, 1, 403, 42, 10, 166, 261, 50499, 3, 39, 50034, 50192, 50020, 6, 50094, 98, 670, 10003, 15, 19, 534, 10782, 121318, 562, 6, 39, 151452, 285, 34, 91, 785, 17, 90024, 972, 50022, 859, 50716, 44, 90081, 897, 3, 390, 50674, 5, 154, 11250, 21, 1378, 9, 87, 19, 10137, 18, 948, 429, 258, 6, 9, 963, 3, 962, 35, 151140, 63, 154, 39, 50006, 213, 6, 323, 50002, 162, 39, 49, 90046, 164, 50072, 11159, 293, 15, 577, 710, 90514, 75, 1530, 1500, 110046, 10174, 1443, 6, 11, 36, 538, 1307, 50550, 225, 77, 364, 135, 131, 14, 6, 90564, 31, 1, 1340, 50006, 378, 318, 3, 90052, 602, 453, 7, 35, 74, 10, 30, 50134, 897, 729, 116, 270598, 21, 342, 70, 725, 188, 901, 284, 210308, 996, 50120, 251, 153, 95, 50412, 49, 90012, 12, 50040, 21, 90214, 73, 15, 41, 51516, 50, 82, 21, 91106, 40046, 579, 1190, 50138, 28, 746, 14, 721, 132, 50012, 10307]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9 : checkAll 2958 C9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l9 : C9.length = 200 := by decide +kernel

def C10 : List Entry := mkE 3158 [110008, 44, 46, 318, 117, 345, 618, 28, 63, 10206, 1114, 349, 705, 1, 495, 113, 375, 1036, 90548, 141, 91560, 10005, 9, 10067, 371, 19, 1174, 62, 57, 42, 90840, 36, 703, 26, 50, 10034, 50008, 31, 969, 1000300, 50008, 4, 2, 364, 10021, 50155, 189, 988, 90042, 692, 718, 237, 21, 12, 27, 863, 51062, 882, 6, 10402, 9, 15, 57, 393, 9000001, 3, 126, 131, 10009, 92, 30, 39, 11, 949, 91020, 924, 170070, 234, 113, 391, 120598, 5, 502, 4, 5, 10005, 6, 353, 50146, 110007, 270, 6, 205, 143, 746, 10003, 200708, 3, 126, 86, 153, 73, 251, 9, 55, 10014, 886, 907, 1000087, 12, 34, 153, 507, 99, 486, 85, 345, 258, 230, 457, 15, 34, 78, 332, 50152, 25, 1445, 100, 123, 50591, 10, 883, 741, 337, 177, 63, 1515, 28, 50012, 21, 1309, 44, 399, 724, 110296, 69, 1054, 50009, 681, 132, 14, 12, 111, 5, 110, 868, 1000027, 10, 7, 585, 699, 11449, 350, 53, 301, 10038, 18, 25, 50020, 37, 11010003, 11, 90024, 1633, 6, 44, 351, 1364, 990, 787, 705, 1, 34, 36, 51056, 43, 1550, 62, 90190, 41, 54, 1105, 50024, 77, 510, 1005, 933, 49, 3, 10242]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10 : checkAll 3158 C10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l10 : C10.length = 200 := by decide +kernel

def C11 : List Entry := mkE 3358 [19, 26, 14, 684, 150002, 839, 50708, 20, 50026, 10225, 5000083, 11, 301, 764, 62, 103, 11, 66, 1426, 732, 351530, 12, 333, 70, 867, 29, 322, 190, 90030, 351, 190, 33, 90056, 67, 326, 10034, 9, 66, 6, 1687, 50300, 571, 394, 10002, 50592, 513, 74, 73, 1000801, 1235, 214, 619, 161, 1058, 186, 759, 90194, 27, 194, 5, 49, 935, 3, 63, 191, 11553, 166, 765, 50006, 127, 255, 10011, 50004, 1605, 91600, 109, 10021, 42, 6, 180, 50460, 453, 91032, 70, 241, 225, 3, 286, 90002, 66, 918, 75, 50004, 802, 42, 63, 1000087, 851, 710, 6, 5, 1, 987, 39, 90812, 19, 90, 6, 40009, 1580, 214, 393, 3, 211, 570, 1070, 21, 1033, 21, 327, 1275, 603, 930, 4, 21, 105, 3, 44, 543, 10, 774, 62, 589, 884, 46, 564, 1511, 74, 690, 582, 105, 57, 957, 577, 435, 10105, 66, 555, 5, 786, 13, 113, 1000031, 10, 90156, 28, 25, 26, 57, 97, 91614, 370, 114, 21, 945, 11509, 53, 119, 90124, 11070, 218, 12, 9, 28, 67, 10419, 855, 900, 3011667, 37, 50034, 60, 34, 327, 791, 1658, 1398, 45, 1010007, 10030, 14, 295, 1279, 10009, 1686, 10015, 233, 154, 27, 10387]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11 : checkAll 3358 C11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l11 : C11.length = 200 := by decide +kernel

def C12 : List Entry := mkE 3558 [8000043, 1578, 3001533, 131, 50022, 95, 714, 214, 111, 381, 1150, 110, 81, 9, 641, 174, 123, 44, 634, 1396, 190398, 327, 18, 87, 111, 300, 654, 315, 10021, 95, 50220, 10258, 50134, 91, 766, 779, 51166, 1, 714, 110, 120004, 1245, 110, 147, 51632, 265, 477, 38, 219, 37, 210, 638, 177, 18, 51, 324, 47, 10038, 822, 90177, 50124, 538, 5, 135, 510682, 10809, 15000875, 6, 9, 57, 49, 6, 50190, 532, 102, 140, 733, 473, 213, 1695, 303, 42, 850, 92, 90742, 924, 11, 20, 240462, 26, 50020, 10154, 50312, 15, 66, 558, 135, 834, 86, 556, 45, 2, 219, 430, 90210, 890, 574, 102, 50090, 82, 173, 14, 50834, 357, 51016, 94, 5, 50003, 538, 10170, 51700, 3, 50020, 44, 90006, 1170, 26, 70, 311, 1267, 50228, 299, 657, 247, 1782, 39, 727, 20, 90028, 741, 510660, 18, 249, 86, 50096, 739, 30, 90753, 325, 170011, 279, 50285, 50044, 10017, 90172, 308, 51564, 121, 26, 22, 103, 10473, 1630, 171, 65, 700, 7, 665, 90438, 867, 798, 59, 50288, 402, 651, 10018, 111, 35, 1182, 222, 150020, 7, 1019, 214, 175, 3, 18, 170001, 29, 71, 63, 78, 90012, 604, 782, 260, 201, 10006, 41562, 210040]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12 : checkAll 3558 C12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l12 : C12.length = 200 := by decide +kernel

def C13 : List Entry := mkE 3758 [50194, 20, 1042, 165, 50216, 10438, 2, 44, 171, 26, 74, 6, 1000347, 90016, 42, 1244, 15, 274, 90, 350, 13, 354, 123, 87, 11155, 354, 610, 411, 117, 106, 323, 23, 110196, 1611, 2, 50148, 17, 175, 22, 1145, 150018, 28, 50012, 37, 1000007, 33, 70, 598, 227, 51, 5000003, 35, 117, 11782, 725, 335, 327, 60, 1738, 102, 609, 17, 31, 198, 50446, 10430, 91664, 3, 609, 332, 950, 151, 171, 652, 5000097, 14, 50426, 81, 143, 71, 19, 40059, 18, 10831, 50156, 503, 3, 12, 50088, 50127, 21000203, 275, 157, 11269, 4000065, 193, 1907, 19, 114, 5, 50044, 10438, 630, 105, 91, 299, 34, 30, 150012, 241, 15, 164, 867, 76, 50012, 1363, 909, 74, 174, 36, 219, 211, 334, 11, 90210, 468, 257, 1, 1875, 10662, 150028, 339, 321, 175, 45, 20, 159, 3, 414, 10695, 189, 9, 135, 49, 50032, 40763, 342, 29, 1341, 292, 99, 6, 4010129, 93, 750, 814, 317, 417, 10, 111845, 50090, 34, 110, 211, 270030, 1124, 3, 598, 51898, 10446, 3000019, 10722, 525, 423, 2, 10035, 50094, 3, 70, 91, 50038, 100, 1, 9, 87, 4, 51476, 53, 51966, 10302, 45, 10051, 90354, 35, 1582, 1773, 501, 7, 1038, 10011]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c13 : checkAll 3758 C13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l13 : C13.length = 200 := by decide +kernel

def C14 : List Entry := mkE 3958 [170504, 3, 594, 22, 1557, 9, 627, 606, 50078, 1675, 1010, 694, 405, 84, 195, 84, 299, 149, 1674, 387, 1000159, 543, 71, 84, 50096, 50024, 142, 156, 31137, 631, 75, 1806, 50002, 507, 26, 1308, 85, 10374, 30, 897, 3, 123, 174, 59, 1941, 58, 23, 350, 7, 1917, 50568, 54, 117, 9, 405, 50624, 90108, 36, 30, 12, 493, 689, 2, 993, 731, 10054, 1042, 3, 90124, 201, 3, 511, 1767, 90, 906, 853, 5, 319, 661, 6, 50054, 13, 122, 28, 50286, 183, 765, 25, 647, 322, 78, 437, 45, 79, 26, 20, 667, 2, 14, 50001, 90534, 127, 355, 12, 51296, 108, 40018, 278, 133, 81, 885, 207, 111, 43, 1062, 5, 225, 82, 15, 20, 963, 356, 14, 349, 50632, 40039, 7, 270, 110002, 10102, 40090, 27, 1000151, 1554, 4000025, 948, 827, 234, 1458, 86, 50020, 50046, 2043, 862, 1587, 50, 26, 10634, 113, 10, 79, 50005, 50038, 666, 5000335, 99, 90096, 849, 21, 10507, 91020, 445, 994, 5, 90020, 913, 21, 49, 111, 35, 1998, 988, 41, 31, 645, 1158, 99, 90, 18, 276, 733, 929, 570, 910, 107, 10398, 2026, 20, 90144, 87, 1478, 55, 99, 932, 2, 85, 2061, 119, 10339, 57]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c14 : checkAll 3958 C14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l14 : C14.length = 200 := by decide +kernel

def C15 : List Entry := mkE 4158 [50030, 10001, 90348, 118, 801, 1700, 9, 871, 210036, 60, 5000013, 323, 50020, 33, 90, 9, 351, 1733, 94, 30, 50320, 1, 22, 249, 87, 715, 40054, 21, 129, 10317, 63, 529, 10795, 237, 670, 14, 270008, 159, 69, 1, 270028, 138, 82, 3, 1517, 73, 51261, 23, 15, 156, 234, 10039, 150294, 42, 381, 4, 395, 106, 3011299, 10647, 110210, 927, 33, 14, 90070, 653, 50004, 50001, 110044, 11510, 33, 561, 90004, 27, 1746, 164, 813, 12, 290, 145, 1151260, 1757, 474, 372, 210006, 11974, 53, 6, 99, 10377, 1558, 60, 50024, 399, 10025, 575, 50006, 4, 54, 50457, 109, 10021, 1166, 310, 51716, 3, 78, 582, 170154, 10, 539, 4, 1059, 10126, 2, 150633, 50498, 665, 55, 86, 50128, 1482, 3030087, 518, 50006, 11670, 1898, 1, 47, 1642, 654, 1197, 50274, 100, 1290, 905, 1603, 29, 114, 190, 273, 505, 474, 300, 87, 11689, 870, 358, 9, 1631, 14, 49, 1743, 218, 1090, 59, 333, 49, 897, 10507, 2139, 3, 90204, 85, 91302, 95, 2029, 516, 123, 10145, 474, 21, 25, 2, 15, 33, 483, 245, 90028, 10522, 10345, 7, 81, 222, 351, 1434, 70, 780, 681, 11242, 19, 9, 90724, 10001, 9000765, 19, 1561, 402, 135, 532]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c15 : checkAll 4158 C15 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l15 : C15.length = 200 := by decide +kernel

def C16 : List Entry := mkE 4358 [1001113, 1013, 6, 83, 50020, 775, 81, 2033, 3, 762, 2014, 10171, 50050, 20, 10, 33, 687, 1732, 1094, 21, 270010, 879, 2, 204, 291, 34, 582, 171, 50176, 10037, 14, 742, 667, 98, 1210, 10714, 1773, 228, 1, 10042, 200004, 42, 111932, 27, 681, 185, 446, 9, 563, 66, 70, 131, 91406, 76, 2147, 11634, 151, 51, 80202, 142, 89, 497, 367, 431, 50230, 99, 90476, 90049, 90018, 111851, 3, 132, 435, 85, 40066, 30, 51768, 1642, 203, 90442, 50394, 1818, 642, 76, 1985, 23, 1, 620, 50100, 10001, 5000083, 3, 145, 26, 1671, 943, 50834, 10126, 50472, 230, 51754, 1377, 1583, 238, 171690, 10134, 1434, 253, 5, 847, 798, 40003, 50500, 2092, 90, 509, 1281, 26, 3000077, 241, 75, 211, 90196, 10162, 4000011, 543, 15, 10010, 247, 612, 14, 10135, 549, 10014, 1270, 404, 30003, 58, 1146, 885, 90004, 26, 2, 6, 50156, 60, 262, 372, 297, 585, 50228, 20, 859, 35, 13000011, 108, 425, 7, 682, 10002, 3, 955, 6, 1708, 25, 10645, 86, 4, 147, 997, 5000015, 270, 345, 1, 626, 535, 7, 581, 42, 61, 29, 81, 633, 89, 50072, 18, 42270, 91, 1189, 266, 14, 502, 291, 443, 1390, 189, 1000043, 150019, 50, 50005]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16 : checkAll 4358 C16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l16 : C16.length = 200 := by decide +kernel

def C17 : List Entry := mkE 4558 [50600, 26, 622, 50001, 52120, 12198, 61, 78, 2067, 45, 3001919, 174, 37, 129, 6, 4, 207, 843, 810, 860, 51220, 1762, 2, 10010, 1747, 10009, 2, 1534, 233, 25, 50004, 113, 663, 4, 606, 230, 757, 10798, 38, 1087, 1899, 19, 22, 10210, 90140, 49, 363, 1, 307, 587, 334, 3, 53, 33, 6, 713, 50128, 484, 158, 10850, 1165, 788, 6, 54, 131, 2218, 682, 149, 8000001, 25, 50104, 631, 50508, 29, 142, 11783, 837, 444, 163, 230, 150200, 3, 50296, 10095, 50010, 10054, 231, 46, 51, 180, 94, 453, 369, 31, 2082, 28, 415, 2, 458, 742, 293, 1, 531, 14, 675, 19, 1514, 46, 73, 287, 543, 12, 387, 11, 930, 780, 110002, 322, 477, 575, 123, 1746, 2306, 11818, 50002, 98, 33, 11307, 291, 451, 14, 555, 577, 12, 190, 2215, 2279, 10009, 826, 1710, 110294, 1, 14, 561, 31, 29, 358, 69, 90074, 17, 73, 143, 1010139, 226, 5010027, 1603, 52160, 204, 402, 412, 3, 10846, 690, 10090, 90280, 1143, 29, 28, 51080, 341, 1358, 40018, 245, 4, 265, 380, 170082, 11833, 2306, 91, 9, 9, 218, 33, 1071, 29, 198, 92, 50124, 50115, 1659, 308, 63, 476, 770, 2230, 105, 1241, 39, 2292]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c17 : checkAll 4558 C17 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l17 : C17.length = 200 := by decide +kernel

def C18 : List Entry := mkE 4758 [90168, 475, 30, 203, 50022, 1068, 1102, 502, 327, 202, 50024, 11, 825, 108, 1665, 70, 90028, 252, 102, 2107, 50164, 84, 769, 302, 51980, 219, 42, 470, 93, 50131, 234, 273, 971, 45, 3000001, 1040108, 81, 4, 518, 1212, 3, 45, 2, 69, 401, 225, 30, 87, 87, 110007, 558, 923, 261, 26, 790, 718, 83, 2, 10, 20, 50008, 4, 123, 20, 855, 269, 66, 1005, 91242, 71, 19, 65, 15, 292, 2, 4, 50036, 234, 90, 241, 335, 91, 1530, 540, 152310, 354, 59, 97, 52332, 227, 74, 334, 53, 124, 15, 50344, 110080, 52, 182, 37, 50004, 57, 86, 4, 567, 10150, 270, 1139, 170022, 60, 578, 249, 27, 10005, 3000141, 300, 357, 10326, 18, 10002, 855, 90073, 2, 5, 152110, 63, 6, 2233, 50248, 42, 11002343, 692, 225, 41069, 1010, 1009, 50178, 50015, 1358, 46, 152060, 20, 285, 17, 2247, 69, 774, 108, 69, 572, 2214, 985, 50018, 98, 200640, 68, 9, 15, 462, 580, 90420, 1613, 50184, 981, 90086, 28, 31, 14, 50188, 90, 14, 75, 90502, 90024, 57, 990, 47, 172, 50072, 10362, 1365, 2458, 209, 46, 1047, 29, 466, 13, 281, 300, 613, 342, 50006, 19, 91932, 10018, 2065, 12, 21, 31]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18 : checkAll 4758 C18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l18 : C18.length = 200 := by decide +kernel

def C19 : List Entry := mkE 4958 [90530, 11, 2002, 1211, 8010005, 90003, 930, 65, 199, 10126, 1778, 46, 92208, 12, 450, 1011203, 51338, 91, 52448, 36, 49, 354, 1966, 1, 107, 1044, 42, 10002, 210030, 10006, 50024, 871, 1447, 699, 10, 4, 50032, 815, 51, 137, 110020, 1522, 50008]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c19 : checkAll 4958 C19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem l19 : C19.length = 43 := by decide +kernel

end A219838H1

open A219838H1 in
theorem OMA.solution : OMA.R_OeisA219838_conjecture_2_R1.H1 := by
  intro n h1 h2
  by_cases hc0 : n < 1358
  · have := checkAll_sound C0 1158 c0 (n - 1158) (by rw [l0]; omega)
    rwa [show 1158 + (n - 1158) = n by omega] at this
  by_cases hc1 : n < 1558
  · have := checkAll_sound C1 1358 c1 (n - 1358) (by rw [l1]; omega)
    rwa [show 1358 + (n - 1358) = n by omega] at this
  by_cases hc2 : n < 1758
  · have := checkAll_sound C2 1558 c2 (n - 1558) (by rw [l2]; omega)
    rwa [show 1558 + (n - 1558) = n by omega] at this
  by_cases hc3 : n < 1958
  · have := checkAll_sound C3 1758 c3 (n - 1758) (by rw [l3]; omega)
    rwa [show 1758 + (n - 1758) = n by omega] at this
  by_cases hc4 : n < 2158
  · have := checkAll_sound C4 1958 c4 (n - 1958) (by rw [l4]; omega)
    rwa [show 1958 + (n - 1958) = n by omega] at this
  by_cases hc5 : n < 2358
  · have := checkAll_sound C5 2158 c5 (n - 2158) (by rw [l5]; omega)
    rwa [show 2158 + (n - 2158) = n by omega] at this
  by_cases hc6 : n < 2558
  · have := checkAll_sound C6 2358 c6 (n - 2358) (by rw [l6]; omega)
    rwa [show 2358 + (n - 2358) = n by omega] at this
  by_cases hc7 : n < 2758
  · have := checkAll_sound C7 2558 c7 (n - 2558) (by rw [l7]; omega)
    rwa [show 2558 + (n - 2558) = n by omega] at this
  by_cases hc8 : n < 2958
  · have := checkAll_sound C8 2758 c8 (n - 2758) (by rw [l8]; omega)
    rwa [show 2758 + (n - 2758) = n by omega] at this
  by_cases hc9 : n < 3158
  · have := checkAll_sound C9 2958 c9 (n - 2958) (by rw [l9]; omega)
    rwa [show 2958 + (n - 2958) = n by omega] at this
  by_cases hc10 : n < 3358
  · have := checkAll_sound C10 3158 c10 (n - 3158) (by rw [l10]; omega)
    rwa [show 3158 + (n - 3158) = n by omega] at this
  by_cases hc11 : n < 3558
  · have := checkAll_sound C11 3358 c11 (n - 3358) (by rw [l11]; omega)
    rwa [show 3358 + (n - 3358) = n by omega] at this
  by_cases hc12 : n < 3758
  · have := checkAll_sound C12 3558 c12 (n - 3558) (by rw [l12]; omega)
    rwa [show 3558 + (n - 3558) = n by omega] at this
  by_cases hc13 : n < 3958
  · have := checkAll_sound C13 3758 c13 (n - 3758) (by rw [l13]; omega)
    rwa [show 3758 + (n - 3758) = n by omega] at this
  by_cases hc14 : n < 4158
  · have := checkAll_sound C14 3958 c14 (n - 3958) (by rw [l14]; omega)
    rwa [show 3958 + (n - 3958) = n by omega] at this
  by_cases hc15 : n < 4358
  · have := checkAll_sound C15 4158 c15 (n - 4158) (by rw [l15]; omega)
    rwa [show 4158 + (n - 4158) = n by omega] at this
  by_cases hc16 : n < 4558
  · have := checkAll_sound C16 4358 c16 (n - 4358) (by rw [l16]; omega)
    rwa [show 4358 + (n - 4358) = n by omega] at this
  by_cases hc17 : n < 4758
  · have := checkAll_sound C17 4558 c17 (n - 4558) (by rw [l17]; omega)
    rwa [show 4558 + (n - 4558) = n by omega] at this
  by_cases hc18 : n < 4958
  · have := checkAll_sound C18 4758 c18 (n - 4758) (by rw [l18]; omega)
    rwa [show 4758 + (n - 4758) = n by omega] at this
  by_cases hc19 : n < 5001
  · have := checkAll_sound C19 4958 c19 (n - 4958) (by rw [l19]; omega)
    rwa [show 4958 + (n - 4958) = n by omega] at this
  omega
