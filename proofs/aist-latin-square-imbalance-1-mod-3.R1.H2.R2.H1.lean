import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2

/- Uses LatinCyclicWitness.latin and imbalance_from_table from the merged reduction
reductions/aist-latin-square-imbalance-1-mod-3.R1.H2.R2.lean (Apache-2.0).
The permutations below were obtained by offline search. Byte i of a permutation word
(counting from the least significant byte) is the image of i. Bit t of the shift
mask selects the higher of the two possible distances for a nonzero shift t. -/
namespace SmallLatinOrders

open OMA.S_aist_latin_square_imbalance_1_mod_3

private def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => total f k + f k

private theorem total_range (f : ℕ → ℤ) (k : ℕ) :
    ∑ x ∈ Finset.range k, f x = total f k := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [Finset.sum_range_succ, ih, total]

private def foldFin {n : ℕ} [NeZero n] (f : Fin n → ℤ) : ℤ :=
  total (fun i ↦ f (Fin.ofNat n i)) n

private theorem sum_eq_fold {n : ℕ} [NeZero n] (f : Fin n → ℤ) :
    ∑ x, f x = foldFin f := by
  unfold foldFin
  rw [← total_range, ← Fin.sum_univ_eq_sum_range]
  simp only [Fin.ofNat_val_eq_self]

private theorem shiftedPairs {n : ℕ} [NeZero n] (f : Fin n → ℤ) :
    (∑ r : Fin n, ∑ s : Fin n, if r < s then f (r - s) else 0) =
      ∑ t : Fin n, (t.val : ℤ) * f t := by
  have hlt (r t : Fin n) : r < r - t ↔ r < t := by
    have h := Fin.intCast_val_sub_eq_sub_add_ite r t
    by_cases hr : t ≤ r <;> simp only [hr, if_true, if_false] at h <;> omega
  have row (r : Fin n) :
      (∑ s : Fin n, if r < s then f (r - s) else 0) =
        ∑ t : Fin n, if r < t then f t else 0 := by
    rw [← Equiv.sum_comp (Equiv.subLeft r)]
    change (∑ t : Fin n, if r < r - t then f (r - (r - t)) else 0) = _
    simp only [sub_sub_cancel, hlt]
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_filter]
  have heq : Finset.univ.filter (fun r : Fin n ↦ r < t) = Finset.Iio t := by
    ext r
    simp
  simp [heq]

private def entry {n : ℕ} [NeZero n] (p : ℕ) (i : Fin n) : Fin n :=
  Fin.ofNat n ((p >>> (8 * i.val)) % 256)

private def shiftDist {n : ℕ} [NeZero n] (p : ℕ) (t : Fin n) : ℤ :=
  foldFin fun a ↦ |((entry p a : Fin n) : ℤ) - ((entry p (a + t) : Fin n) : ℤ)|

private def distance (low mask t : ℕ) : ℤ :=
  if t = 0 then 0 else (low + 2 * ((mask >>> t) % 2) : ℕ)

private def scaledSum (n : ℕ) [NeZero n] (low mask : ℕ) : ℤ :=
  foldFin fun t : Fin n ↦ (t.val : ℤ) * |3 * distance low mask t.val - (n : ℤ) * (n + 1)|

private def Attains (n : ℕ) : Prop :=
  ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

private theorem certify (n : ℕ) [NeZero n] (p inv : ℕ) (low mask : ℕ) (z : ℤ)
    (hl : ∀ a : Fin n, entry inv (entry p a) = a)
    (hr : ∀ a : Fin n, entry p (entry inv a) = a)
    (hd : ∀ t : Fin n, shiftDist p t = distance low mask t.val)
    (hs : scaledSum n low mask = z)
    (hq : (z : ℚ) / 3 = 4 * n * (n - 1) / 9) : Attains n := by
  let e : Fin n ≃ Fin n := ⟨entry p, entry inv, hl, hr⟩
  let table (t : Fin n) := distance low mask t.val
  refine ⟨fun r c ↦ r + e.symm c, LatinCyclicWitness.latin e, ?_⟩
  apply Eq.trans (LatinCyclicWitness.imbalance_from_table e table ?_ z ?_) hq
  · intro t
    rw [sum_eq_fold]
    exact hd t
  · rw [shiftedPairs (fun t ↦ |3 * table t - (n : ℤ) * (n + 1)|), sum_eq_fold]
    exact hs

private theorem order1 : Attains 1 := by
  apply certify 1
    0x0
    0x0
    0 0x0 0
  all_goals decide +kernel

private theorem order4 : Attains 4 := by
  apply certify 4
    0x2030001
    0x2030001
    6 0x4 16
  all_goals decide +kernel

private theorem order7 : Attains 7 := by
  apply certify 7
    0x4010306050200
    0x3020604010500
    18 0x24 56
  all_goals decide +kernel

private theorem order10 : Attains 10 := by
  apply certify 10
    0x7080603040902010500
    0x4080907010506030200
    36 0x124 120
  all_goals decide +kernel

private theorem order13 : Attains 13 := by
  apply certify 13
    0x90800030405060b020c07010a
    0x305000c0b020607080904010a
    60 0xa14 208
  all_goals decide +kernel

private theorem order16 : Attains 16 := by
  apply certify 16
    0x10409030b060e0d0807020f0a050c00
    0x40908010b030d07060a020e0c050f00
    90 0x2388 320
  all_goals decide +kernel

private theorem order19 : Attains 19 := by
  apply certify 19
    0x7080d03050612000e04010b0a090c020f1011
    0xc0001020a100407060511120d0e090f03080b
    126 0x16068 456
  all_goals decide +kernel

private theorem order22 : Attains 22 := by
  apply certify 22
    0xa0e080b0004110c1505010902130307100f0614120d
    0xd0208010f050414000e12150a1306030c1007090b11
    168 0x28888a 616
  all_goals decide +kernel

private theorem order25 : Attains 25 := by
  apply certify 25
    0x1512170d1014040a180b160108020f11050e0c070613000309
    0x10160e1813031709140a0715060f11000c05040812010b0d02
    216 0x264990 800
  all_goals decide +kernel

private theorem order28 : Attains 28 := by
  apply certify 28
    0x2061b00150e0305160b18191a11081017040709120f01140c130d0a
    0x190f10110b13170402070e0c061601031200080d091a140a151b0518
    270 0x710411c 1008
  all_goals decide +kernel

private theorem order31 : Attains 31 := by
  apply certify 31
    0x30c071e0406050d0a191c100900180e080f13170b1601151b021d1a121411
    0x1b0414060315100b0907010c0200130d0f171d0a16120e1c19181a1e050811
    330 0x284a5214 1240
  all_goals decide +kernel

private theorem order34 : Attains 34 := by
  apply certify 34
    0x905030b0a141c15001711190201041f120d13160e0821180f1a1e071b0c1020061d
    0xb021207001b0508160a180e1a1c0f111703090d10041e1d210c060120131f151419
    396 0x2900f804a 1496
  all_goals decide +kernel

private theorem order37 : Attains 37 := by
  apply certify 37
    0x60a1a0807180f031114050e171b1c02231913150122201e1d09100b0d042400120c21161f
    0x6140f020e000d0c161722131f1801111b12041c0a1e19080309230b2120241a071d151005
    468 0x8b140a344 1776
  all_goals decide +kernel

private theorem order40 : Attains 40 := by
  apply certify 40
    0x160b0c210627140f0203221c1d1b1e111a0e1917250518071f0d04231208262415130a1020010009
    0x220913080c1d24030f191b1c1a17151114270721060b180420160e252605000a1023120d1e1f0201
    546 0x4409d72044 2080
  all_goals decide +kernel

private theorem order43 : Attains 43 := by
  apply certify 43
    0x609271a04010e121807241108222302101e13190a050c150f1d28161c03260025170b1f201b29212a0d14
    0x20410280c0a201c1d03060719110e05271722090f130018231f1a122401140816291e212a15260d1b250b
    630 0x63002f400c6 2408
  all_goals decide +kernel

private theorem order46 : Attains 46 := by
  apply certify 46
    0xd071102182a2c1f240b171b0e1d2720090a2d2619152b03221314001210291c281e051a2501160c0821060f0423
    0x1b2717280f0d1f1a09250015041e260c200e220a19292307181314112b1002212d06241c1d052c030b01162a0812
    720 0x382211c4220e 2760
  all_goals decide +kernel

private theorem order49 : Attains 49 := by
  apply certify 49
    0x291816061705040312132b1f070c2e0b082d102209231d0d1c27202f1130240f01190225280e1a1b150a262c1e14002a21
    0x1315221f052601300c17060d121b1d001625041a18090a0f2f2c2e08032728141e110b192321071c20242d2b2a290e1002
    816 0x2460f03c1890 3136
  all_goals decide +kernel

private theorem order52 : Attains 52 := by
  apply certify 52
    0x150a0419271a080b1d222113022e0d122c09101f2f2814332629321e2b1b0f03070e3018202a051711001c2523012d0c31062416
    0x1c1903111f260523170e1a1e2f1b0801072a290f20182b09162e30100c00331d28240b21151225042c32222d13020d311427060a
    918 0x71a10e10b1c0 3536
  all_goals decide +kernel

end SmallLatinOrders

open SmallLatinOrders

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2.H1 := by
  intro n hn hbound
  have cases : n = 1 ∨ n = 4 ∨ n = 7 ∨ n = 10 ∨ n = 13 ∨ n = 16 ∨ n = 19 ∨ n = 22 ∨ n = 25 ∨ n = 28 ∨ n = 31 ∨ n = 34 ∨ n = 37 ∨ n = 40 ∨ n = 43 ∨ n = 46 ∨ n = 49 ∨ n = 52 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact order1
  · exact order4
  · exact order7
  · exact order10
  · exact order13
  · exact order16
  · exact order19
  · exact order22
  · exact order25
  · exact order28
  · exact order31
  · exact order34
  · exact order37
  · exact order40
  · exact order43
  · exact order46
  · exact order49
  · exact order52
