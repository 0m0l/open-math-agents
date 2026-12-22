import OMAReductions.R_oeis_a066888_R1
import Mathlib

/-
  For every 40 < n ≤ 80 there is a prime strictly between the triangular
  numbers T(n) and T(n+1), exhibited explicitly, so a(n) is positive.
  The leftover claim is positivity for every n > 80.
-/

namespace OMA.R_oeis_a066888_R1_H2_R1

open OMA.S_oeis_a066888

private theorem pos_of_mem {n p : ℕ} (hp : p.Prime)
    (hlo : T n < p) (hhi : p ≤ T (n + 1)) : 0 < a n := by
  unfold a
  refine Finset.card_pos.mpr ?_
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hp⟩⟩

private theorem pos_41 : 0 < a 41 :=
  pos_of_mem (p := 863) (by norm_num)
    (by decide : T 41 < 863) (by decide : 863 ≤ T (41 + 1))
private theorem pos_42 : 0 < a 42 :=
  pos_of_mem (p := 907) (by norm_num)
    (by decide : T 42 < 907) (by decide : 907 ≤ T (42 + 1))
private theorem pos_43 : 0 < a 43 :=
  pos_of_mem (p := 947) (by norm_num)
    (by decide : T 43 < 947) (by decide : 947 ≤ T (43 + 1))
private theorem pos_44 : 0 < a 44 :=
  pos_of_mem (p := 991) (by norm_num)
    (by decide : T 44 < 991) (by decide : 991 ≤ T (44 + 1))
private theorem pos_45 : 0 < a 45 :=
  pos_of_mem (p := 1039) (by norm_num)
    (by decide : T 45 < 1039) (by decide : 1039 ≤ T (45 + 1))
private theorem pos_46 : 0 < a 46 :=
  pos_of_mem (p := 1087) (by norm_num)
    (by decide : T 46 < 1087) (by decide : 1087 ≤ T (46 + 1))
private theorem pos_47 : 0 < a 47 :=
  pos_of_mem (p := 1129) (by norm_num)
    (by decide : T 47 < 1129) (by decide : 1129 ≤ T (47 + 1))
private theorem pos_48 : 0 < a 48 :=
  pos_of_mem (p := 1181) (by norm_num)
    (by decide : T 48 < 1181) (by decide : 1181 ≤ T (48 + 1))
private theorem pos_49 : 0 < a 49 :=
  pos_of_mem (p := 1229) (by norm_num)
    (by decide : T 49 < 1229) (by decide : 1229 ≤ T (49 + 1))
private theorem pos_50 : 0 < a 50 :=
  pos_of_mem (p := 1277) (by norm_num)
    (by decide : T 50 < 1277) (by decide : 1277 ≤ T (50 + 1))
private theorem pos_51 : 0 < a 51 :=
  pos_of_mem (p := 1327) (by norm_num)
    (by decide : T 51 < 1327) (by decide : 1327 ≤ T (51 + 1))
private theorem pos_52 : 0 < a 52 :=
  pos_of_mem (p := 1381) (by norm_num)
    (by decide : T 52 < 1381) (by decide : 1381 ≤ T (52 + 1))
private theorem pos_53 : 0 < a 53 :=
  pos_of_mem (p := 1433) (by norm_num)
    (by decide : T 53 < 1433) (by decide : 1433 ≤ T (53 + 1))
private theorem pos_54 : 0 < a 54 :=
  pos_of_mem (p := 1487) (by norm_num)
    (by decide : T 54 < 1487) (by decide : 1487 ≤ T (54 + 1))
private theorem pos_55 : 0 < a 55 :=
  pos_of_mem (p := 1543) (by norm_num)
    (by decide : T 55 < 1543) (by decide : 1543 ≤ T (55 + 1))
private theorem pos_56 : 0 < a 56 :=
  pos_of_mem (p := 1597) (by norm_num)
    (by decide : T 56 < 1597) (by decide : 1597 ≤ T (56 + 1))
private theorem pos_57 : 0 < a 57 :=
  pos_of_mem (p := 1657) (by norm_num)
    (by decide : T 57 < 1657) (by decide : 1657 ≤ T (57 + 1))
private theorem pos_58 : 0 < a 58 :=
  pos_of_mem (p := 1721) (by norm_num)
    (by decide : T 58 < 1721) (by decide : 1721 ≤ T (58 + 1))
private theorem pos_59 : 0 < a 59 :=
  pos_of_mem (p := 1777) (by norm_num)
    (by decide : T 59 < 1777) (by decide : 1777 ≤ T (59 + 1))
private theorem pos_60 : 0 < a 60 :=
  pos_of_mem (p := 1831) (by norm_num)
    (by decide : T 60 < 1831) (by decide : 1831 ≤ T (60 + 1))
private theorem pos_61 : 0 < a 61 :=
  pos_of_mem (p := 1901) (by norm_num)
    (by decide : T 61 < 1901) (by decide : 1901 ≤ T (61 + 1))
private theorem pos_62 : 0 < a 62 :=
  pos_of_mem (p := 1973) (by norm_num)
    (by decide : T 62 < 1973) (by decide : 1973 ≤ T (62 + 1))
private theorem pos_63 : 0 < a 63 :=
  pos_of_mem (p := 2017) (by norm_num)
    (by decide : T 63 < 2017) (by decide : 2017 ≤ T (63 + 1))
private theorem pos_64 : 0 < a 64 :=
  pos_of_mem (p := 2081) (by norm_num)
    (by decide : T 64 < 2081) (by decide : 2081 ≤ T (64 + 1))
private theorem pos_65 : 0 < a 65 :=
  pos_of_mem (p := 2153) (by norm_num)
    (by decide : T 65 < 2153) (by decide : 2153 ≤ T (65 + 1))
private theorem pos_66 : 0 < a 66 :=
  pos_of_mem (p := 2213) (by norm_num)
    (by decide : T 66 < 2213) (by decide : 2213 ≤ T (66 + 1))
private theorem pos_67 : 0 < a 67 :=
  pos_of_mem (p := 2281) (by norm_num)
    (by decide : T 67 < 2281) (by decide : 2281 ≤ T (67 + 1))
private theorem pos_68 : 0 < a 68 :=
  pos_of_mem (p := 2347) (by norm_num)
    (by decide : T 68 < 2347) (by decide : 2347 ≤ T (68 + 1))
private theorem pos_69 : 0 < a 69 :=
  pos_of_mem (p := 2417) (by norm_num)
    (by decide : T 69 < 2417) (by decide : 2417 ≤ T (69 + 1))
private theorem pos_70 : 0 < a 70 :=
  pos_of_mem (p := 2503) (by norm_num)
    (by decide : T 70 < 2503) (by decide : 2503 ≤ T (70 + 1))
private theorem pos_71 : 0 < a 71 :=
  pos_of_mem (p := 2557) (by norm_num)
    (by decide : T 71 < 2557) (by decide : 2557 ≤ T (71 + 1))
private theorem pos_72 : 0 < a 72 :=
  pos_of_mem (p := 2633) (by norm_num)
    (by decide : T 72 < 2633) (by decide : 2633 ≤ T (72 + 1))
private theorem pos_73 : 0 < a 73 :=
  pos_of_mem (p := 2707) (by norm_num)
    (by decide : T 73 < 2707) (by decide : 2707 ≤ T (73 + 1))
private theorem pos_74 : 0 < a 74 :=
  pos_of_mem (p := 2777) (by norm_num)
    (by decide : T 74 < 2777) (by decide : 2777 ≤ T (74 + 1))
private theorem pos_75 : 0 < a 75 :=
  pos_of_mem (p := 2851) (by norm_num)
    (by decide : T 75 < 2851) (by decide : 2851 ≤ T (75 + 1))
private theorem pos_76 : 0 < a 76 :=
  pos_of_mem (p := 2927) (by norm_num)
    (by decide : T 76 < 2927) (by decide : 2927 ≤ T (76 + 1))
private theorem pos_77 : 0 < a 77 :=
  pos_of_mem (p := 3011) (by norm_num)
    (by decide : T 77 < 3011) (by decide : 3011 ≤ T (77 + 1))
private theorem pos_78 : 0 < a 78 :=
  pos_of_mem (p := 3083) (by norm_num)
    (by decide : T 78 < 3083) (by decide : 3083 ≤ T (78 + 1))
private theorem pos_79 : 0 < a 79 :=
  pos_of_mem (p := 3163) (by norm_num)
    (by decide : T 79 < 3163) (by decide : 3163 ≤ T (79 + 1))
private theorem pos_80 : 0 < a 80 :=
  pos_of_mem (p := 3251) (by norm_num)
    (by decide : T 80 < 3251) (by decide : 3251 ≤ T (80 + 1))

private theorem pos_upto_80 {n : ℕ} (h40 : 40 < n) (h80 : n ≤ 80) : 0 < a n := by
  interval_cases n
  · exact pos_41
  · exact pos_42
  · exact pos_43
  · exact pos_44
  · exact pos_45
  · exact pos_46
  · exact pos_47
  · exact pos_48
  · exact pos_49
  · exact pos_50
  · exact pos_51
  · exact pos_52
  · exact pos_53
  · exact pos_54
  · exact pos_55
  · exact pos_56
  · exact pos_57
  · exact pos_58
  · exact pos_59
  · exact pos_60
  · exact pos_61
  · exact pos_62
  · exact pos_63
  · exact pos_64
  · exact pos_65
  · exact pos_66
  · exact pos_67
  · exact pos_68
  · exact pos_69
  · exact pos_70
  · exact pos_71
  · exact pos_72
  · exact pos_73
  · exact pos_74
  · exact pos_75
  · exact pos_76
  · exact pos_77
  · exact pos_78
  · exact pos_79
  · exact pos_80

/-- Every n with 40 < n ≤ 80 has a prime in (T n, T (n+1)]. -/
def H1 : Prop := ∀ n : ℕ, 40 < n → n ≤ 80 → 0 < a n

/-- Every n > 80 has a prime in (T n, T (n+1)]. -/
def H2 : Prop := ∀ n : ℕ, 80 < n → 0 < a n

theorem H1_holds : H1 := by
  intro n h40 h80
  exact pos_upto_80 h40 h80

theorem main : H1 → H2 → OMA.R_oeis_a066888_R1.H2 := by
  intro h1 h2 n hn _hn0
  rcases le_or_gt n 80 with h80 | h80
  · exact h1 n hn h80
  · exact h2 n h80

end OMA.R_oeis_a066888_R1_H2_R1
