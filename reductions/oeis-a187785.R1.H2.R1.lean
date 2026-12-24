import OMAReductions.R_oeis_a187785_R1
import Mathlib

/-
  Every n with 100000 < n ≤ 100150 is x + t(t+1)/2 with 6x-1, 6x+1 twin primes.
  The leftover is every n > 100150.
-/

namespace OMA.R_oeis_a187785_R1_H2_R1

private theorem exists_100001 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100001 :=
  ⟨99748, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100002 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100002 :=
  ⟨98777, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100003 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100003 :=
  ⟨99568, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100004 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100004 :=
  ⟨99913, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100005 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100005 :=
  ⟨99990, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100006 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100006 :=
  ⟨99775, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100007 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100007 :=
  ⟨98732, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100008 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100008 :=
  ⟨99837, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100009 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100009 :=
  ⟨80308, 198, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100010 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100010 :=
  ⟨99545, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100011 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100011 :=
  ⟨99990, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100012 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100012 :=
  ⟨100012, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100013 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100013 :=
  ⟨100012, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100014 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100014 :=
  ⟨97998, 63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100015 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100015 :=
  ⟨100012, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100016 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100016 :=
  ⟨99950, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100017 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100017 :=
  ⟨99197, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100018 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100018 :=
  ⟨100012, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100019 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100019 :=
  ⟨99788, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100020 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100020 :=
  ⟨97170, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100021 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100021 :=
  ⟨99160, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100022 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100022 :=
  ⟨100012, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100023 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100023 :=
  ⟨99698, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100024 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100024 :=
  ⟨99748, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100025 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100025 :=
  ⟨98255, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100026 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100026 :=
  ⟨99990, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100027 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100027 :=
  ⟨100012, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100028 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100028 :=
  ⟨100028, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100029 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100029 :=
  ⟨100028, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100030 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100030 :=
  ⟨99327, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100031 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100031 :=
  ⟨100028, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100032 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100032 :=
  ⟨99822, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100033 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100033 :=
  ⟨100012, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100034 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100034 :=
  ⟨100028, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100035 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100035 :=
  ⟨99990, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100036 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100036 :=
  ⟨98908, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100037 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100037 :=
  ⟨99047, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100038 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100038 :=
  ⟨100028, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100039 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100039 :=
  ⟨98443, 56, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100040 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100040 :=
  ⟨100040, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100041 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100041 :=
  ⟨100040, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100042 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100042 :=
  ⟨99052, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100043 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100043 :=
  ⟨100040, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100044 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100044 :=
  ⟨98868, 48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100045 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100045 :=
  ⟨99990, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100046 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100046 :=
  ⟨100040, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100047 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100047 :=
  ⟨99837, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100048 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100048 :=
  ⟨100012, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100049 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100049 :=
  ⟨100028, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100050 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100050 :=
  ⟨100040, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100051 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100051 :=
  ⟨99775, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100052 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100052 :=
  ⟨99587, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100053 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100053 :=
  ⟨100053, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100054 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100054 :=
  ⟨100053, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100055 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100055 :=
  ⟨100040, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100056 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100056 :=
  ⟨100053, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100057 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100057 :=
  ⟨100012, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100058 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100058 :=
  ⟨99197, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100059 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100059 :=
  ⟨100053, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100060 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100060 :=
  ⟨100060, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100061 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100061 :=
  ⟨100060, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100062 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100062 :=
  ⟨99242, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100063 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100063 :=
  ⟨100060, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100064 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100064 :=
  ⟨100028, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100065 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100065 :=
  ⟨99285, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100066 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100066 :=
  ⟨100060, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100067 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100067 :=
  ⟨100067, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100068 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100068 :=
  ⟨100067, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100069 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100069 :=
  ⟨96583, 83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100070 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100070 :=
  ⟨100067, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100071 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100071 :=
  ⟨99125, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100072 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100072 :=
  ⟨99477, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100073 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100073 :=
  ⟨100067, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100074 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100074 :=
  ⟨100053, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100075 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100075 :=
  ⟨100075, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100076 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100076 :=
  ⟨100075, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100077 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100077 :=
  ⟨100067, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100078 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100078 :=
  ⟨100075, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100079 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100079 :=
  ⟨91823, 128, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100080 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100080 :=
  ⟨98310, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100081 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100081 :=
  ⟨100075, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100082 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100082 :=
  ⟨100067, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100083 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100083 :=
  ⟨100028, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100084 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100084 :=
  ⟨99913, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100085 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100085 :=
  ⟨100075, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100086 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100086 :=
  ⟨99950, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100087 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100087 :=
  ⟨99052, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100088 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100088 :=
  ⟨100067, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100089 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100089 :=
  ⟨100053, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100090 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100090 :=
  ⟨100075, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100091 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100091 :=
  ⟨99230, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100092 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100092 :=
  ⟨95627, 94, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100093 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100093 :=
  ⟨99628, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100094 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100094 :=
  ⟨100028, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100095 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100095 :=
  ⟨100067, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100096 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100096 :=
  ⟨100075, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100097 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100097 :=
  ⟨98872, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100098 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100098 :=
  ⟨100053, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100099 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100099 :=
  ⟨99748, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100100 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100100 :=
  ⟨99775, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100101 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100101 :=
  ⟨99155, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100102 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100102 :=
  ⟨99067, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100103 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100103 :=
  ⟨100075, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100104 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100104 :=
  ⟨99698, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100105 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100105 :=
  ⟨100060, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100106 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100106 :=
  ⟨100040, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100107 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100107 :=
  ⟨99477, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100108 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100108 :=
  ⟨100053, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100109 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100109 :=
  ⟨99613, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100110 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100110 :=
  ⟨99990, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100111 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100111 :=
  ⟨100075, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100112 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100112 :=
  ⟨100067, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100113 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100113 :=
  ⟨99837, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100114 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100114 :=
  ⟨98938, 48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100115 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100115 :=
  ⟨100060, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100116 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100116 :=
  ⟨95930, 91, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100117 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100117 :=
  ⟨100117, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100118 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100118 :=
  ⟨100117, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100119 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100119 :=
  ⟨100053, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100120 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100120 :=
  ⟨100117, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100121 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100121 :=
  ⟨99950, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100122 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100122 :=
  ⟨100067, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100123 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100123 :=
  ⟨100117, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100124 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100124 :=
  ⟨99628, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100125 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100125 :=
  ⟨98900, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100126 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100126 :=
  ⟨100060, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100127 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100127 :=
  ⟨100117, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100128 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100128 :=
  ⟨99138, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100129 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100129 :=
  ⟨99568, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100130 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100130 :=
  ⟨100075, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100131 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100131 :=
  ⟨100053, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100132 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100132 :=
  ⟨100117, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100133 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100133 :=
  ⟨100067, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100134 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100134 :=
  ⟨99858, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100135 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100135 :=
  ⟨97507, 72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100136 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100136 :=
  ⟨99190, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100137 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100137 :=
  ⟨99837, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100138 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100138 :=
  ⟨100117, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100139 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100139 :=
  ⟨99788, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100140 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100140 :=
  ⟨99950, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100141 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100141 :=
  ⟨100075, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100142 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100142 :=
  ⟨97727, 69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100143 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100143 :=
  ⟨99990, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100144 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100144 :=
  ⟨100053, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100145 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100145 :=
  ⟨100117, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100146 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100146 :=
  ⟨99650, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100147 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100147 :=
  ⟨100147, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100148 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100148 :=
  ⟨100147, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100149 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100149 :=
  ⟨98718, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100150 : ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = 100150 :=
  ⟨100147, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_100001_100020 (n : ℕ) (hlo : 100001 ≤ n) (hhi : n ≤ 100020) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  interval_cases n
  · exact exists_100001
  · exact exists_100002
  · exact exists_100003
  · exact exists_100004
  · exact exists_100005
  · exact exists_100006
  · exact exists_100007
  · exact exists_100008
  · exact exists_100009
  · exact exists_100010
  · exact exists_100011
  · exact exists_100012
  · exact exists_100013
  · exact exists_100014
  · exact exists_100015
  · exact exists_100016
  · exact exists_100017
  · exact exists_100018
  · exact exists_100019
  · exact exists_100020
private theorem exists_block_100021_100040 (n : ℕ) (hlo : 100021 ≤ n) (hhi : n ≤ 100040) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  interval_cases n
  · exact exists_100021
  · exact exists_100022
  · exact exists_100023
  · exact exists_100024
  · exact exists_100025
  · exact exists_100026
  · exact exists_100027
  · exact exists_100028
  · exact exists_100029
  · exact exists_100030
  · exact exists_100031
  · exact exists_100032
  · exact exists_100033
  · exact exists_100034
  · exact exists_100035
  · exact exists_100036
  · exact exists_100037
  · exact exists_100038
  · exact exists_100039
  · exact exists_100040
private theorem exists_block_100041_100060 (n : ℕ) (hlo : 100041 ≤ n) (hhi : n ≤ 100060) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  interval_cases n
  · exact exists_100041
  · exact exists_100042
  · exact exists_100043
  · exact exists_100044
  · exact exists_100045
  · exact exists_100046
  · exact exists_100047
  · exact exists_100048
  · exact exists_100049
  · exact exists_100050
  · exact exists_100051
  · exact exists_100052
  · exact exists_100053
  · exact exists_100054
  · exact exists_100055
  · exact exists_100056
  · exact exists_100057
  · exact exists_100058
  · exact exists_100059
  · exact exists_100060
private theorem exists_block_100061_100080 (n : ℕ) (hlo : 100061 ≤ n) (hhi : n ≤ 100080) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  interval_cases n
  · exact exists_100061
  · exact exists_100062
  · exact exists_100063
  · exact exists_100064
  · exact exists_100065
  · exact exists_100066
  · exact exists_100067
  · exact exists_100068
  · exact exists_100069
  · exact exists_100070
  · exact exists_100071
  · exact exists_100072
  · exact exists_100073
  · exact exists_100074
  · exact exists_100075
  · exact exists_100076
  · exact exists_100077
  · exact exists_100078
  · exact exists_100079
  · exact exists_100080
private theorem exists_block_100081_100100 (n : ℕ) (hlo : 100081 ≤ n) (hhi : n ≤ 100100) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  interval_cases n
  · exact exists_100081
  · exact exists_100082
  · exact exists_100083
  · exact exists_100084
  · exact exists_100085
  · exact exists_100086
  · exact exists_100087
  · exact exists_100088
  · exact exists_100089
  · exact exists_100090
  · exact exists_100091
  · exact exists_100092
  · exact exists_100093
  · exact exists_100094
  · exact exists_100095
  · exact exists_100096
  · exact exists_100097
  · exact exists_100098
  · exact exists_100099
  · exact exists_100100
private theorem exists_block_100101_100120 (n : ℕ) (hlo : 100101 ≤ n) (hhi : n ≤ 100120) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  interval_cases n
  · exact exists_100101
  · exact exists_100102
  · exact exists_100103
  · exact exists_100104
  · exact exists_100105
  · exact exists_100106
  · exact exists_100107
  · exact exists_100108
  · exact exists_100109
  · exact exists_100110
  · exact exists_100111
  · exact exists_100112
  · exact exists_100113
  · exact exists_100114
  · exact exists_100115
  · exact exists_100116
  · exact exists_100117
  · exact exists_100118
  · exact exists_100119
  · exact exists_100120
private theorem exists_block_100121_100140 (n : ℕ) (hlo : 100121 ≤ n) (hhi : n ≤ 100140) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  interval_cases n
  · exact exists_100121
  · exact exists_100122
  · exact exists_100123
  · exact exists_100124
  · exact exists_100125
  · exact exists_100126
  · exact exists_100127
  · exact exists_100128
  · exact exists_100129
  · exact exists_100130
  · exact exists_100131
  · exact exists_100132
  · exact exists_100133
  · exact exists_100134
  · exact exists_100135
  · exact exists_100136
  · exact exists_100137
  · exact exists_100138
  · exact exists_100139
  · exact exists_100140
private theorem exists_block_100141_100150 (n : ℕ) (hlo : 100141 ≤ n) (hhi : n ≤ 100150) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  interval_cases n
  · exact exists_100141
  · exact exists_100142
  · exact exists_100143
  · exact exists_100144
  · exact exists_100145
  · exact exists_100146
  · exact exists_100147
  · exact exists_100148
  · exact exists_100149
  · exact exists_100150

private theorem exists_of_range (n : ℕ) (hn : 100000 < n) (hN : n ≤ 100150) :
    ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n := by
  rcases Nat.lt_or_ge n 100021 with h100021 | h100021
  · exact exists_block_100001_100020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h100021)
  rcases Nat.lt_or_ge n 100041 with h100041 | h100041
  · exact exists_block_100021_100040 n h100021 (Nat.lt_succ_iff.mp h100041)
  rcases Nat.lt_or_ge n 100061 with h100061 | h100061
  · exact exists_block_100041_100060 n h100041 (Nat.lt_succ_iff.mp h100061)
  rcases Nat.lt_or_ge n 100081 with h100081 | h100081
  · exact exists_block_100061_100080 n h100061 (Nat.lt_succ_iff.mp h100081)
  rcases Nat.lt_or_ge n 100101 with h100101 | h100101
  · exact exists_block_100081_100100 n h100081 (Nat.lt_succ_iff.mp h100101)
  rcases Nat.lt_or_ge n 100121 with h100121 | h100121
  · exact exists_block_100101_100120 n h100101 (Nat.lt_succ_iff.mp h100121)
  rcases Nat.lt_or_ge n 100141 with h100141 | h100141
  · exact exists_block_100121_100140 n h100121 (Nat.lt_succ_iff.mp h100141)
  exact exists_block_100141_100150 n h100141 hN

def H1 : Prop :=
  ∀ n : ℕ, 100000 < n → n ≤ 100150 → ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 100150 < n → n ≠ 76106 → ∃ x t : ℕ, (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ x + t * (t + 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a187785_R1.H2 := by
  intro h1 h2 n hn hne
  rcases Nat.lt_or_ge 100150 n with h | h
  · exact h2 n h hne
  · exact h1 n hn h

end OMA.R_oeis_a187785_R1_H2_R1
