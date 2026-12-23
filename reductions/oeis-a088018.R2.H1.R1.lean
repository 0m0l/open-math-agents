import OMAReductions.R_oeis_a088018_R2
import Mathlib

/-
  Every n with 100001 ≤ n ≤ 100150: if n % 2 = 0, a twin pair p, p + 2 lies in [n, 2n].
  The leftover is every n > 100150.
-/

namespace OMA.R_oeis_a088018_R2_H1_R1

private theorem exists_100001 (hm : 100001 % 2 = 0) : ∃ p : ℕ, 100001 ≤ p ∧ p + 2 ≤ 2 * 100001 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100002 (hm : 100002 % 2 = 0) : ∃ p : ℕ, 100002 ≤ p ∧ p + 2 ≤ 2 * 100002 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100003 (hm : 100003 % 2 = 0) : ∃ p : ℕ, 100003 ≤ p ∧ p + 2 ≤ 2 * 100003 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100004 (hm : 100004 % 2 = 0) : ∃ p : ℕ, 100004 ≤ p ∧ p + 2 ≤ 2 * 100004 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100005 (hm : 100005 % 2 = 0) : ∃ p : ℕ, 100005 ≤ p ∧ p + 2 ≤ 2 * 100005 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100006 (hm : 100006 % 2 = 0) : ∃ p : ℕ, 100006 ≤ p ∧ p + 2 ≤ 2 * 100006 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100007 (hm : 100007 % 2 = 0) : ∃ p : ℕ, 100007 ≤ p ∧ p + 2 ≤ 2 * 100007 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100008 (hm : 100008 % 2 = 0) : ∃ p : ℕ, 100008 ≤ p ∧ p + 2 ≤ 2 * 100008 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100009 (hm : 100009 % 2 = 0) : ∃ p : ℕ, 100009 ≤ p ∧ p + 2 ≤ 2 * 100009 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100010 (hm : 100010 % 2 = 0) : ∃ p : ℕ, 100010 ≤ p ∧ p + 2 ≤ 2 * 100010 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100011 (hm : 100011 % 2 = 0) : ∃ p : ℕ, 100011 ≤ p ∧ p + 2 ≤ 2 * 100011 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100012 (hm : 100012 % 2 = 0) : ∃ p : ℕ, 100012 ≤ p ∧ p + 2 ≤ 2 * 100012 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100013 (hm : 100013 % 2 = 0) : ∃ p : ℕ, 100013 ≤ p ∧ p + 2 ≤ 2 * 100013 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100014 (hm : 100014 % 2 = 0) : ∃ p : ℕ, 100014 ≤ p ∧ p + 2 ≤ 2 * 100014 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100015 (hm : 100015 % 2 = 0) : ∃ p : ℕ, 100015 ≤ p ∧ p + 2 ≤ 2 * 100015 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100016 (hm : 100016 % 2 = 0) : ∃ p : ℕ, 100016 ≤ p ∧ p + 2 ≤ 2 * 100016 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100017 (hm : 100017 % 2 = 0) : ∃ p : ℕ, 100017 ≤ p ∧ p + 2 ≤ 2 * 100017 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100018 (hm : 100018 % 2 = 0) : ∃ p : ℕ, 100018 ≤ p ∧ p + 2 ≤ 2 * 100018 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100019 (hm : 100019 % 2 = 0) : ∃ p : ℕ, 100019 ≤ p ∧ p + 2 ≤ 2 * 100019 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100020 (hm : 100020 % 2 = 0) : ∃ p : ℕ, 100020 ≤ p ∧ p + 2 ≤ 2 * 100020 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100021 (hm : 100021 % 2 = 0) : ∃ p : ℕ, 100021 ≤ p ∧ p + 2 ≤ 2 * 100021 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100022 (hm : 100022 % 2 = 0) : ∃ p : ℕ, 100022 ≤ p ∧ p + 2 ≤ 2 * 100022 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100023 (hm : 100023 % 2 = 0) : ∃ p : ℕ, 100023 ≤ p ∧ p + 2 ≤ 2 * 100023 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100024 (hm : 100024 % 2 = 0) : ∃ p : ℕ, 100024 ≤ p ∧ p + 2 ≤ 2 * 100024 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100025 (hm : 100025 % 2 = 0) : ∃ p : ℕ, 100025 ≤ p ∧ p + 2 ≤ 2 * 100025 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100026 (hm : 100026 % 2 = 0) : ∃ p : ℕ, 100026 ≤ p ∧ p + 2 ≤ 2 * 100026 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100027 (hm : 100027 % 2 = 0) : ∃ p : ℕ, 100027 ≤ p ∧ p + 2 ≤ 2 * 100027 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100028 (hm : 100028 % 2 = 0) : ∃ p : ℕ, 100028 ≤ p ∧ p + 2 ≤ 2 * 100028 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100029 (hm : 100029 % 2 = 0) : ∃ p : ℕ, 100029 ≤ p ∧ p + 2 ≤ 2 * 100029 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100030 (hm : 100030 % 2 = 0) : ∃ p : ℕ, 100030 ≤ p ∧ p + 2 ≤ 2 * 100030 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100031 (hm : 100031 % 2 = 0) : ∃ p : ℕ, 100031 ≤ p ∧ p + 2 ≤ 2 * 100031 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100032 (hm : 100032 % 2 = 0) : ∃ p : ℕ, 100032 ≤ p ∧ p + 2 ≤ 2 * 100032 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100033 (hm : 100033 % 2 = 0) : ∃ p : ℕ, 100033 ≤ p ∧ p + 2 ≤ 2 * 100033 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100034 (hm : 100034 % 2 = 0) : ∃ p : ℕ, 100034 ≤ p ∧ p + 2 ≤ 2 * 100034 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100035 (hm : 100035 % 2 = 0) : ∃ p : ℕ, 100035 ≤ p ∧ p + 2 ≤ 2 * 100035 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100036 (hm : 100036 % 2 = 0) : ∃ p : ℕ, 100036 ≤ p ∧ p + 2 ≤ 2 * 100036 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100037 (hm : 100037 % 2 = 0) : ∃ p : ℕ, 100037 ≤ p ∧ p + 2 ≤ 2 * 100037 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100038 (hm : 100038 % 2 = 0) : ∃ p : ℕ, 100038 ≤ p ∧ p + 2 ≤ 2 * 100038 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100039 (hm : 100039 % 2 = 0) : ∃ p : ℕ, 100039 ≤ p ∧ p + 2 ≤ 2 * 100039 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100040 (hm : 100040 % 2 = 0) : ∃ p : ℕ, 100040 ≤ p ∧ p + 2 ≤ 2 * 100040 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100041 (hm : 100041 % 2 = 0) : ∃ p : ℕ, 100041 ≤ p ∧ p + 2 ≤ 2 * 100041 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100042 (hm : 100042 % 2 = 0) : ∃ p : ℕ, 100042 ≤ p ∧ p + 2 ≤ 2 * 100042 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100043 (hm : 100043 % 2 = 0) : ∃ p : ℕ, 100043 ≤ p ∧ p + 2 ≤ 2 * 100043 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100044 (hm : 100044 % 2 = 0) : ∃ p : ℕ, 100044 ≤ p ∧ p + 2 ≤ 2 * 100044 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100045 (hm : 100045 % 2 = 0) : ∃ p : ℕ, 100045 ≤ p ∧ p + 2 ≤ 2 * 100045 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100046 (hm : 100046 % 2 = 0) : ∃ p : ℕ, 100046 ≤ p ∧ p + 2 ≤ 2 * 100046 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100047 (hm : 100047 % 2 = 0) : ∃ p : ℕ, 100047 ≤ p ∧ p + 2 ≤ 2 * 100047 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100048 (hm : 100048 % 2 = 0) : ∃ p : ℕ, 100048 ≤ p ∧ p + 2 ≤ 2 * 100048 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100049 (hm : 100049 % 2 = 0) : ∃ p : ℕ, 100049 ≤ p ∧ p + 2 ≤ 2 * 100049 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100050 (hm : 100050 % 2 = 0) : ∃ p : ℕ, 100050 ≤ p ∧ p + 2 ≤ 2 * 100050 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100051 (hm : 100051 % 2 = 0) : ∃ p : ℕ, 100051 ≤ p ∧ p + 2 ≤ 2 * 100051 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100052 (hm : 100052 % 2 = 0) : ∃ p : ℕ, 100052 ≤ p ∧ p + 2 ≤ 2 * 100052 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100053 (hm : 100053 % 2 = 0) : ∃ p : ℕ, 100053 ≤ p ∧ p + 2 ≤ 2 * 100053 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100054 (hm : 100054 % 2 = 0) : ∃ p : ℕ, 100054 ≤ p ∧ p + 2 ≤ 2 * 100054 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100055 (hm : 100055 % 2 = 0) : ∃ p : ℕ, 100055 ≤ p ∧ p + 2 ≤ 2 * 100055 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100056 (hm : 100056 % 2 = 0) : ∃ p : ℕ, 100056 ≤ p ∧ p + 2 ≤ 2 * 100056 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100057 (hm : 100057 % 2 = 0) : ∃ p : ℕ, 100057 ≤ p ∧ p + 2 ≤ 2 * 100057 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100058 (hm : 100058 % 2 = 0) : ∃ p : ℕ, 100058 ≤ p ∧ p + 2 ≤ 2 * 100058 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100059 (hm : 100059 % 2 = 0) : ∃ p : ℕ, 100059 ≤ p ∧ p + 2 ≤ 2 * 100059 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100060 (hm : 100060 % 2 = 0) : ∃ p : ℕ, 100060 ≤ p ∧ p + 2 ≤ 2 * 100060 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100061 (hm : 100061 % 2 = 0) : ∃ p : ℕ, 100061 ≤ p ∧ p + 2 ≤ 2 * 100061 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100062 (hm : 100062 % 2 = 0) : ∃ p : ℕ, 100062 ≤ p ∧ p + 2 ≤ 2 * 100062 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100063 (hm : 100063 % 2 = 0) : ∃ p : ℕ, 100063 ≤ p ∧ p + 2 ≤ 2 * 100063 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100064 (hm : 100064 % 2 = 0) : ∃ p : ℕ, 100064 ≤ p ∧ p + 2 ≤ 2 * 100064 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100065 (hm : 100065 % 2 = 0) : ∃ p : ℕ, 100065 ≤ p ∧ p + 2 ≤ 2 * 100065 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100066 (hm : 100066 % 2 = 0) : ∃ p : ℕ, 100066 ≤ p ∧ p + 2 ≤ 2 * 100066 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100067 (hm : 100067 % 2 = 0) : ∃ p : ℕ, 100067 ≤ p ∧ p + 2 ≤ 2 * 100067 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100068 (hm : 100068 % 2 = 0) : ∃ p : ℕ, 100068 ≤ p ∧ p + 2 ≤ 2 * 100068 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100069 (hm : 100069 % 2 = 0) : ∃ p : ℕ, 100069 ≤ p ∧ p + 2 ≤ 2 * 100069 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100070 (hm : 100070 % 2 = 0) : ∃ p : ℕ, 100070 ≤ p ∧ p + 2 ≤ 2 * 100070 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100071 (hm : 100071 % 2 = 0) : ∃ p : ℕ, 100071 ≤ p ∧ p + 2 ≤ 2 * 100071 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100072 (hm : 100072 % 2 = 0) : ∃ p : ℕ, 100072 ≤ p ∧ p + 2 ≤ 2 * 100072 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100073 (hm : 100073 % 2 = 0) : ∃ p : ℕ, 100073 ≤ p ∧ p + 2 ≤ 2 * 100073 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100074 (hm : 100074 % 2 = 0) : ∃ p : ℕ, 100074 ≤ p ∧ p + 2 ≤ 2 * 100074 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100075 (hm : 100075 % 2 = 0) : ∃ p : ℕ, 100075 ≤ p ∧ p + 2 ≤ 2 * 100075 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100076 (hm : 100076 % 2 = 0) : ∃ p : ℕ, 100076 ≤ p ∧ p + 2 ≤ 2 * 100076 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100077 (hm : 100077 % 2 = 0) : ∃ p : ℕ, 100077 ≤ p ∧ p + 2 ≤ 2 * 100077 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100078 (hm : 100078 % 2 = 0) : ∃ p : ℕ, 100078 ≤ p ∧ p + 2 ≤ 2 * 100078 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100079 (hm : 100079 % 2 = 0) : ∃ p : ℕ, 100079 ≤ p ∧ p + 2 ≤ 2 * 100079 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100080 (hm : 100080 % 2 = 0) : ∃ p : ℕ, 100080 ≤ p ∧ p + 2 ≤ 2 * 100080 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100081 (hm : 100081 % 2 = 0) : ∃ p : ℕ, 100081 ≤ p ∧ p + 2 ≤ 2 * 100081 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100082 (hm : 100082 % 2 = 0) : ∃ p : ℕ, 100082 ≤ p ∧ p + 2 ≤ 2 * 100082 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100083 (hm : 100083 % 2 = 0) : ∃ p : ℕ, 100083 ≤ p ∧ p + 2 ≤ 2 * 100083 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100084 (hm : 100084 % 2 = 0) : ∃ p : ℕ, 100084 ≤ p ∧ p + 2 ≤ 2 * 100084 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100085 (hm : 100085 % 2 = 0) : ∃ p : ℕ, 100085 ≤ p ∧ p + 2 ≤ 2 * 100085 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100086 (hm : 100086 % 2 = 0) : ∃ p : ℕ, 100086 ≤ p ∧ p + 2 ≤ 2 * 100086 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100087 (hm : 100087 % 2 = 0) : ∃ p : ℕ, 100087 ≤ p ∧ p + 2 ≤ 2 * 100087 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100088 (hm : 100088 % 2 = 0) : ∃ p : ℕ, 100088 ≤ p ∧ p + 2 ≤ 2 * 100088 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100089 (hm : 100089 % 2 = 0) : ∃ p : ℕ, 100089 ≤ p ∧ p + 2 ≤ 2 * 100089 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100090 (hm : 100090 % 2 = 0) : ∃ p : ℕ, 100090 ≤ p ∧ p + 2 ≤ 2 * 100090 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100091 (hm : 100091 % 2 = 0) : ∃ p : ℕ, 100091 ≤ p ∧ p + 2 ≤ 2 * 100091 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100092 (hm : 100092 % 2 = 0) : ∃ p : ℕ, 100092 ≤ p ∧ p + 2 ≤ 2 * 100092 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100093 (hm : 100093 % 2 = 0) : ∃ p : ℕ, 100093 ≤ p ∧ p + 2 ≤ 2 * 100093 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100094 (hm : 100094 % 2 = 0) : ∃ p : ℕ, 100094 ≤ p ∧ p + 2 ≤ 2 * 100094 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100095 (hm : 100095 % 2 = 0) : ∃ p : ℕ, 100095 ≤ p ∧ p + 2 ≤ 2 * 100095 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100096 (hm : 100096 % 2 = 0) : ∃ p : ℕ, 100096 ≤ p ∧ p + 2 ≤ 2 * 100096 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100097 (hm : 100097 % 2 = 0) : ∃ p : ℕ, 100097 ≤ p ∧ p + 2 ≤ 2 * 100097 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100098 (hm : 100098 % 2 = 0) : ∃ p : ℕ, 100098 ≤ p ∧ p + 2 ≤ 2 * 100098 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100099 (hm : 100099 % 2 = 0) : ∃ p : ℕ, 100099 ≤ p ∧ p + 2 ≤ 2 * 100099 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100100 (hm : 100100 % 2 = 0) : ∃ p : ℕ, 100100 ≤ p ∧ p + 2 ≤ 2 * 100100 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100101 (hm : 100101 % 2 = 0) : ∃ p : ℕ, 100101 ≤ p ∧ p + 2 ≤ 2 * 100101 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100102 (hm : 100102 % 2 = 0) : ∃ p : ℕ, 100102 ≤ p ∧ p + 2 ≤ 2 * 100102 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100103 (hm : 100103 % 2 = 0) : ∃ p : ℕ, 100103 ≤ p ∧ p + 2 ≤ 2 * 100103 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100104 (hm : 100104 % 2 = 0) : ∃ p : ℕ, 100104 ≤ p ∧ p + 2 ≤ 2 * 100104 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100105 (hm : 100105 % 2 = 0) : ∃ p : ℕ, 100105 ≤ p ∧ p + 2 ≤ 2 * 100105 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100106 (hm : 100106 % 2 = 0) : ∃ p : ℕ, 100106 ≤ p ∧ p + 2 ≤ 2 * 100106 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100107 (hm : 100107 % 2 = 0) : ∃ p : ℕ, 100107 ≤ p ∧ p + 2 ≤ 2 * 100107 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100108 (hm : 100108 % 2 = 0) : ∃ p : ℕ, 100108 ≤ p ∧ p + 2 ≤ 2 * 100108 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100109 (hm : 100109 % 2 = 0) : ∃ p : ℕ, 100109 ≤ p ∧ p + 2 ≤ 2 * 100109 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100110 (hm : 100110 % 2 = 0) : ∃ p : ℕ, 100110 ≤ p ∧ p + 2 ≤ 2 * 100110 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100111 (hm : 100111 % 2 = 0) : ∃ p : ℕ, 100111 ≤ p ∧ p + 2 ≤ 2 * 100111 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100112 (hm : 100112 % 2 = 0) : ∃ p : ℕ, 100112 ≤ p ∧ p + 2 ≤ 2 * 100112 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100113 (hm : 100113 % 2 = 0) : ∃ p : ℕ, 100113 ≤ p ∧ p + 2 ≤ 2 * 100113 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100114 (hm : 100114 % 2 = 0) : ∃ p : ℕ, 100114 ≤ p ∧ p + 2 ≤ 2 * 100114 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100115 (hm : 100115 % 2 = 0) : ∃ p : ℕ, 100115 ≤ p ∧ p + 2 ≤ 2 * 100115 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100116 (hm : 100116 % 2 = 0) : ∃ p : ℕ, 100116 ≤ p ∧ p + 2 ≤ 2 * 100116 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100117 (hm : 100117 % 2 = 0) : ∃ p : ℕ, 100117 ≤ p ∧ p + 2 ≤ 2 * 100117 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100118 (hm : 100118 % 2 = 0) : ∃ p : ℕ, 100118 ≤ p ∧ p + 2 ≤ 2 * 100118 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100119 (hm : 100119 % 2 = 0) : ∃ p : ℕ, 100119 ≤ p ∧ p + 2 ≤ 2 * 100119 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100120 (hm : 100120 % 2 = 0) : ∃ p : ℕ, 100120 ≤ p ∧ p + 2 ≤ 2 * 100120 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100121 (hm : 100121 % 2 = 0) : ∃ p : ℕ, 100121 ≤ p ∧ p + 2 ≤ 2 * 100121 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100122 (hm : 100122 % 2 = 0) : ∃ p : ℕ, 100122 ≤ p ∧ p + 2 ≤ 2 * 100122 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100123 (hm : 100123 % 2 = 0) : ∃ p : ℕ, 100123 ≤ p ∧ p + 2 ≤ 2 * 100123 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100124 (hm : 100124 % 2 = 0) : ∃ p : ℕ, 100124 ≤ p ∧ p + 2 ≤ 2 * 100124 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100125 (hm : 100125 % 2 = 0) : ∃ p : ℕ, 100125 ≤ p ∧ p + 2 ≤ 2 * 100125 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100126 (hm : 100126 % 2 = 0) : ∃ p : ℕ, 100126 ≤ p ∧ p + 2 ≤ 2 * 100126 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100127 (hm : 100127 % 2 = 0) : ∃ p : ℕ, 100127 ≤ p ∧ p + 2 ≤ 2 * 100127 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100128 (hm : 100128 % 2 = 0) : ∃ p : ℕ, 100128 ≤ p ∧ p + 2 ≤ 2 * 100128 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100129 (hm : 100129 % 2 = 0) : ∃ p : ℕ, 100129 ≤ p ∧ p + 2 ≤ 2 * 100129 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100130 (hm : 100130 % 2 = 0) : ∃ p : ℕ, 100130 ≤ p ∧ p + 2 ≤ 2 * 100130 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100131 (hm : 100131 % 2 = 0) : ∃ p : ℕ, 100131 ≤ p ∧ p + 2 ≤ 2 * 100131 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100132 (hm : 100132 % 2 = 0) : ∃ p : ℕ, 100132 ≤ p ∧ p + 2 ≤ 2 * 100132 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100133 (hm : 100133 % 2 = 0) : ∃ p : ℕ, 100133 ≤ p ∧ p + 2 ≤ 2 * 100133 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100134 (hm : 100134 % 2 = 0) : ∃ p : ℕ, 100134 ≤ p ∧ p + 2 ≤ 2 * 100134 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100135 (hm : 100135 % 2 = 0) : ∃ p : ℕ, 100135 ≤ p ∧ p + 2 ≤ 2 * 100135 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100136 (hm : 100136 % 2 = 0) : ∃ p : ℕ, 100136 ≤ p ∧ p + 2 ≤ 2 * 100136 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100137 (hm : 100137 % 2 = 0) : ∃ p : ℕ, 100137 ≤ p ∧ p + 2 ≤ 2 * 100137 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100138 (hm : 100138 % 2 = 0) : ∃ p : ℕ, 100138 ≤ p ∧ p + 2 ≤ 2 * 100138 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100139 (hm : 100139 % 2 = 0) : ∃ p : ℕ, 100139 ≤ p ∧ p + 2 ≤ 2 * 100139 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100140 (hm : 100140 % 2 = 0) : ∃ p : ℕ, 100140 ≤ p ∧ p + 2 ≤ 2 * 100140 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100141 (hm : 100141 % 2 = 0) : ∃ p : ℕ, 100141 ≤ p ∧ p + 2 ≤ 2 * 100141 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100142 (hm : 100142 % 2 = 0) : ∃ p : ℕ, 100142 ≤ p ∧ p + 2 ≤ 2 * 100142 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100143 (hm : 100143 % 2 = 0) : ∃ p : ℕ, 100143 ≤ p ∧ p + 2 ≤ 2 * 100143 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100144 (hm : 100144 % 2 = 0) : ∃ p : ℕ, 100144 ≤ p ∧ p + 2 ≤ 2 * 100144 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100145 (hm : 100145 % 2 = 0) : ∃ p : ℕ, 100145 ≤ p ∧ p + 2 ≤ 2 * 100145 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100146 (hm : 100146 % 2 = 0) : ∃ p : ℕ, 100146 ≤ p ∧ p + 2 ≤ 2 * 100146 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100147 (hm : 100147 % 2 = 0) : ∃ p : ℕ, 100147 ≤ p ∧ p + 2 ≤ 2 * 100147 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100148 (hm : 100148 % 2 = 0) : ∃ p : ℕ, 100148 ≤ p ∧ p + 2 ≤ 2 * 100148 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100149 (hm : 100149 % 2 = 0) : ∃ p : ℕ, 100149 ≤ p ∧ p + 2 ≤ 2 * 100149 ∧ p.Prime ∧ (p + 2).Prime :=
  absurd hm (by decide)
private theorem exists_100150 (hm : 100150 % 2 = 0) : ∃ p : ℕ, 100150 ≤ p ∧ p + 2 ≤ 2 * 100150 ∧ p.Prime ∧ (p + 2).Prime :=
  ⟨100151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_100001_100020 (n : ℕ) (hlo : 100001 ≤ n) (hhi : n ≤ 100020) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact exists_100001 hm
  · exact exists_100002 hm
  · exact exists_100003 hm
  · exact exists_100004 hm
  · exact exists_100005 hm
  · exact exists_100006 hm
  · exact exists_100007 hm
  · exact exists_100008 hm
  · exact exists_100009 hm
  · exact exists_100010 hm
  · exact exists_100011 hm
  · exact exists_100012 hm
  · exact exists_100013 hm
  · exact exists_100014 hm
  · exact exists_100015 hm
  · exact exists_100016 hm
  · exact exists_100017 hm
  · exact exists_100018 hm
  · exact exists_100019 hm
  · exact exists_100020 hm
private theorem exists_block_100021_100040 (n : ℕ) (hlo : 100021 ≤ n) (hhi : n ≤ 100040) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact exists_100021 hm
  · exact exists_100022 hm
  · exact exists_100023 hm
  · exact exists_100024 hm
  · exact exists_100025 hm
  · exact exists_100026 hm
  · exact exists_100027 hm
  · exact exists_100028 hm
  · exact exists_100029 hm
  · exact exists_100030 hm
  · exact exists_100031 hm
  · exact exists_100032 hm
  · exact exists_100033 hm
  · exact exists_100034 hm
  · exact exists_100035 hm
  · exact exists_100036 hm
  · exact exists_100037 hm
  · exact exists_100038 hm
  · exact exists_100039 hm
  · exact exists_100040 hm
private theorem exists_block_100041_100060 (n : ℕ) (hlo : 100041 ≤ n) (hhi : n ≤ 100060) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact exists_100041 hm
  · exact exists_100042 hm
  · exact exists_100043 hm
  · exact exists_100044 hm
  · exact exists_100045 hm
  · exact exists_100046 hm
  · exact exists_100047 hm
  · exact exists_100048 hm
  · exact exists_100049 hm
  · exact exists_100050 hm
  · exact exists_100051 hm
  · exact exists_100052 hm
  · exact exists_100053 hm
  · exact exists_100054 hm
  · exact exists_100055 hm
  · exact exists_100056 hm
  · exact exists_100057 hm
  · exact exists_100058 hm
  · exact exists_100059 hm
  · exact exists_100060 hm
private theorem exists_block_100061_100080 (n : ℕ) (hlo : 100061 ≤ n) (hhi : n ≤ 100080) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact exists_100061 hm
  · exact exists_100062 hm
  · exact exists_100063 hm
  · exact exists_100064 hm
  · exact exists_100065 hm
  · exact exists_100066 hm
  · exact exists_100067 hm
  · exact exists_100068 hm
  · exact exists_100069 hm
  · exact exists_100070 hm
  · exact exists_100071 hm
  · exact exists_100072 hm
  · exact exists_100073 hm
  · exact exists_100074 hm
  · exact exists_100075 hm
  · exact exists_100076 hm
  · exact exists_100077 hm
  · exact exists_100078 hm
  · exact exists_100079 hm
  · exact exists_100080 hm
private theorem exists_block_100081_100100 (n : ℕ) (hlo : 100081 ≤ n) (hhi : n ≤ 100100) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact exists_100081 hm
  · exact exists_100082 hm
  · exact exists_100083 hm
  · exact exists_100084 hm
  · exact exists_100085 hm
  · exact exists_100086 hm
  · exact exists_100087 hm
  · exact exists_100088 hm
  · exact exists_100089 hm
  · exact exists_100090 hm
  · exact exists_100091 hm
  · exact exists_100092 hm
  · exact exists_100093 hm
  · exact exists_100094 hm
  · exact exists_100095 hm
  · exact exists_100096 hm
  · exact exists_100097 hm
  · exact exists_100098 hm
  · exact exists_100099 hm
  · exact exists_100100 hm
private theorem exists_block_100101_100120 (n : ℕ) (hlo : 100101 ≤ n) (hhi : n ≤ 100120) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact exists_100101 hm
  · exact exists_100102 hm
  · exact exists_100103 hm
  · exact exists_100104 hm
  · exact exists_100105 hm
  · exact exists_100106 hm
  · exact exists_100107 hm
  · exact exists_100108 hm
  · exact exists_100109 hm
  · exact exists_100110 hm
  · exact exists_100111 hm
  · exact exists_100112 hm
  · exact exists_100113 hm
  · exact exists_100114 hm
  · exact exists_100115 hm
  · exact exists_100116 hm
  · exact exists_100117 hm
  · exact exists_100118 hm
  · exact exists_100119 hm
  · exact exists_100120 hm
private theorem exists_block_100121_100140 (n : ℕ) (hlo : 100121 ≤ n) (hhi : n ≤ 100140) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact exists_100121 hm
  · exact exists_100122 hm
  · exact exists_100123 hm
  · exact exists_100124 hm
  · exact exists_100125 hm
  · exact exists_100126 hm
  · exact exists_100127 hm
  · exact exists_100128 hm
  · exact exists_100129 hm
  · exact exists_100130 hm
  · exact exists_100131 hm
  · exact exists_100132 hm
  · exact exists_100133 hm
  · exact exists_100134 hm
  · exact exists_100135 hm
  · exact exists_100136 hm
  · exact exists_100137 hm
  · exact exists_100138 hm
  · exact exists_100139 hm
  · exact exists_100140 hm
private theorem exists_block_100141_100150 (n : ℕ) (hlo : 100141 ≤ n) (hhi : n ≤ 100150) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact exists_100141 hm
  · exact exists_100142 hm
  · exact exists_100143 hm
  · exact exists_100144 hm
  · exact exists_100145 hm
  · exact exists_100146 hm
  · exact exists_100147 hm
  · exact exists_100148 hm
  · exact exists_100149 hm
  · exact exists_100150 hm

private theorem exists_of_range (n : ℕ) (hn : 100000 < n) (hN : n ≤ 100150) (hm : n % 2 = 0) :
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime := by
  rcases Nat.lt_or_ge n 100021 with h100021 | h100021
  · exact exists_block_100001_100020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h100021) hm
  rcases Nat.lt_or_ge n 100041 with h100041 | h100041
  · exact exists_block_100021_100040 n h100021 (Nat.lt_succ_iff.mp h100041) hm
  rcases Nat.lt_or_ge n 100061 with h100061 | h100061
  · exact exists_block_100041_100060 n h100041 (Nat.lt_succ_iff.mp h100061) hm
  rcases Nat.lt_or_ge n 100081 with h100081 | h100081
  · exact exists_block_100061_100080 n h100061 (Nat.lt_succ_iff.mp h100081) hm
  rcases Nat.lt_or_ge n 100101 with h100101 | h100101
  · exact exists_block_100081_100100 n h100081 (Nat.lt_succ_iff.mp h100101) hm
  rcases Nat.lt_or_ge n 100121 with h100121 | h100121
  · exact exists_block_100101_100120 n h100101 (Nat.lt_succ_iff.mp h100121) hm
  rcases Nat.lt_or_ge n 100141 with h100141 | h100141
  · exact exists_block_100121_100140 n h100121 (Nat.lt_succ_iff.mp h100141) hm
  exact exists_block_100141_100150 n h100141 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 100000 < n → n ≤ 100150 → n % 2 = 0 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 100150 < n → n % 2 = 0 → ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a088018_R2.H1 := by
  intro h1 h2 n hl hm
  rcases Nat.lt_or_ge 100150 n with h | h
  · exact h2 n h hm
  · exact h1 n hl h hm

end OMA.R_oeis_a088018_R2_H1_R1
