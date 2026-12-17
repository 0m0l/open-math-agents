import OMAStatements.S_oeis_a256862

/-!
# A256862 reduction: finite range up to 1500 plus a tail

Every orbit from a start `s` with `1 ≤ s ≤ 1500` is followed explicitly, term by term,
using the defining minimality of `next` (proved here), down to a common value
with the orbit of `1`. What remains is the tail `s > 1500`, split by parity.
-/

namespace OMA.R_oeis_a256862_R1

open OMA.S_oeis_a256862

lemma next_eq {x y : ℕ} (hxy : x < y) (hp : (2 * x + y).Prime)
    (hmin : ∀ z, x < z → z < y → ¬ (2 * x + z).Prime) : next x = y := by
  have hne : ({y : ℕ | x < y ∧ (2 * x + y).Prime} : Set ℕ).Nonempty := ⟨y, hxy, hp⟩
  have hle : next x ≤ y := Nat.sInf_le ⟨hxy, hp⟩
  have hmem : next x ∈ {y : ℕ | x < y ∧ (2 * x + y).Prime} := Nat.sInf_mem hne
  rcases hmem with ⟨h1, h2⟩
  by_contra hc
  have hlt : next x < y := lt_of_le_of_ne hle hc
  exact hmin (next x) h1 hlt h2

lemma itstep (k x : ℕ) : next^[k + 1] x = next (next^[k] x) :=
  Function.iterate_succ_apply' next k x

lemma it0 (x : ℕ) : next^[0] x = x := rfl

lemma nx1 : next 1 = 3 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx2 : next 2 = 3 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx3 : next 3 = 5 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx4 : next 4 = 5 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx5 : next 5 = 7 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx6 : next 6 = 7 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx7 : next 7 = 9 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx8 : next 8 = 13 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx9 : next 9 = 11 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx10 : next 10 = 11 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx11 : next 11 = 15 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx12 : next 12 = 13 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx13 : next 13 = 15 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx14 : next 14 = 15 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx15 : next 15 = 17 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx16 : next 16 = 21 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx17 : next 17 = 19 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx18 : next 18 = 23 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx19 : next 19 = 21 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx20 : next 20 = 21 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx21 : next 21 = 25 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx22 : next 22 = 23 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx23 : next 23 = 25 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx24 : next 24 = 25 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx25 : next 25 = 29 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx26 : next 26 = 27 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx27 : next 27 = 29 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx28 : next 28 = 33 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx29 : next 29 = 31 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx30 : next 30 = 37 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx31 : next 31 = 35 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx32 : next 32 = 33 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx33 : next 33 = 35 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx34 : next 34 = 35 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx35 : next 35 = 37 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx36 : next 36 = 37 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx37 : next 37 = 39 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx38 : next 38 = 51 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx39 : next 39 = 49 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx40 : next 40 = 47 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx41 : next 41 = 45 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx42 : next 42 = 43 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx43 : next 43 = 45 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx44 : next 44 = 49 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx45 : next 45 = 47 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx46 : next 46 = 47 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx47 : next 47 = 55 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx48 : next 48 = 53 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx49 : next 49 = 51 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx50 : next 50 = 51 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx51 : next 51 = 55 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx52 : next 52 = 53 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx53 : next 53 = 57 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx54 : next 54 = 55 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx55 : next 55 = 57 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx56 : next 56 = 61 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx57 : next 57 = 59 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx58 : next 58 = 63 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx59 : next 59 = 61 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx60 : next 60 = 61 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx61 : next 61 = 69 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx62 : next 62 = 67 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx63 : next 63 = 65 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx64 : next 64 = 65 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx65 : next 65 = 67 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx66 : next 66 = 67 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx67 : next 67 = 77 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx68 : next 68 = 75 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx69 : next 69 = 73 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx70 : next 70 = 71 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx71 : next 71 = 81 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx72 : next 72 = 79 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx73 : next 73 = 77 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx74 : next 74 = 75 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx75 : next 75 = 77 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx76 : next 76 = 77 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx77 : next 77 = 79 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx78 : next 78 = 83 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx79 : next 79 = 81 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx80 : next 80 = 81 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx81 : next 81 = 89 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx82 : next 82 = 87 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx83 : next 83 = 85 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx84 : next 84 = 89 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx85 : next 85 = 87 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx86 : next 86 = 91 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx87 : next 87 = 89 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx88 : next 88 = 93 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx89 : next 89 = 91 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx90 : next 90 = 91 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx91 : next 91 = 95 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx92 : next 92 = 93 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx93 : next 93 = 95 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx94 : next 94 = 95 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx95 : next 95 = 103 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx96 : next 96 = 101 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx97 : next 97 = 99 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx98 : next 98 = 111 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx99 : next 99 = 109 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx100 : next 100 = 107 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx101 : next 101 = 105 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx102 : next 102 = 103 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx103 : next 103 = 105 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx104 : next 104 = 105 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx105 : next 105 = 107 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx106 : next 106 = 119 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx107 : next 107 = 117 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx108 : next 108 = 115 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx109 : next 109 = 113 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx110 : next 110 = 111 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx111 : next 111 = 115 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx112 : next 112 = 113 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx113 : next 113 = 121 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx114 : next 114 = 119 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx115 : next 115 = 117 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx116 : next 116 = 117 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx117 : next 117 = 119 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx118 : next 118 = 123 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx119 : next 119 = 121 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx120 : next 120 = 127 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx121 : next 121 = 125 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx122 : next 122 = 123 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx123 : next 123 = 127 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx124 : next 124 = 125 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx125 : next 125 = 129 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx126 : next 126 = 127 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx127 : next 127 = 129 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx128 : next 128 = 133 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx129 : next 129 = 131 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx130 : next 130 = 137 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx131 : next 131 = 135 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx132 : next 132 = 133 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx133 : next 133 = 135 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx134 : next 134 = 141 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx135 : next 135 = 139 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx136 : next 136 = 137 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx137 : next 137 = 145 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx138 : next 138 = 143 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx139 : next 139 = 141 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx140 : next 140 = 141 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx141 : next 141 = 149 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx142 : next 142 = 147 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx143 : next 143 = 145 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx144 : next 144 = 145 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx145 : next 145 = 149 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx146 : next 146 = 147 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx147 : next 147 = 149 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx148 : next 148 = 153 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx149 : next 149 = 151 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx150 : next 150 = 157 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx151 : next 151 = 155 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx152 : next 152 = 153 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx153 : next 153 = 155 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx154 : next 154 = 155 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx155 : next 155 = 157 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx156 : next 156 = 167 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx157 : next 157 = 165 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx158 : next 158 = 163 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx159 : next 159 = 161 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx160 : next 160 = 167 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx161 : next 161 = 165 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx162 : next 162 = 163 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx163 : next 163 = 165 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx164 : next 164 = 171 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx165 : next 165 = 169 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx166 : next 166 = 167 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx167 : next 167 = 169 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx168 : next 168 = 173 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx169 : next 169 = 171 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx170 : next 170 = 181 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx171 : next 171 = 179 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx172 : next 172 = 177 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx173 : next 173 = 175 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx174 : next 174 = 175 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx175 : next 175 = 191 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx176 : next 176 = 189 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx177 : next 177 = 187 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx178 : next 178 = 185 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx179 : next 179 = 183 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx180 : next 180 = 181 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx181 : next 181 = 185 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx182 : next 182 = 183 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx183 : next 183 = 191 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx184 : next 184 = 189 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx185 : next 185 = 187 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx186 : next 186 = 191 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx187 : next 187 = 189 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx188 : next 188 = 193 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx189 : next 189 = 191 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx190 : next 190 = 191 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx191 : next 191 = 195 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx192 : next 192 = 193 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx193 : next 193 = 201 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx194 : next 194 = 199 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx195 : next 195 = 197 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx196 : next 196 = 201 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx197 : next 197 = 199 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx198 : next 198 = 203 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx199 : next 199 = 201 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx200 : next 200 = 201 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx201 : next 201 = 205 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx202 : next 202 = 203 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx203 : next 203 = 207 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx204 : next 204 = 205 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx205 : next 205 = 207 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx206 : next 206 = 207 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx207 : next 207 = 217 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx208 : next 208 = 215 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx209 : next 209 = 213 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx210 : next 210 = 211 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx211 : next 211 = 219 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx212 : next 212 = 217 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx213 : next 213 = 215 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx214 : next 214 = 215 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx215 : next 215 = 217 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx216 : next 216 = 221 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx217 : next 217 = 219 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx218 : next 218 = 223 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx219 : next 219 = 221 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx220 : next 220 = 221 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx221 : next 221 = 231 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx222 : next 222 = 229 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx223 : next 223 = 227 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx224 : next 224 = 225 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx225 : next 225 = 227 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx226 : next 226 = 231 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx227 : next 227 = 229 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx228 : next 228 = 235 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx229 : next 229 = 233 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx230 : next 230 = 231 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx231 : next 231 = 239 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx232 : next 232 = 237 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx233 : next 233 = 235 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx234 : next 234 = 241 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx235 : next 235 = 239 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx236 : next 236 = 237 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx237 : next 237 = 245 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx238 : next 238 = 243 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx239 : next 239 = 241 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx240 : next 240 = 247 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx241 : next 241 = 245 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx242 : next 242 = 243 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx243 : next 243 = 247 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx244 : next 244 = 245 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx245 : next 245 = 249 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx246 : next 246 = 247 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx247 : next 247 = 249 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx248 : next 248 = 255 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx249 : next 249 = 253 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx250 : next 250 = 251 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx251 : next 251 = 255 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx252 : next 252 = 253 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx253 : next 253 = 255 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx254 : next 254 = 261 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx255 : next 255 = 259 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx256 : next 256 = 257 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx257 : next 257 = 259 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx258 : next 258 = 271 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx259 : next 259 = 269 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx260 : next 260 = 267 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx261 : next 261 = 265 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx262 : next 262 = 263 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx263 : next 263 = 271 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx264 : next 264 = 269 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx265 : next 265 = 267 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx266 : next 266 = 277 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx267 : next 267 = 275 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx268 : next 268 = 273 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx269 : next 269 = 271 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx270 : next 270 = 271 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx271 : next 271 = 279 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx272 : next 272 = 277 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx273 : next 273 = 275 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx274 : next 274 = 275 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx275 : next 275 = 277 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx276 : next 276 = 277 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx277 : next 277 = 285 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx278 : next 278 = 283 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx279 : next 279 = 281 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx280 : next 280 = 293 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx281 : next 281 = 291 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx282 : next 282 = 289 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx283 : next 283 = 287 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx284 : next 284 = 285 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx285 : next 285 = 287 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx286 : next 286 = 287 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx287 : next 287 = 289 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx288 : next 288 = 301 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx289 : next 289 = 299 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx290 : next 290 = 297 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx291 : next 291 = 295 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx292 : next 292 = 293 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx293 : next 293 = 295 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx294 : next 294 = 295 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx295 : next 295 = 297 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx296 : next 296 = 315 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx297 : next 297 = 313 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx298 : next 298 = 311 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx299 : next 299 = 309 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx300 : next 300 = 307 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx301 : next 301 = 305 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx302 : next 302 = 303 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx303 : next 303 = 305 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx304 : next 304 = 311 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx305 : next 305 = 309 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx306 : next 306 = 307 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx307 : next 307 = 315 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx308 : next 308 = 313 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx309 : next 309 = 311 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx310 : next 310 = 317 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx311 : next 311 = 315 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx312 : next 312 = 313 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx313 : next 313 = 315 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx314 : next 314 = 319 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx315 : next 315 = 317 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx316 : next 316 = 321 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx317 : next 317 = 319 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx318 : next 318 = 331 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx319 : next 319 = 329 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx320 : next 320 = 327 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx321 : next 321 = 325 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx322 : next 322 = 323 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx323 : next 323 = 325 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx324 : next 324 = 329 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx325 : next 325 = 327 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx326 : next 326 = 331 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx327 : next 327 = 329 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx328 : next 328 = 335 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx329 : next 329 = 333 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx330 : next 330 = 331 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx331 : next 331 = 335 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx332 : next 332 = 333 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx333 : next 333 = 343 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx334 : next 334 = 341 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx335 : next 335 = 339 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx336 : next 336 = 337 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx337 : next 337 = 339 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx338 : next 338 = 343 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx339 : next 339 = 341 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx340 : next 340 = 341 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx341 : next 341 = 349 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx342 : next 342 = 347 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx343 : next 343 = 345 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx344 : next 344 = 345 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx345 : next 345 = 349 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx346 : next 346 = 347 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx347 : next 347 = 355 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx348 : next 348 = 353 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx349 : next 349 = 351 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx350 : next 350 = 351 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx351 : next 351 = 359 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx352 : next 352 = 357 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx353 : next 353 = 355 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx354 : next 354 = 355 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx355 : next 355 = 359 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx356 : next 356 = 357 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx357 : next 357 = 373 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx358 : next 358 = 371 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx359 : next 359 = 369 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx360 : next 360 = 367 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx361 : next 361 = 365 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx362 : next 362 = 363 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx363 : next 363 = 365 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx364 : next 364 = 365 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx365 : next 365 = 367 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx366 : next 366 = 371 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx367 : next 367 = 369 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx368 : next 368 = 373 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx369 : next 369 = 371 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx370 : next 370 = 377 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx371 : next 371 = 375 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx372 : next 372 = 373 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx373 : next 373 = 377 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx374 : next 374 = 375 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx375 : next 375 = 379 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx376 : next 376 = 377 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx377 : next 377 = 397 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx378 : next 378 = 395 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx379 : next 379 = 393 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx380 : next 380 = 391 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx381 : next 381 = 389 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx382 : next 382 = 387 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx383 : next 383 = 385 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx384 : next 384 = 385 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx385 : next 385 = 393 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx386 : next 386 = 391 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx387 : next 387 = 389 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx388 : next 388 = 395 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx389 : next 389 = 393 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx390 : next 390 = 391 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx391 : next 391 = 399 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx392 : next 392 = 397 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx393 : next 393 = 395 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx394 : next 394 = 399 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx395 : next 395 = 397 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx396 : next 396 = 401 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx397 : next 397 = 399 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx398 : next 398 = 405 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx399 : next 399 = 403 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx400 : next 400 = 401 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx401 : next 401 = 411 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx402 : next 402 = 409 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx403 : next 403 = 407 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx404 : next 404 = 405 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx405 : next 405 = 407 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx406 : next 406 = 411 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx407 : next 407 = 409 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx408 : next 408 = 413 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx409 : next 409 = 411 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx410 : next 410 = 411 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx411 : next 411 = 415 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx412 : next 412 = 413 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx413 : next 413 = 423 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx414 : next 414 = 421 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx415 : next 415 = 419 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx416 : next 416 = 417 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx417 : next 417 = 425 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx418 : next 418 = 423 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx419 : next 419 = 421 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx420 : next 420 = 437 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx421 : next 421 = 435 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx422 : next 422 = 433 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx423 : next 423 = 431 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx424 : next 424 = 429 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx425 : next 425 = 427 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx426 : next 426 = 427 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx427 : next 427 = 429 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx428 : next 428 = 433 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx429 : next 429 = 431 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx430 : next 430 = 431 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx431 : next 431 = 435 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx432 : next 432 = 433 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx433 : next 433 = 435 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx434 : next 434 = 435 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx435 : next 435 = 437 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx436 : next 436 = 447 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx437 : next 437 = 445 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx438 : next 438 = 443 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx439 : next 439 = 441 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx440 : next 440 = 441 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx441 : next 441 = 445 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx442 : next 442 = 443 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx443 : next 443 = 475 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx444 : next 444 = 473 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx445 : next 445 = 471 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx446 : next 446 = 469 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx447 : next 447 = 467 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx448 : next 448 = 465 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx449 : next 449 = 463 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx450 : next 450 = 461 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx451 : next 451 = 459 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx452 : next 452 = 457 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx453 : next 453 = 455 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx454 : next 454 = 459 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx455 : next 455 = 457 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx456 : next 456 = 461 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx457 : next 457 = 459 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx458 : next 458 = 465 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx459 : next 459 = 463 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx460 : next 460 = 461 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx461 : next 461 = 477 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx462 : next 462 = 475 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx463 : next 463 = 473 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx464 : next 464 = 471 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx465 : next 465 = 469 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx466 : next 466 = 467 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx467 : next 467 = 475 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx468 : next 468 = 473 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx469 : next 469 = 471 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx470 : next 470 = 483 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx471 : next 471 = 481 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx472 : next 472 = 479 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx473 : next 473 = 477 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx474 : next 474 = 475 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx475 : next 475 = 477 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx476 : next 476 = 477 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx477 : next 477 = 479 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx478 : next 478 = 483 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx479 : next 479 = 481 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx480 : next 480 = 487 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx481 : next 481 = 485 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx482 : next 482 = 483 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx483 : next 483 = 485 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx484 : next 484 = 485 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx485 : next 485 = 489 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx486 : next 486 = 487 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx487 : next 487 = 497 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx488 : next 488 = 495 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx489 : next 489 = 493 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx490 : next 490 = 491 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx491 : next 491 = 499 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx492 : next 492 = 497 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx493 : next 493 = 495 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx494 : next 494 = 495 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx495 : next 495 = 497 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx496 : next 496 = 497 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx497 : next 497 = 499 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx498 : next 498 = 503 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx499 : next 499 = 501 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx500 : next 500 = 511 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx501 : next 501 = 509 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx502 : next 502 = 507 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx503 : next 503 = 505 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx504 : next 504 = 515 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx505 : next 505 = 513 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx506 : next 506 = 511 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx507 : next 507 = 509 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx508 : next 508 = 515 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx509 : next 509 = 513 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx510 : next 510 = 511 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx511 : next 511 = 521 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx512 : next 512 = 519 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx513 : next 513 = 517 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx514 : next 514 = 515 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx515 : next 515 = 519 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx516 : next 516 = 517 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx517 : next 517 = 519 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx518 : next 518 = 523 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx519 : next 519 = 521 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx520 : next 520 = 527 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx521 : next 521 = 525 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx522 : next 522 = 523 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx523 : next 523 = 525 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx524 : next 524 = 531 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx525 : next 525 = 529 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx526 : next 526 = 527 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx527 : next 527 = 529 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx528 : next 528 = 541 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx529 : next 529 = 539 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx530 : next 530 = 537 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx531 : next 531 = 535 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx532 : next 532 = 533 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx533 : next 533 = 535 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx534 : next 534 = 539 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx535 : next 535 = 537 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx536 : next 536 = 537 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx537 : next 537 = 539 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx538 : next 538 = 543 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx539 : next 539 = 541 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx540 : next 540 = 541 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx541 : next 541 = 545 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx542 : next 542 = 543 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx543 : next 543 = 551 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx544 : next 544 = 549 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx545 : next 545 = 547 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx546 : next 546 = 565 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx547 : next 547 = 563 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx548 : next 548 = 561 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx549 : next 549 = 559 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx550 : next 550 = 557 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx551 : next 551 = 555 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx552 : next 552 = 553 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx553 : next 553 = 557 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx554 : next 554 = 555 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx555 : next 555 = 557 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx556 : next 556 = 557 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx557 : next 557 = 579 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx558 : next 558 = 577 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx559 : next 559 = 575 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx560 : next 560 = 573 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx561 : next 561 = 571 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx562 : next 562 = 569 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx563 : next 563 = 567 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx564 : next 564 = 565 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx565 : next 565 = 567 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx566 : next 566 = 567 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx567 : next 567 = 575 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx568 : next 568 = 573 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx569 : next 569 = 571 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx570 : next 570 = 581 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx571 : next 571 = 579 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx572 : next 572 = 577 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx573 : next 573 = 575 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx574 : next 574 = 575 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx575 : next 575 = 583 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx576 : next 576 = 581 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx577 : next 577 = 579 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx578 : next 578 = 585 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx579 : next 579 = 583 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx580 : next 580 = 581 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx581 : next 581 = 585 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx582 : next 582 = 583 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx583 : next 583 = 587 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx584 : next 584 = 585 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx585 : next 585 = 589 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx586 : next 586 = 587 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx587 : next 587 = 603 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx588 : next 588 = 601 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx589 : next 589 = 599 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx590 : next 590 = 597 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx591 : next 591 = 595 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx592 : next 592 = 593 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx593 : next 593 = 597 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx594 : next 594 = 595 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx595 : next 595 = 597 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx596 : next 596 = 597 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx597 : next 597 = 607 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx598 : next 598 = 605 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx599 : next 599 = 603 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx600 : next 600 = 601 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx601 : next 601 = 609 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx602 : next 602 = 607 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx603 : next 603 = 605 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx604 : next 604 = 615 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx605 : next 605 = 613 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx606 : next 606 = 611 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx607 : next 607 = 609 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx608 : next 608 = 615 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx609 : next 609 = 613 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx610 : next 610 = 611 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx611 : next 611 = 625 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx612 : next 612 = 623 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx613 : next 613 = 621 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx614 : next 614 = 619 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx615 : next 615 = 617 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx616 : next 616 = 629 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx617 : next 617 = 627 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx618 : next 618 = 625 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx619 : next 619 = 623 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx620 : next 620 = 621 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx621 : next 621 = 625 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx622 : next 622 = 623 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx623 : next 623 = 625 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx624 : next 624 = 625 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx625 : next 625 = 627 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx626 : next 626 = 627 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx627 : next 627 = 635 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx628 : next 628 = 633 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx629 : next 629 = 631 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx630 : next 630 = 641 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx631 : next 631 = 639 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx632 : next 632 = 637 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx633 : next 633 = 635 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx634 : next 634 = 639 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx635 : next 635 = 637 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx636 : next 636 = 641 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx637 : next 637 = 639 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx638 : next 638 = 655 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx639 : next 639 = 653 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx640 : next 640 = 651 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx641 : next 641 = 649 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx642 : next 642 = 647 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx643 : next 643 = 645 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx644 : next 644 = 645 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx645 : next 645 = 659 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx646 : next 646 = 657 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx647 : next 647 = 655 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx648 : next 648 = 653 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx649 : next 649 = 651 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx650 : next 650 = 651 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx651 : next 651 = 671 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx652 : next 652 = 669 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx653 : next 653 = 667 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx654 : next 654 = 665 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx655 : next 655 = 663 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx656 : next 656 = 661 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx657 : next 657 = 659 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx658 : next 658 = 663 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx659 : next 659 = 661 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx660 : next 660 = 667 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx661 : next 661 = 665 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx662 : next 662 = 663 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx663 : next 663 = 667 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx664 : next 664 = 665 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx665 : next 665 = 667 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx666 : next 666 = 667 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx667 : next 667 = 669 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx668 : next 668 = 675 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx669 : next 669 = 673 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx670 : next 670 = 671 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx671 : next 671 = 675 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx672 : next 672 = 673 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx673 : next 673 = 681 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx674 : next 674 = 679 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx675 : next 675 = 677 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx676 : next 676 = 677 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx677 : next 677 = 685 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx678 : next 678 = 683 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx679 : next 679 = 681 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx680 : next 680 = 693 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx681 : next 681 = 691 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx682 : next 682 = 689 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx683 : next 683 = 687 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx684 : next 684 = 685 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx685 : next 685 = 693 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx686 : next 686 = 691 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx687 : next 687 = 689 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx688 : next 688 = 693 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx689 : next 689 = 691 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx690 : next 690 = 701 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx691 : next 691 = 699 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx692 : next 692 = 697 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx693 : next 693 = 695 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx694 : next 694 = 695 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx695 : next 695 = 697 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx696 : next 696 = 697 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx697 : next 697 = 705 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx698 : next 698 = 703 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx699 : next 699 = 701 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx700 : next 700 = 711 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx701 : next 701 = 709 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx702 : next 702 = 707 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx703 : next 703 = 705 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx704 : next 704 = 705 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx705 : next 705 = 719 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx706 : next 706 = 717 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx707 : next 707 = 715 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx708 : next 708 = 713 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx709 : next 709 = 711 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx710 : next 710 = 711 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx711 : next 711 = 715 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx712 : next 712 = 713 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx713 : next 713 = 715 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx714 : next 714 = 715 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx715 : next 715 = 723 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx716 : next 716 = 721 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx717 : next 717 = 719 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx718 : next 718 = 725 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx719 : next 719 = 723 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx720 : next 720 = 721 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx721 : next 721 = 737 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx722 : next 722 = 735 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx723 : next 723 = 733 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx724 : next 724 = 731 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx725 : next 725 = 729 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx726 : next 726 = 727 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx727 : next 727 = 749 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx728 : next 728 = 747 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx729 : next 729 = 745 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx730 : next 730 = 743 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx731 : next 731 = 741 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx732 : next 732 = 739 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx733 : next 733 = 737 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx734 : next 734 = 735 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx735 : next 735 = 737 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx736 : next 736 = 741 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx737 : next 737 = 739 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx738 : next 738 = 745 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx739 : next 739 = 743 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx740 : next 740 = 741 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx741 : next 741 = 755 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx742 : next 742 = 753 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx743 : next 743 = 751 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx744 : next 744 = 749 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx745 : next 745 = 747 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx746 : next 746 = 747 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx747 : next 747 = 749 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx748 : next 748 = 755 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx749 : next 749 = 753 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx750 : next 750 = 751 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx751 : next 751 = 765 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx752 : next 752 = 763 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx753 : next 753 = 761 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx754 : next 754 = 759 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx755 : next 755 = 757 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx756 : next 756 = 757 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx757 : next 757 = 759 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx758 : next 758 = 765 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx759 : next 759 = 763 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx760 : next 760 = 761 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx761 : next 761 = 765 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx762 : next 762 = 763 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx763 : next 763 = 767 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx764 : next 764 = 765 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx765 : next 765 = 767 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx766 : next 766 = 777 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx767 : next 767 = 775 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx768 : next 768 = 773 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx769 : next 769 = 771 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx770 : next 770 = 771 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx771 : next 771 = 791 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx772 : next 772 = 789 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx773 : next 773 = 787 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx774 : next 774 = 785 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx775 : next 775 = 783 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx776 : next 776 = 781 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx777 : next 777 = 779 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx778 : next 778 = 783 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx779 : next 779 = 781 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx780 : next 780 = 781 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx781 : next 781 = 785 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx782 : next 782 = 783 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx783 : next 783 = 785 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx784 : next 784 = 789 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx785 : next 785 = 787 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx786 : next 786 = 799 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx787 : next 787 = 797 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx788 : next 788 = 795 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx789 : next 789 = 793 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx790 : next 790 = 791 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx791 : next 791 = 795 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx792 : next 792 = 793 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx793 : next 793 = 795 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx794 : next 794 = 795 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx795 : next 795 = 799 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx796 : next 796 = 797 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx797 : next 797 = 799 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx798 : next 798 = 803 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx799 : next 799 = 801 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx800 : next 800 = 811 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx801 : next 801 = 809 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx802 : next 802 = 807 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx803 : next 803 = 805 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx804 : next 804 = 809 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx805 : next 805 = 807 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx806 : next 806 = 811 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx807 : next 807 = 809 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx808 : next 808 = 821 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx809 : next 809 = 819 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx810 : next 810 = 817 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx811 : next 811 = 815 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx812 : next 812 = 813 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx813 : next 813 = 815 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx814 : next 814 = 819 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx815 : next 815 = 817 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx816 : next 816 = 827 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx817 : next 817 = 825 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx818 : next 818 = 823 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx819 : next 819 = 821 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx820 : next 820 = 827 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx821 : next 821 = 825 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx822 : next 822 = 823 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx823 : next 823 = 827 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx824 : next 824 = 825 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx825 : next 825 = 827 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx826 : next 826 = 851 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx827 : next 827 = 849 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx828 : next 828 = 847 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx829 : next 829 = 845 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx830 : next 830 = 843 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx831 : next 831 = 841 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx832 : next 832 = 839 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx833 : next 833 = 837 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx834 : next 834 = 835 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx835 : next 835 = 851 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx836 : next 836 = 849 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx837 : next 837 = 847 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx838 : next 838 = 845 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx839 : next 839 = 843 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx840 : next 840 = 841 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx841 : next 841 = 849 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx842 : next 842 = 847 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx843 : next 843 = 845 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx844 : next 844 = 851 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx845 : next 845 = 849 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx846 : next 846 = 847 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx847 : next 847 = 849 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx848 : next 848 = 853 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx849 : next 849 = 851 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx850 : next 850 = 851 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx851 : next 851 = 855 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx852 : next 852 = 853 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx853 : next 853 = 873 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx854 : next 854 = 871 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx855 : next 855 = 869 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx856 : next 856 = 867 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx857 : next 857 = 865 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx858 : next 858 = 863 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx859 : next 859 = 861 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx860 : next 860 = 871 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx861 : next 861 = 869 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx862 : next 862 = 867 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx863 : next 863 = 865 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx864 : next 864 = 865 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx865 : next 865 = 879 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx866 : next 866 = 877 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx867 : next 867 = 875 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx868 : next 868 = 873 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx869 : next 869 = 871 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx870 : next 870 = 877 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx871 : next 871 = 875 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx872 : next 872 = 873 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx873 : next 873 = 875 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx874 : next 874 = 885 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx875 : next 875 = 883 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx876 : next 876 = 881 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx877 : next 877 = 879 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx878 : next 878 = 891 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx879 : next 879 = 889 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx880 : next 880 = 887 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx881 : next 881 = 885 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx882 : next 882 = 883 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx883 : next 883 = 891 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx884 : next 884 = 889 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx885 : next 885 = 887 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx886 : next 886 = 887 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx887 : next 887 = 889 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx888 : next 888 = 895 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx889 : next 889 = 893 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx890 : next 890 = 891 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx891 : next 891 = 895 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx892 : next 892 = 893 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx893 : next 893 = 897 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx894 : next 894 = 895 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx895 : next 895 = 897 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx896 : next 896 = 897 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx897 : next 897 = 899 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx898 : next 898 = 903 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx899 : next 899 = 901 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx900 : next 900 = 907 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx901 : next 901 = 905 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx902 : next 902 = 903 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx903 : next 903 = 905 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx904 : next 904 = 905 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx905 : next 905 = 909 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx906 : next 906 = 907 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx907 : next 907 = 915 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx908 : next 908 = 913 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx909 : next 909 = 911 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx910 : next 910 = 911 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx911 : next 911 = 919 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx912 : next 912 = 917 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx913 : next 913 = 915 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx914 : next 914 = 921 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx915 : next 915 = 919 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx916 : next 916 = 917 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx917 : next 917 = 919 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx918 : next 918 = 931 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx919 : next 919 = 929 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx920 : next 920 = 927 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx921 : next 921 = 925 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx922 : next 922 = 923 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx923 : next 923 = 931 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx924 : next 924 = 929 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx925 : next 925 = 927 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx926 : next 926 = 937 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx927 : next 927 = 935 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx928 : next 928 = 933 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx929 : next 929 = 931 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx930 : next 930 = 931 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx931 : next 931 = 935 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx932 : next 932 = 933 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx933 : next 933 = 935 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx934 : next 934 = 935 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx935 : next 935 = 949 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx936 : next 936 = 947 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx937 : next 937 = 945 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx938 : next 938 = 943 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx939 : next 939 = 941 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx940 : next 940 = 953 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx941 : next 941 = 951 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx942 : next 942 = 949 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx943 : next 943 = 947 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx944 : next 944 = 945 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx945 : next 945 = 947 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx946 : next 946 = 951 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx947 : next 947 = 949 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx948 : next 948 = 955 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx949 : next 949 = 953 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx950 : next 950 = 951 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx951 : next 951 = 955 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx952 : next 952 = 953 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx953 : next 953 = 955 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx954 : next 954 = 971 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx955 : next 955 = 969 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx956 : next 956 = 967 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx957 : next 957 = 965 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx958 : next 958 = 963 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx959 : next 959 = 961 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx960 : next 960 = 967 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx961 : next 961 = 965 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx962 : next 962 = 963 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx963 : next 963 = 971 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx964 : next 964 = 969 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx965 : next 965 = 967 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx966 : next 966 = 971 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx967 : next 967 = 969 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx968 : next 968 = 973 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx969 : next 969 = 971 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx970 : next 970 = 977 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx971 : next 971 = 975 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx972 : next 972 = 973 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx973 : next 973 = 981 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx974 : next 974 = 979 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx975 : next 975 = 977 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx976 : next 976 = 987 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx977 : next 977 = 985 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx978 : next 978 = 983 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx979 : next 979 = 981 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx980 : next 980 = 993 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx981 : next 981 = 991 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx982 : next 982 = 989 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx983 : next 983 = 987 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx984 : next 984 = 985 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx985 : next 985 = 987 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx986 : next 986 = 991 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx987 : next 987 = 989 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx988 : next 988 = 993 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx989 : next 989 = 991 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx990 : next 990 = 991 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx991 : next 991 = 1017 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx992 : next 992 = 1015 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx993 : next 993 = 1013 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx994 : next 994 = 1011 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx995 : next 995 = 1009 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx996 : next 996 = 1007 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx997 : next 997 = 1005 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx998 : next 998 = 1003 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx999 : next 999 = 1001 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1000 : next 1000 = 1001 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1001 : next 1001 = 1009 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1002 : next 1002 = 1007 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1003 : next 1003 = 1005 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1004 : next 1004 = 1011 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1005 : next 1005 = 1009 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1006 : next 1006 = 1007 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1007 : next 1007 = 1009 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1008 : next 1008 = 1021 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1009 : next 1009 = 1019 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1010 : next 1010 = 1017 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1011 : next 1011 = 1015 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1012 : next 1012 = 1013 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1013 : next 1013 = 1015 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1014 : next 1014 = 1021 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1015 : next 1015 = 1019 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1016 : next 1016 = 1017 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1017 : next 1017 = 1027 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1018 : next 1018 = 1025 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1019 : next 1019 = 1023 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1020 : next 1020 = 1021 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1021 : next 1021 = 1025 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1022 : next 1022 = 1023 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1023 : next 1023 = 1033 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1024 : next 1024 = 1031 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1025 : next 1025 = 1029 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1026 : next 1026 = 1027 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1027 : next 1027 = 1029 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1028 : next 1028 = 1033 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1029 : next 1029 = 1031 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1030 : next 1030 = 1049 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1031 : next 1031 = 1047 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1032 : next 1032 = 1045 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1033 : next 1033 = 1043 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1034 : next 1034 = 1041 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1035 : next 1035 = 1039 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1036 : next 1036 = 1037 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1037 : next 1037 = 1045 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1038 : next 1038 = 1043 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1039 : next 1039 = 1041 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1040 : next 1040 = 1041 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1041 : next 1041 = 1055 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1042 : next 1042 = 1053 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1043 : next 1043 = 1051 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1044 : next 1044 = 1049 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1045 : next 1045 = 1047 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1046 : next 1046 = 1071 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1047 : next 1047 = 1069 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1048 : next 1048 = 1067 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1049 : next 1049 = 1065 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1050 : next 1050 = 1063 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1051 : next 1051 = 1061 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1052 : next 1052 = 1059 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1053 : next 1053 = 1057 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1054 : next 1054 = 1055 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1055 : next 1055 = 1057 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1056 : next 1056 = 1057 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1057 : next 1057 = 1067 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1058 : next 1058 = 1065 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1059 : next 1059 = 1063 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1060 : next 1060 = 1061 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1061 : next 1061 = 1065 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1062 : next 1062 = 1063 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1063 : next 1063 = 1065 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1064 : next 1064 = 1075 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1065 : next 1065 = 1073 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1066 : next 1066 = 1071 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1067 : next 1067 = 1069 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1068 : next 1068 = 1073 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1069 : next 1069 = 1071 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1070 : next 1070 = 1077 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1071 : next 1071 = 1075 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1072 : next 1072 = 1073 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1073 : next 1073 = 1075 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1074 : next 1074 = 1081 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1075 : next 1075 = 1079 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1076 : next 1076 = 1077 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1077 : next 1077 = 1097 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1078 : next 1078 = 1095 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1079 : next 1079 = 1093 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1080 : next 1080 = 1091 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1081 : next 1081 = 1089 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1082 : next 1082 = 1087 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1083 : next 1083 = 1085 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1084 : next 1084 = 1085 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1085 : next 1085 = 1087 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1086 : next 1086 = 1087 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1087 : next 1087 = 1097 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1088 : next 1088 = 1095 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1089 : next 1089 = 1093 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1090 : next 1090 = 1091 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1091 : next 1091 = 1117 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1092 : next 1092 = 1115 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1093 : next 1093 = 1113 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1094 : next 1094 = 1111 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1095 : next 1095 = 1109 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1096 : next 1096 = 1107 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1097 : next 1097 = 1105 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1098 : next 1098 = 1103 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1099 : next 1099 = 1101 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1100 : next 1100 = 1101 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1101 : next 1101 = 1105 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1102 : next 1102 = 1103 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1103 : next 1103 = 1107 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1104 : next 1104 = 1105 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1105 : next 1105 = 1109 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1106 : next 1106 = 1107 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1107 : next 1107 = 1109 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1108 : next 1108 = 1113 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1109 : next 1109 = 1111 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1110 : next 1110 = 1111 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1111 : next 1111 = 1121 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1112 : next 1112 = 1119 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1113 : next 1113 = 1117 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1114 : next 1114 = 1115 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1115 : next 1115 = 1117 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1116 : next 1116 = 1127 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1117 : next 1117 = 1125 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1118 : next 1118 = 1123 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1119 : next 1119 = 1121 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1120 : next 1120 = 1121 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1121 : next 1121 = 1129 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1122 : next 1122 = 1127 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1123 : next 1123 = 1125 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1124 : next 1124 = 1125 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1125 : next 1125 = 1139 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1126 : next 1126 = 1137 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1127 : next 1127 = 1135 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1128 : next 1128 = 1133 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1129 : next 1129 = 1131 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1130 : next 1130 = 1131 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1131 : next 1131 = 1145 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1132 : next 1132 = 1143 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1133 : next 1133 = 1141 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1134 : next 1134 = 1139 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1135 : next 1135 = 1137 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1136 : next 1136 = 1141 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1137 : next 1137 = 1139 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1138 : next 1138 = 1157 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1139 : next 1139 = 1155 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1140 : next 1140 = 1153 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1141 : next 1141 = 1151 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1142 : next 1142 = 1149 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1143 : next 1143 = 1147 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1144 : next 1144 = 1145 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1145 : next 1145 = 1159 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1146 : next 1146 = 1157 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1147 : next 1147 = 1155 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1148 : next 1148 = 1153 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1149 : next 1149 = 1151 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1150 : next 1150 = 1157 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1151 : next 1151 = 1155 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1152 : next 1152 = 1153 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1153 : next 1153 = 1155 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1154 : next 1154 = 1155 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1155 : next 1155 = 1157 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1156 : next 1156 = 1157 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1157 : next 1157 = 1177 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1158 : next 1158 = 1175 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1159 : next 1159 = 1173 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1160 : next 1160 = 1171 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1161 : next 1161 = 1169 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1162 : next 1162 = 1167 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1163 : next 1163 = 1165 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1164 : next 1164 = 1171 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1165 : next 1165 = 1169 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1166 : next 1166 = 1167 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1167 : next 1167 = 1177 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1168 : next 1168 = 1175 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1169 : next 1169 = 1173 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1170 : next 1170 = 1171 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1171 : next 1171 = 1175 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1172 : next 1172 = 1173 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1173 : next 1173 = 1181 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1174 : next 1174 = 1179 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1175 : next 1175 = 1177 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1176 : next 1176 = 1177 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1177 : next 1177 = 1179 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1178 : next 1178 = 1183 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1179 : next 1179 = 1181 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1180 : next 1180 = 1181 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1181 : next 1181 = 1185 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1182 : next 1182 = 1183 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1183 : next 1183 = 1191 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1184 : next 1184 = 1189 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1185 : next 1185 = 1187 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1186 : next 1186 = 1187 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1187 : next 1187 = 1197 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1188 : next 1188 = 1195 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1189 : next 1189 = 1193 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1190 : next 1190 = 1191 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1191 : next 1191 = 1199 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1192 : next 1192 = 1197 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1193 : next 1193 = 1195 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1194 : next 1194 = 1195 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1195 : next 1195 = 1203 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1196 : next 1196 = 1201 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1197 : next 1197 = 1199 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1198 : next 1198 = 1211 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1199 : next 1199 = 1209 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1200 : next 1200 = 1207 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1201 : next 1201 = 1205 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1202 : next 1202 = 1203 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1203 : next 1203 = 1207 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1204 : next 1204 = 1205 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1205 : next 1205 = 1207 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1206 : next 1206 = 1211 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1207 : next 1207 = 1209 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1208 : next 1208 = 1215 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1209 : next 1209 = 1213 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1210 : next 1210 = 1211 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1211 : next 1211 = 1215 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1212 : next 1212 = 1213 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1213 : next 1213 = 1217 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1214 : next 1214 = 1215 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1215 : next 1215 = 1229 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1216 : next 1216 = 1227 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1217 : next 1217 = 1225 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1218 : next 1218 = 1223 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1219 : next 1219 = 1221 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1220 : next 1220 = 1231 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1221 : next 1221 = 1229 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1222 : next 1222 = 1227 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1223 : next 1223 = 1225 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1224 : next 1224 = 1225 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1225 : next 1225 = 1227 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1226 : next 1226 = 1239 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1227 : next 1227 = 1237 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1228 : next 1228 = 1235 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1229 : next 1229 = 1233 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1230 : next 1230 = 1231 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1231 : next 1231 = 1235 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1232 : next 1232 = 1233 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1233 : next 1233 = 1235 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1234 : next 1234 = 1241 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1235 : next 1235 = 1239 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1236 : next 1236 = 1237 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1237 : next 1237 = 1245 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1238 : next 1238 = 1243 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1239 : next 1239 = 1241 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1240 : next 1240 = 1247 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1241 : next 1241 = 1245 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1242 : next 1242 = 1243 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1243 : next 1243 = 1247 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1244 : next 1244 = 1245 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1245 : next 1245 = 1249 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1246 : next 1246 = 1247 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1247 : next 1247 = 1267 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1248 : next 1248 = 1265 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1249 : next 1249 = 1263 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1250 : next 1250 = 1261 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1251 : next 1251 = 1259 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1252 : next 1252 = 1257 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1253 : next 1253 = 1255 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1254 : next 1254 = 1259 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1255 : next 1255 = 1257 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1256 : next 1256 = 1257 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1257 : next 1257 = 1265 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1258 : next 1258 = 1263 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1259 : next 1259 = 1261 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1260 : next 1260 = 1273 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1261 : next 1261 = 1271 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1262 : next 1262 = 1269 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1263 : next 1263 = 1267 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1264 : next 1264 = 1265 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1265 : next 1265 = 1267 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1266 : next 1266 = 1271 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1267 : next 1267 = 1269 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1268 : next 1268 = 1285 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1269 : next 1269 = 1283 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1270 : next 1270 = 1281 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1271 : next 1271 = 1279 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1272 : next 1272 = 1277 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1273 : next 1273 = 1275 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1274 : next 1274 = 1275 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1275 : next 1275 = 1283 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1276 : next 1276 = 1281 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1277 : next 1277 = 1279 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1278 : next 1278 = 1291 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1279 : next 1279 = 1289 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1280 : next 1280 = 1287 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1281 : next 1281 = 1285 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1282 : next 1282 = 1283 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1283 : next 1283 = 1285 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1284 : next 1284 = 1285 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1285 : next 1285 = 1293 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1286 : next 1286 = 1291 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1287 : next 1287 = 1289 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1288 : next 1288 = 1301 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1289 : next 1289 = 1299 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1290 : next 1290 = 1297 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1291 : next 1291 = 1295 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1292 : next 1292 = 1293 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1293 : next 1293 = 1295 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1294 : next 1294 = 1301 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1295 : next 1295 = 1299 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1296 : next 1296 = 1297 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1297 : next 1297 = 1313 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1298 : next 1298 = 1311 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1299 : next 1299 = 1309 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1300 : next 1300 = 1307 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1301 : next 1301 = 1305 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1302 : next 1302 = 1303 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1303 : next 1303 = 1305 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1304 : next 1304 = 1309 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1305 : next 1305 = 1307 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1306 : next 1306 = 1307 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1307 : next 1307 = 1309 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1308 : next 1308 = 1313 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1309 : next 1309 = 1311 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1310 : next 1310 = 1311 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1311 : next 1311 = 1321 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1312 : next 1312 = 1319 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1313 : next 1313 = 1317 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1314 : next 1314 = 1315 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1315 : next 1315 = 1317 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1316 : next 1316 = 1335 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1317 : next 1317 = 1333 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1318 : next 1318 = 1331 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1319 : next 1319 = 1329 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1320 : next 1320 = 1327 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1321 : next 1321 = 1325 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1322 : next 1322 = 1323 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1323 : next 1323 = 1343 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1324 : next 1324 = 1341 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1325 : next 1325 = 1339 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1326 : next 1326 = 1337 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1327 : next 1327 = 1335 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1328 : next 1328 = 1333 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1329 : next 1329 = 1331 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1330 : next 1330 = 1341 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1331 : next 1331 = 1339 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1332 : next 1332 = 1337 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1333 : next 1333 = 1335 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1334 : next 1334 = 1335 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1335 : next 1335 = 1337 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1336 : next 1336 = 1341 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1337 : next 1337 = 1339 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1338 : next 1338 = 1343 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1339 : next 1339 = 1341 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1340 : next 1340 = 1341 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1341 : next 1341 = 1345 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1342 : next 1342 = 1343 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1343 : next 1343 = 1363 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1344 : next 1344 = 1361 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1345 : next 1345 = 1359 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1346 : next 1346 = 1357 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1347 : next 1347 = 1355 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1348 : next 1348 = 1353 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1349 : next 1349 = 1351 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1350 : next 1350 = 1351 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1351 : next 1351 = 1355 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1352 : next 1352 = 1353 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1353 : next 1353 = 1367 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1354 : next 1354 = 1365 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1355 : next 1355 = 1363 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1356 : next 1356 = 1361 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1357 : next 1357 = 1359 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1358 : next 1358 = 1363 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1359 : next 1359 = 1361 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1360 : next 1360 = 1371 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1361 : next 1361 = 1369 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1362 : next 1362 = 1367 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1363 : next 1363 = 1365 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1364 : next 1364 = 1365 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1365 : next 1365 = 1369 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1366 : next 1366 = 1367 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1367 : next 1367 = 1377 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1368 : next 1368 = 1375 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1369 : next 1369 = 1373 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1370 : next 1370 = 1371 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1371 : next 1371 = 1385 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1372 : next 1372 = 1383 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1373 : next 1373 = 1381 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1374 : next 1374 = 1379 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1375 : next 1375 = 1377 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1376 : next 1376 = 1377 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1377 : next 1377 = 1379 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1378 : next 1378 = 1383 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1379 : next 1379 = 1381 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1380 : next 1380 = 1393 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1381 : next 1381 = 1391 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1382 : next 1382 = 1389 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1383 : next 1383 = 1387 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1384 : next 1384 = 1385 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1385 : next 1385 = 1387 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1386 : next 1386 = 1387 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1387 : next 1387 = 1403 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1388 : next 1388 = 1401 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1389 : next 1389 = 1399 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1390 : next 1390 = 1397 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1391 : next 1391 = 1395 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1392 : next 1392 = 1393 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1393 : next 1393 = 1415 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1394 : next 1394 = 1413 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1395 : next 1395 = 1411 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1396 : next 1396 = 1409 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1397 : next 1397 = 1407 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1398 : next 1398 = 1405 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1399 : next 1399 = 1403 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1400 : next 1400 = 1401 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1401 : next 1401 = 1409 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1402 : next 1402 = 1407 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1403 : next 1403 = 1405 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1404 : next 1404 = 1409 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1405 : next 1405 = 1407 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1406 : next 1406 = 1407 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1407 : next 1407 = 1415 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1408 : next 1408 = 1413 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1409 : next 1409 = 1411 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1410 : next 1410 = 1411 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1411 : next 1411 = 1419 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1412 : next 1412 = 1417 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1413 : next 1413 = 1415 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1414 : next 1414 = 1415 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1415 : next 1415 = 1423 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1416 : next 1416 = 1421 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1417 : next 1417 = 1419 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1418 : next 1418 = 1423 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1419 : next 1419 = 1421 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1420 : next 1420 = 1421 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1421 : next 1421 = 1429 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1422 : next 1422 = 1427 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1423 : next 1423 = 1425 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1424 : next 1424 = 1425 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1425 : next 1425 = 1433 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1426 : next 1426 = 1431 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1427 : next 1427 = 1429 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1428 : next 1428 = 1433 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1429 : next 1429 = 1431 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1430 : next 1430 = 1437 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1431 : next 1431 = 1435 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1432 : next 1432 = 1433 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1433 : next 1433 = 1461 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1434 : next 1434 = 1459 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1435 : next 1435 = 1457 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1436 : next 1436 = 1455 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1437 : next 1437 = 1453 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1438 : next 1438 = 1451 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1439 : next 1439 = 1449 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1440 : next 1440 = 1447 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1441 : next 1441 = 1445 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1442 : next 1442 = 1443 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1443 : next 1443 = 1451 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1444 : next 1444 = 1449 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1445 : next 1445 = 1447 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1446 : next 1446 = 1447 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1447 : next 1447 = 1455 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1448 : next 1448 = 1453 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1449 : next 1449 = 1451 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1450 : next 1450 = 1457 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1451 : next 1451 = 1455 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1452 : next 1452 = 1453 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1453 : next 1453 = 1457 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1454 : next 1454 = 1455 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1455 : next 1455 = 1463 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1456 : next 1456 = 1461 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1457 : next 1457 = 1459 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1458 : next 1458 = 1475 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1459 : next 1459 = 1473 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1460 : next 1460 = 1471 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1461 : next 1461 = 1469 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1462 : next 1462 = 1467 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1463 : next 1463 = 1465 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1464 : next 1464 = 1469 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1465 : next 1465 = 1467 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1466 : next 1466 = 1477 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1467 : next 1467 = 1475 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1468 : next 1468 = 1473 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1469 : next 1469 = 1471 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1470 : next 1470 = 1481 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1471 : next 1471 = 1479 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1472 : next 1472 = 1477 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1473 : next 1473 = 1475 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1474 : next 1474 = 1475 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1475 : next 1475 = 1491 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1476 : next 1476 = 1489 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1477 : next 1477 = 1487 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1478 : next 1478 = 1485 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1479 : next 1479 = 1483 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1480 : next 1480 = 1481 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1481 : next 1481 = 1485 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1482 : next 1482 = 1483 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1483 : next 1483 = 1485 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1484 : next 1484 = 1489 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1485 : next 1485 = 1487 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1486 : next 1486 = 1491 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1487 : next 1487 = 1489 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1488 : next 1488 = 1505 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1489 : next 1489 = 1503 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1490 : next 1490 = 1501 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1491 : next 1491 = 1499 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1492 : next 1492 = 1497 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1493 : next 1493 = 1495 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1494 : next 1494 = 1495 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  omega
lemma nx1495 : next 1495 = 1503 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1496 : next 1496 = 1501 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1497 : next 1497 = 1499 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1498 : next 1498 = 1511 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1499 : next 1499 = 1509 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1500 : next 1500 = 1507 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1501 : next 1501 = 1505 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1503 : next 1503 = 1507 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1505 : next 1505 = 1507 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1507 : next 1507 = 1509 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1509 : next 1509 = 1529 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1511 : next 1511 = 1525 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1525 : next 1525 = 1533 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1529 : next 1529 = 1533 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num
lemma nx1533 : next 1533 = 1537 := by
  apply next_eq (by norm_num) (by norm_num)
  intro z h1 h2
  interval_cases z <;> norm_num

lemma o10 : next^[0] 1 = 1 := it0 1
lemma o11 : next^[1] 1 = 3 := by
  rw [itstep, o10, nx1]
lemma o12 : next^[2] 1 = 5 := by
  rw [itstep, o11, nx3]
lemma o13 : next^[3] 1 = 7 := by
  rw [itstep, o12, nx5]
lemma o14 : next^[4] 1 = 9 := by
  rw [itstep, o13, nx7]
lemma o15 : next^[5] 1 = 11 := by
  rw [itstep, o14, nx9]
lemma o16 : next^[6] 1 = 15 := by
  rw [itstep, o15, nx11]
lemma o17 : next^[7] 1 = 17 := by
  rw [itstep, o16, nx15]
lemma o18 : next^[8] 1 = 19 := by
  rw [itstep, o17, nx17]
lemma o19 : next^[9] 1 = 21 := by
  rw [itstep, o18, nx19]
lemma o110 : next^[10] 1 = 25 := by
  rw [itstep, o19, nx21]
lemma o111 : next^[11] 1 = 29 := by
  rw [itstep, o110, nx25]
lemma o112 : next^[12] 1 = 31 := by
  rw [itstep, o111, nx29]
lemma o113 : next^[13] 1 = 35 := by
  rw [itstep, o112, nx31]
lemma o114 : next^[14] 1 = 37 := by
  rw [itstep, o113, nx35]
lemma o115 : next^[15] 1 = 39 := by
  rw [itstep, o114, nx37]
lemma o116 : next^[16] 1 = 49 := by
  rw [itstep, o115, nx39]
lemma o117 : next^[17] 1 = 51 := by
  rw [itstep, o116, nx49]
lemma o118 : next^[18] 1 = 55 := by
  rw [itstep, o117, nx51]
lemma o119 : next^[19] 1 = 57 := by
  rw [itstep, o118, nx55]
lemma o120 : next^[20] 1 = 59 := by
  rw [itstep, o119, nx57]
lemma o121 : next^[21] 1 = 61 := by
  rw [itstep, o120, nx59]
lemma o122 : next^[22] 1 = 69 := by
  rw [itstep, o121, nx61]
lemma o123 : next^[23] 1 = 73 := by
  rw [itstep, o122, nx69]
lemma o124 : next^[24] 1 = 77 := by
  rw [itstep, o123, nx73]
lemma o125 : next^[25] 1 = 79 := by
  rw [itstep, o124, nx77]
lemma o126 : next^[26] 1 = 81 := by
  rw [itstep, o125, nx79]
lemma o127 : next^[27] 1 = 89 := by
  rw [itstep, o126, nx81]
lemma o128 : next^[28] 1 = 91 := by
  rw [itstep, o127, nx89]
lemma o129 : next^[29] 1 = 95 := by
  rw [itstep, o128, nx91]
lemma o130 : next^[30] 1 = 103 := by
  rw [itstep, o129, nx95]
lemma o131 : next^[31] 1 = 105 := by
  rw [itstep, o130, nx103]
lemma o132 : next^[32] 1 = 107 := by
  rw [itstep, o131, nx105]
lemma o133 : next^[33] 1 = 117 := by
  rw [itstep, o132, nx107]
lemma o134 : next^[34] 1 = 119 := by
  rw [itstep, o133, nx117]
lemma o135 : next^[35] 1 = 121 := by
  rw [itstep, o134, nx119]
lemma o136 : next^[36] 1 = 125 := by
  rw [itstep, o135, nx121]
lemma o137 : next^[37] 1 = 129 := by
  rw [itstep, o136, nx125]
lemma o138 : next^[38] 1 = 131 := by
  rw [itstep, o137, nx129]
lemma o139 : next^[39] 1 = 135 := by
  rw [itstep, o138, nx131]
lemma o140 : next^[40] 1 = 139 := by
  rw [itstep, o139, nx135]
lemma o141 : next^[41] 1 = 141 := by
  rw [itstep, o140, nx139]
lemma o142 : next^[42] 1 = 149 := by
  rw [itstep, o141, nx141]
lemma o143 : next^[43] 1 = 151 := by
  rw [itstep, o142, nx149]
lemma o144 : next^[44] 1 = 155 := by
  rw [itstep, o143, nx151]
lemma o145 : next^[45] 1 = 157 := by
  rw [itstep, o144, nx155]
lemma o146 : next^[46] 1 = 165 := by
  rw [itstep, o145, nx157]
lemma o147 : next^[47] 1 = 169 := by
  rw [itstep, o146, nx165]
lemma o148 : next^[48] 1 = 171 := by
  rw [itstep, o147, nx169]
lemma o149 : next^[49] 1 = 179 := by
  rw [itstep, o148, nx171]
lemma o150 : next^[50] 1 = 183 := by
  rw [itstep, o149, nx179]
lemma o151 : next^[51] 1 = 191 := by
  rw [itstep, o150, nx183]
lemma o152 : next^[52] 1 = 195 := by
  rw [itstep, o151, nx191]
lemma o153 : next^[53] 1 = 197 := by
  rw [itstep, o152, nx195]
lemma o154 : next^[54] 1 = 199 := by
  rw [itstep, o153, nx197]
lemma o155 : next^[55] 1 = 201 := by
  rw [itstep, o154, nx199]
lemma o156 : next^[56] 1 = 205 := by
  rw [itstep, o155, nx201]
lemma o157 : next^[57] 1 = 207 := by
  rw [itstep, o156, nx205]
lemma o158 : next^[58] 1 = 217 := by
  rw [itstep, o157, nx207]
lemma o159 : next^[59] 1 = 219 := by
  rw [itstep, o158, nx217]
lemma o160 : next^[60] 1 = 221 := by
  rw [itstep, o159, nx219]
lemma o161 : next^[61] 1 = 231 := by
  rw [itstep, o160, nx221]
lemma o162 : next^[62] 1 = 239 := by
  rw [itstep, o161, nx231]
lemma o163 : next^[63] 1 = 241 := by
  rw [itstep, o162, nx239]
lemma o164 : next^[64] 1 = 245 := by
  rw [itstep, o163, nx241]
lemma o165 : next^[65] 1 = 249 := by
  rw [itstep, o164, nx245]
lemma o166 : next^[66] 1 = 253 := by
  rw [itstep, o165, nx249]
lemma o167 : next^[67] 1 = 255 := by
  rw [itstep, o166, nx253]
lemma o168 : next^[68] 1 = 259 := by
  rw [itstep, o167, nx255]
lemma o169 : next^[69] 1 = 269 := by
  rw [itstep, o168, nx259]
lemma o170 : next^[70] 1 = 271 := by
  rw [itstep, o169, nx269]
lemma o171 : next^[71] 1 = 279 := by
  rw [itstep, o170, nx271]
lemma o172 : next^[72] 1 = 281 := by
  rw [itstep, o171, nx279]
lemma o173 : next^[73] 1 = 291 := by
  rw [itstep, o172, nx281]
lemma o174 : next^[74] 1 = 295 := by
  rw [itstep, o173, nx291]
lemma o175 : next^[75] 1 = 297 := by
  rw [itstep, o174, nx295]
lemma o176 : next^[76] 1 = 313 := by
  rw [itstep, o175, nx297]
lemma o177 : next^[77] 1 = 315 := by
  rw [itstep, o176, nx313]
lemma o178 : next^[78] 1 = 317 := by
  rw [itstep, o177, nx315]
lemma o179 : next^[79] 1 = 319 := by
  rw [itstep, o178, nx317]
lemma o180 : next^[80] 1 = 329 := by
  rw [itstep, o179, nx319]
lemma o181 : next^[81] 1 = 333 := by
  rw [itstep, o180, nx329]
lemma o182 : next^[82] 1 = 343 := by
  rw [itstep, o181, nx333]
lemma o183 : next^[83] 1 = 345 := by
  rw [itstep, o182, nx343]
lemma o184 : next^[84] 1 = 349 := by
  rw [itstep, o183, nx345]
lemma o185 : next^[85] 1 = 351 := by
  rw [itstep, o184, nx349]
lemma o186 : next^[86] 1 = 359 := by
  rw [itstep, o185, nx351]
lemma o187 : next^[87] 1 = 369 := by
  rw [itstep, o186, nx359]
lemma o188 : next^[88] 1 = 371 := by
  rw [itstep, o187, nx369]
lemma o189 : next^[89] 1 = 375 := by
  rw [itstep, o188, nx371]
lemma o190 : next^[90] 1 = 379 := by
  rw [itstep, o189, nx375]
lemma o191 : next^[91] 1 = 393 := by
  rw [itstep, o190, nx379]
lemma o192 : next^[92] 1 = 395 := by
  rw [itstep, o191, nx393]
lemma o193 : next^[93] 1 = 397 := by
  rw [itstep, o192, nx395]
lemma o194 : next^[94] 1 = 399 := by
  rw [itstep, o193, nx397]
lemma o195 : next^[95] 1 = 403 := by
  rw [itstep, o194, nx399]
lemma o196 : next^[96] 1 = 407 := by
  rw [itstep, o195, nx403]
lemma o197 : next^[97] 1 = 409 := by
  rw [itstep, o196, nx407]
lemma o198 : next^[98] 1 = 411 := by
  rw [itstep, o197, nx409]
lemma o199 : next^[99] 1 = 415 := by
  rw [itstep, o198, nx411]
lemma o1100 : next^[100] 1 = 419 := by
  rw [itstep, o199, nx415]
lemma o1101 : next^[101] 1 = 421 := by
  rw [itstep, o1100, nx419]
lemma o1102 : next^[102] 1 = 435 := by
  rw [itstep, o1101, nx421]
lemma o1103 : next^[103] 1 = 437 := by
  rw [itstep, o1102, nx435]
lemma o1104 : next^[104] 1 = 445 := by
  rw [itstep, o1103, nx437]
lemma o1105 : next^[105] 1 = 471 := by
  rw [itstep, o1104, nx445]
lemma o1106 : next^[106] 1 = 481 := by
  rw [itstep, o1105, nx471]
lemma o1107 : next^[107] 1 = 485 := by
  rw [itstep, o1106, nx481]
lemma o1108 : next^[108] 1 = 489 := by
  rw [itstep, o1107, nx485]
lemma o1109 : next^[109] 1 = 493 := by
  rw [itstep, o1108, nx489]
lemma o1110 : next^[110] 1 = 495 := by
  rw [itstep, o1109, nx493]
lemma o1111 : next^[111] 1 = 497 := by
  rw [itstep, o1110, nx495]
lemma o1112 : next^[112] 1 = 499 := by
  rw [itstep, o1111, nx497]
lemma o1113 : next^[113] 1 = 501 := by
  rw [itstep, o1112, nx499]
lemma o1114 : next^[114] 1 = 509 := by
  rw [itstep, o1113, nx501]
lemma o1115 : next^[115] 1 = 513 := by
  rw [itstep, o1114, nx509]
lemma o1116 : next^[116] 1 = 517 := by
  rw [itstep, o1115, nx513]
lemma o1117 : next^[117] 1 = 519 := by
  rw [itstep, o1116, nx517]
lemma o1118 : next^[118] 1 = 521 := by
  rw [itstep, o1117, nx519]
lemma o1119 : next^[119] 1 = 525 := by
  rw [itstep, o1118, nx521]
lemma o1120 : next^[120] 1 = 529 := by
  rw [itstep, o1119, nx525]
lemma o1121 : next^[121] 1 = 539 := by
  rw [itstep, o1120, nx529]
lemma o1122 : next^[122] 1 = 541 := by
  rw [itstep, o1121, nx539]
lemma o1123 : next^[123] 1 = 545 := by
  rw [itstep, o1122, nx541]
lemma o1124 : next^[124] 1 = 547 := by
  rw [itstep, o1123, nx545]
lemma o1125 : next^[125] 1 = 563 := by
  rw [itstep, o1124, nx547]
lemma o1126 : next^[126] 1 = 567 := by
  rw [itstep, o1125, nx563]
lemma o1127 : next^[127] 1 = 575 := by
  rw [itstep, o1126, nx567]
lemma o1128 : next^[128] 1 = 583 := by
  rw [itstep, o1127, nx575]
lemma o1129 : next^[129] 1 = 587 := by
  rw [itstep, o1128, nx583]
lemma o1130 : next^[130] 1 = 603 := by
  rw [itstep, o1129, nx587]
lemma o1131 : next^[131] 1 = 605 := by
  rw [itstep, o1130, nx603]
lemma o1132 : next^[132] 1 = 613 := by
  rw [itstep, o1131, nx605]
lemma o1133 : next^[133] 1 = 621 := by
  rw [itstep, o1132, nx613]
lemma o1134 : next^[134] 1 = 625 := by
  rw [itstep, o1133, nx621]
lemma o1135 : next^[135] 1 = 627 := by
  rw [itstep, o1134, nx625]
lemma o1136 : next^[136] 1 = 635 := by
  rw [itstep, o1135, nx627]
lemma o1137 : next^[137] 1 = 637 := by
  rw [itstep, o1136, nx635]
lemma o1138 : next^[138] 1 = 639 := by
  rw [itstep, o1137, nx637]
lemma o1139 : next^[139] 1 = 653 := by
  rw [itstep, o1138, nx639]
lemma o1140 : next^[140] 1 = 667 := by
  rw [itstep, o1139, nx653]
lemma o1141 : next^[141] 1 = 669 := by
  rw [itstep, o1140, nx667]
lemma o1142 : next^[142] 1 = 673 := by
  rw [itstep, o1141, nx669]
lemma o1143 : next^[143] 1 = 681 := by
  rw [itstep, o1142, nx673]
lemma o1144 : next^[144] 1 = 691 := by
  rw [itstep, o1143, nx681]
lemma o1145 : next^[145] 1 = 699 := by
  rw [itstep, o1144, nx691]
lemma o1146 : next^[146] 1 = 701 := by
  rw [itstep, o1145, nx699]
lemma o1147 : next^[147] 1 = 709 := by
  rw [itstep, o1146, nx701]
lemma o1148 : next^[148] 1 = 711 := by
  rw [itstep, o1147, nx709]
lemma o1149 : next^[149] 1 = 715 := by
  rw [itstep, o1148, nx711]
lemma o1150 : next^[150] 1 = 723 := by
  rw [itstep, o1149, nx715]
lemma o1151 : next^[151] 1 = 733 := by
  rw [itstep, o1150, nx723]
lemma o1152 : next^[152] 1 = 737 := by
  rw [itstep, o1151, nx733]
lemma o1153 : next^[153] 1 = 739 := by
  rw [itstep, o1152, nx737]
lemma o1154 : next^[154] 1 = 743 := by
  rw [itstep, o1153, nx739]
lemma o1155 : next^[155] 1 = 751 := by
  rw [itstep, o1154, nx743]
lemma o1156 : next^[156] 1 = 765 := by
  rw [itstep, o1155, nx751]
lemma o1157 : next^[157] 1 = 767 := by
  rw [itstep, o1156, nx765]
lemma o1158 : next^[158] 1 = 775 := by
  rw [itstep, o1157, nx767]
lemma o1159 : next^[159] 1 = 783 := by
  rw [itstep, o1158, nx775]
lemma o1160 : next^[160] 1 = 785 := by
  rw [itstep, o1159, nx783]
lemma o1161 : next^[161] 1 = 787 := by
  rw [itstep, o1160, nx785]
lemma o1162 : next^[162] 1 = 797 := by
  rw [itstep, o1161, nx787]
lemma o1163 : next^[163] 1 = 799 := by
  rw [itstep, o1162, nx797]
lemma o1164 : next^[164] 1 = 801 := by
  rw [itstep, o1163, nx799]
lemma o1165 : next^[165] 1 = 809 := by
  rw [itstep, o1164, nx801]
lemma o1166 : next^[166] 1 = 819 := by
  rw [itstep, o1165, nx809]
lemma o1167 : next^[167] 1 = 821 := by
  rw [itstep, o1166, nx819]
lemma o1168 : next^[168] 1 = 825 := by
  rw [itstep, o1167, nx821]
lemma o1169 : next^[169] 1 = 827 := by
  rw [itstep, o1168, nx825]
lemma o1170 : next^[170] 1 = 849 := by
  rw [itstep, o1169, nx827]
lemma o1171 : next^[171] 1 = 851 := by
  rw [itstep, o1170, nx849]
lemma o1172 : next^[172] 1 = 855 := by
  rw [itstep, o1171, nx851]
lemma o1173 : next^[173] 1 = 869 := by
  rw [itstep, o1172, nx855]
lemma o1174 : next^[174] 1 = 871 := by
  rw [itstep, o1173, nx869]
lemma o1175 : next^[175] 1 = 875 := by
  rw [itstep, o1174, nx871]
lemma o1176 : next^[176] 1 = 883 := by
  rw [itstep, o1175, nx875]
lemma o1177 : next^[177] 1 = 891 := by
  rw [itstep, o1176, nx883]
lemma o1178 : next^[178] 1 = 895 := by
  rw [itstep, o1177, nx891]
lemma o1179 : next^[179] 1 = 897 := by
  rw [itstep, o1178, nx895]
lemma o1180 : next^[180] 1 = 899 := by
  rw [itstep, o1179, nx897]
lemma o1181 : next^[181] 1 = 901 := by
  rw [itstep, o1180, nx899]
lemma o1182 : next^[182] 1 = 905 := by
  rw [itstep, o1181, nx901]
lemma o1183 : next^[183] 1 = 909 := by
  rw [itstep, o1182, nx905]
lemma o1184 : next^[184] 1 = 911 := by
  rw [itstep, o1183, nx909]
lemma o1185 : next^[185] 1 = 919 := by
  rw [itstep, o1184, nx911]
lemma o1186 : next^[186] 1 = 929 := by
  rw [itstep, o1185, nx919]
lemma o1187 : next^[187] 1 = 931 := by
  rw [itstep, o1186, nx929]
lemma o1188 : next^[188] 1 = 935 := by
  rw [itstep, o1187, nx931]
lemma o1189 : next^[189] 1 = 949 := by
  rw [itstep, o1188, nx935]
lemma o1190 : next^[190] 1 = 953 := by
  rw [itstep, o1189, nx949]
lemma o1191 : next^[191] 1 = 955 := by
  rw [itstep, o1190, nx953]
lemma o1192 : next^[192] 1 = 969 := by
  rw [itstep, o1191, nx955]
lemma o1193 : next^[193] 1 = 971 := by
  rw [itstep, o1192, nx969]
lemma o1194 : next^[194] 1 = 975 := by
  rw [itstep, o1193, nx971]
lemma o1195 : next^[195] 1 = 977 := by
  rw [itstep, o1194, nx975]
lemma o1196 : next^[196] 1 = 985 := by
  rw [itstep, o1195, nx977]
lemma o1197 : next^[197] 1 = 987 := by
  rw [itstep, o1196, nx985]
lemma o1198 : next^[198] 1 = 989 := by
  rw [itstep, o1197, nx987]
lemma o1199 : next^[199] 1 = 991 := by
  rw [itstep, o1198, nx989]
lemma o1200 : next^[200] 1 = 1017 := by
  rw [itstep, o1199, nx991]
lemma o1201 : next^[201] 1 = 1027 := by
  rw [itstep, o1200, nx1017]
lemma o1202 : next^[202] 1 = 1029 := by
  rw [itstep, o1201, nx1027]
lemma o1203 : next^[203] 1 = 1031 := by
  rw [itstep, o1202, nx1029]
lemma o1204 : next^[204] 1 = 1047 := by
  rw [itstep, o1203, nx1031]
lemma o1205 : next^[205] 1 = 1069 := by
  rw [itstep, o1204, nx1047]
lemma o1206 : next^[206] 1 = 1071 := by
  rw [itstep, o1205, nx1069]
lemma o1207 : next^[207] 1 = 1075 := by
  rw [itstep, o1206, nx1071]
lemma o1208 : next^[208] 1 = 1079 := by
  rw [itstep, o1207, nx1075]
lemma o1209 : next^[209] 1 = 1093 := by
  rw [itstep, o1208, nx1079]
lemma o1210 : next^[210] 1 = 1113 := by
  rw [itstep, o1209, nx1093]
lemma o1211 : next^[211] 1 = 1117 := by
  rw [itstep, o1210, nx1113]
lemma o1212 : next^[212] 1 = 1125 := by
  rw [itstep, o1211, nx1117]
lemma o1213 : next^[213] 1 = 1139 := by
  rw [itstep, o1212, nx1125]
lemma o1214 : next^[214] 1 = 1155 := by
  rw [itstep, o1213, nx1139]
lemma o1215 : next^[215] 1 = 1157 := by
  rw [itstep, o1214, nx1155]
lemma o1216 : next^[216] 1 = 1177 := by
  rw [itstep, o1215, nx1157]
lemma o1217 : next^[217] 1 = 1179 := by
  rw [itstep, o1216, nx1177]
lemma o1218 : next^[218] 1 = 1181 := by
  rw [itstep, o1217, nx1179]
lemma o1219 : next^[219] 1 = 1185 := by
  rw [itstep, o1218, nx1181]
lemma o1220 : next^[220] 1 = 1187 := by
  rw [itstep, o1219, nx1185]
lemma o1221 : next^[221] 1 = 1197 := by
  rw [itstep, o1220, nx1187]
lemma o1222 : next^[222] 1 = 1199 := by
  rw [itstep, o1221, nx1197]
lemma o1223 : next^[223] 1 = 1209 := by
  rw [itstep, o1222, nx1199]
lemma o1224 : next^[224] 1 = 1213 := by
  rw [itstep, o1223, nx1209]
lemma o1225 : next^[225] 1 = 1217 := by
  rw [itstep, o1224, nx1213]
lemma o1226 : next^[226] 1 = 1225 := by
  rw [itstep, o1225, nx1217]
lemma o1227 : next^[227] 1 = 1227 := by
  rw [itstep, o1226, nx1225]
lemma o1228 : next^[228] 1 = 1237 := by
  rw [itstep, o1227, nx1227]
lemma o1229 : next^[229] 1 = 1245 := by
  rw [itstep, o1228, nx1237]
lemma o1230 : next^[230] 1 = 1249 := by
  rw [itstep, o1229, nx1245]
lemma o1231 : next^[231] 1 = 1263 := by
  rw [itstep, o1230, nx1249]
lemma o1232 : next^[232] 1 = 1267 := by
  rw [itstep, o1231, nx1263]
lemma o1233 : next^[233] 1 = 1269 := by
  rw [itstep, o1232, nx1267]
lemma o1234 : next^[234] 1 = 1283 := by
  rw [itstep, o1233, nx1269]
lemma o1235 : next^[235] 1 = 1285 := by
  rw [itstep, o1234, nx1283]
lemma o1236 : next^[236] 1 = 1293 := by
  rw [itstep, o1235, nx1285]
lemma o1237 : next^[237] 1 = 1295 := by
  rw [itstep, o1236, nx1293]
lemma o1238 : next^[238] 1 = 1299 := by
  rw [itstep, o1237, nx1295]
lemma o1239 : next^[239] 1 = 1309 := by
  rw [itstep, o1238, nx1299]
lemma o1240 : next^[240] 1 = 1311 := by
  rw [itstep, o1239, nx1309]
lemma o1241 : next^[241] 1 = 1321 := by
  rw [itstep, o1240, nx1311]
lemma o1242 : next^[242] 1 = 1325 := by
  rw [itstep, o1241, nx1321]
lemma o1243 : next^[243] 1 = 1339 := by
  rw [itstep, o1242, nx1325]
lemma o1244 : next^[244] 1 = 1341 := by
  rw [itstep, o1243, nx1339]
lemma o1245 : next^[245] 1 = 1345 := by
  rw [itstep, o1244, nx1341]
lemma o1246 : next^[246] 1 = 1359 := by
  rw [itstep, o1245, nx1345]
lemma o1247 : next^[247] 1 = 1361 := by
  rw [itstep, o1246, nx1359]
lemma o1248 : next^[248] 1 = 1369 := by
  rw [itstep, o1247, nx1361]
lemma o1249 : next^[249] 1 = 1373 := by
  rw [itstep, o1248, nx1369]
lemma o1250 : next^[250] 1 = 1381 := by
  rw [itstep, o1249, nx1373]
lemma o1251 : next^[251] 1 = 1391 := by
  rw [itstep, o1250, nx1381]
lemma o1252 : next^[252] 1 = 1395 := by
  rw [itstep, o1251, nx1391]
lemma o1253 : next^[253] 1 = 1411 := by
  rw [itstep, o1252, nx1395]
lemma o1254 : next^[254] 1 = 1419 := by
  rw [itstep, o1253, nx1411]
lemma o1255 : next^[255] 1 = 1421 := by
  rw [itstep, o1254, nx1419]
lemma o1256 : next^[256] 1 = 1429 := by
  rw [itstep, o1255, nx1421]
lemma o1257 : next^[257] 1 = 1431 := by
  rw [itstep, o1256, nx1429]
lemma o1258 : next^[258] 1 = 1435 := by
  rw [itstep, o1257, nx1431]
lemma o1259 : next^[259] 1 = 1457 := by
  rw [itstep, o1258, nx1435]
lemma o1260 : next^[260] 1 = 1459 := by
  rw [itstep, o1259, nx1457]
lemma o1261 : next^[261] 1 = 1473 := by
  rw [itstep, o1260, nx1459]
lemma o1262 : next^[262] 1 = 1475 := by
  rw [itstep, o1261, nx1473]
lemma o1263 : next^[263] 1 = 1491 := by
  rw [itstep, o1262, nx1475]
lemma o1264 : next^[264] 1 = 1499 := by
  rw [itstep, o1263, nx1491]
lemma o1265 : next^[265] 1 = 1509 := by
  rw [itstep, o1264, nx1499]
lemma o1266 : next^[266] 1 = 1529 := by
  rw [itstep, o1265, nx1509]
lemma o1267 : next^[267] 1 = 1533 := by
  rw [itstep, o1266, nx1529]

theorem ok1 : ∃ i j : ℕ, next^[i] 1 = next^[j] 1 := by
  exact ⟨0, 0, by rw [it0]⟩
theorem ok2 : ∃ i j : ℕ, next^[i] 2 = next^[j] 1 := by
  exact ⟨1, 1, by rw [itstep, it0, nx2, o11]⟩
theorem ok3 : ∃ i j : ℕ, next^[i] 3 = next^[j] 1 := by
  exact ⟨0, 1, by rw [it0, o11]⟩
theorem ok4 : ∃ i j : ℕ, next^[i] 4 = next^[j] 1 := by
  exact ⟨1, 2, by rw [itstep, it0, nx4, o12]⟩
theorem ok5 : ∃ i j : ℕ, next^[i] 5 = next^[j] 1 := by
  exact ⟨0, 2, by rw [it0, o12]⟩
theorem ok6 : ∃ i j : ℕ, next^[i] 6 = next^[j] 1 := by
  exact ⟨1, 3, by rw [itstep, it0, nx6, o13]⟩
theorem ok7 : ∃ i j : ℕ, next^[i] 7 = next^[j] 1 := by
  exact ⟨0, 3, by rw [it0, o13]⟩
theorem ok8 : ∃ i j : ℕ, next^[i] 8 = next^[j] 1 := by
  exact ⟨2, 6, by rw [itstep, itstep, it0, nx8, nx13, o16]⟩
theorem ok9 : ∃ i j : ℕ, next^[i] 9 = next^[j] 1 := by
  exact ⟨0, 4, by rw [it0, o14]⟩
theorem ok10 : ∃ i j : ℕ, next^[i] 10 = next^[j] 1 := by
  exact ⟨1, 5, by rw [itstep, it0, nx10, o15]⟩
theorem ok11 : ∃ i j : ℕ, next^[i] 11 = next^[j] 1 := by
  exact ⟨0, 5, by rw [it0, o15]⟩
theorem ok12 : ∃ i j : ℕ, next^[i] 12 = next^[j] 1 := by
  exact ⟨2, 6, by rw [itstep, itstep, it0, nx12, nx13, o16]⟩
theorem ok13 : ∃ i j : ℕ, next^[i] 13 = next^[j] 1 := by
  exact ⟨1, 6, by rw [itstep, it0, nx13, o16]⟩
theorem ok14 : ∃ i j : ℕ, next^[i] 14 = next^[j] 1 := by
  exact ⟨1, 6, by rw [itstep, it0, nx14, o16]⟩
theorem ok15 : ∃ i j : ℕ, next^[i] 15 = next^[j] 1 := by
  exact ⟨0, 6, by rw [it0, o16]⟩
theorem ok16 : ∃ i j : ℕ, next^[i] 16 = next^[j] 1 := by
  exact ⟨1, 9, by rw [itstep, it0, nx16, o19]⟩
theorem ok17 : ∃ i j : ℕ, next^[i] 17 = next^[j] 1 := by
  exact ⟨0, 7, by rw [it0, o17]⟩
theorem ok18 : ∃ i j : ℕ, next^[i] 18 = next^[j] 1 := by
  exact ⟨2, 10, by rw [itstep, itstep, it0, nx18, nx23, o110]⟩
theorem ok19 : ∃ i j : ℕ, next^[i] 19 = next^[j] 1 := by
  exact ⟨0, 8, by rw [it0, o18]⟩
theorem ok20 : ∃ i j : ℕ, next^[i] 20 = next^[j] 1 := by
  exact ⟨1, 9, by rw [itstep, it0, nx20, o19]⟩
theorem ok21 : ∃ i j : ℕ, next^[i] 21 = next^[j] 1 := by
  exact ⟨0, 9, by rw [it0, o19]⟩
theorem ok22 : ∃ i j : ℕ, next^[i] 22 = next^[j] 1 := by
  exact ⟨2, 10, by rw [itstep, itstep, it0, nx22, nx23, o110]⟩
theorem ok23 : ∃ i j : ℕ, next^[i] 23 = next^[j] 1 := by
  exact ⟨1, 10, by rw [itstep, it0, nx23, o110]⟩
theorem ok24 : ∃ i j : ℕ, next^[i] 24 = next^[j] 1 := by
  exact ⟨1, 10, by rw [itstep, it0, nx24, o110]⟩
theorem ok25 : ∃ i j : ℕ, next^[i] 25 = next^[j] 1 := by
  exact ⟨0, 10, by rw [it0, o110]⟩
theorem ok26 : ∃ i j : ℕ, next^[i] 26 = next^[j] 1 := by
  exact ⟨2, 11, by rw [itstep, itstep, it0, nx26, nx27, o111]⟩
theorem ok27 : ∃ i j : ℕ, next^[i] 27 = next^[j] 1 := by
  exact ⟨1, 11, by rw [itstep, it0, nx27, o111]⟩
theorem ok28 : ∃ i j : ℕ, next^[i] 28 = next^[j] 1 := by
  exact ⟨2, 13, by rw [itstep, itstep, it0, nx28, nx33, o113]⟩
theorem ok29 : ∃ i j : ℕ, next^[i] 29 = next^[j] 1 := by
  exact ⟨0, 11, by rw [it0, o111]⟩
theorem ok30 : ∃ i j : ℕ, next^[i] 30 = next^[j] 1 := by
  exact ⟨1, 14, by rw [itstep, it0, nx30, o114]⟩
theorem ok31 : ∃ i j : ℕ, next^[i] 31 = next^[j] 1 := by
  exact ⟨0, 12, by rw [it0, o112]⟩
theorem ok32 : ∃ i j : ℕ, next^[i] 32 = next^[j] 1 := by
  exact ⟨2, 13, by rw [itstep, itstep, it0, nx32, nx33, o113]⟩
theorem ok33 : ∃ i j : ℕ, next^[i] 33 = next^[j] 1 := by
  exact ⟨1, 13, by rw [itstep, it0, nx33, o113]⟩
theorem ok34 : ∃ i j : ℕ, next^[i] 34 = next^[j] 1 := by
  exact ⟨1, 13, by rw [itstep, it0, nx34, o113]⟩
theorem ok35 : ∃ i j : ℕ, next^[i] 35 = next^[j] 1 := by
  exact ⟨0, 13, by rw [it0, o113]⟩
theorem ok36 : ∃ i j : ℕ, next^[i] 36 = next^[j] 1 := by
  exact ⟨1, 14, by rw [itstep, it0, nx36, o114]⟩
theorem ok37 : ∃ i j : ℕ, next^[i] 37 = next^[j] 1 := by
  exact ⟨0, 14, by rw [it0, o114]⟩
theorem ok38 : ∃ i j : ℕ, next^[i] 38 = next^[j] 1 := by
  exact ⟨1, 17, by rw [itstep, it0, nx38, o117]⟩
theorem ok39 : ∃ i j : ℕ, next^[i] 39 = next^[j] 1 := by
  exact ⟨0, 15, by rw [it0, o115]⟩
theorem ok40 : ∃ i j : ℕ, next^[i] 40 = next^[j] 1 := by
  exact ⟨2, 18, by rw [itstep, itstep, it0, nx40, nx47, o118]⟩
theorem ok41 : ∃ i j : ℕ, next^[i] 41 = next^[j] 1 := by
  exact ⟨3, 18, by rw [itstep, itstep, itstep, it0, nx41, nx45, nx47, o118]⟩
theorem ok42 : ∃ i j : ℕ, next^[i] 42 = next^[j] 1 := by
  exact ⟨4, 18, by rw [itstep, itstep, itstep, itstep, it0, nx42, nx43, nx45, nx47, o118]⟩
theorem ok43 : ∃ i j : ℕ, next^[i] 43 = next^[j] 1 := by
  exact ⟨3, 18, by rw [itstep, itstep, itstep, it0, nx43, nx45, nx47, o118]⟩
theorem ok44 : ∃ i j : ℕ, next^[i] 44 = next^[j] 1 := by
  exact ⟨1, 16, by rw [itstep, it0, nx44, o116]⟩
theorem ok45 : ∃ i j : ℕ, next^[i] 45 = next^[j] 1 := by
  exact ⟨2, 18, by rw [itstep, itstep, it0, nx45, nx47, o118]⟩
theorem ok46 : ∃ i j : ℕ, next^[i] 46 = next^[j] 1 := by
  exact ⟨2, 18, by rw [itstep, itstep, it0, nx46, nx47, o118]⟩
theorem ok47 : ∃ i j : ℕ, next^[i] 47 = next^[j] 1 := by
  exact ⟨1, 18, by rw [itstep, it0, nx47, o118]⟩
theorem ok48 : ∃ i j : ℕ, next^[i] 48 = next^[j] 1 := by
  exact ⟨2, 19, by rw [itstep, itstep, it0, nx48, nx53, o119]⟩
theorem ok49 : ∃ i j : ℕ, next^[i] 49 = next^[j] 1 := by
  exact ⟨0, 16, by rw [it0, o116]⟩
theorem ok50 : ∃ i j : ℕ, next^[i] 50 = next^[j] 1 := by
  exact ⟨1, 17, by rw [itstep, it0, nx50, o117]⟩
theorem ok51 : ∃ i j : ℕ, next^[i] 51 = next^[j] 1 := by
  exact ⟨0, 17, by rw [it0, o117]⟩
theorem ok52 : ∃ i j : ℕ, next^[i] 52 = next^[j] 1 := by
  exact ⟨2, 19, by rw [itstep, itstep, it0, nx52, nx53, o119]⟩
theorem ok53 : ∃ i j : ℕ, next^[i] 53 = next^[j] 1 := by
  exact ⟨1, 19, by rw [itstep, it0, nx53, o119]⟩
theorem ok54 : ∃ i j : ℕ, next^[i] 54 = next^[j] 1 := by
  exact ⟨1, 18, by rw [itstep, it0, nx54, o118]⟩
theorem ok55 : ∃ i j : ℕ, next^[i] 55 = next^[j] 1 := by
  exact ⟨0, 18, by rw [it0, o118]⟩
theorem ok56 : ∃ i j : ℕ, next^[i] 56 = next^[j] 1 := by
  exact ⟨1, 21, by rw [itstep, it0, nx56, o121]⟩
theorem ok57 : ∃ i j : ℕ, next^[i] 57 = next^[j] 1 := by
  exact ⟨0, 19, by rw [it0, o119]⟩
theorem ok58 : ∃ i j : ℕ, next^[i] 58 = next^[j] 1 := by
  exact ⟨4, 24, by rw [itstep, itstep, itstep, itstep, it0, nx58, nx63, nx65, nx67, o124]⟩
theorem ok59 : ∃ i j : ℕ, next^[i] 59 = next^[j] 1 := by
  exact ⟨0, 20, by rw [it0, o120]⟩
theorem ok60 : ∃ i j : ℕ, next^[i] 60 = next^[j] 1 := by
  exact ⟨1, 21, by rw [itstep, it0, nx60, o121]⟩
theorem ok61 : ∃ i j : ℕ, next^[i] 61 = next^[j] 1 := by
  exact ⟨0, 21, by rw [it0, o121]⟩
theorem ok62 : ∃ i j : ℕ, next^[i] 62 = next^[j] 1 := by
  exact ⟨2, 24, by rw [itstep, itstep, it0, nx62, nx67, o124]⟩
theorem ok63 : ∃ i j : ℕ, next^[i] 63 = next^[j] 1 := by
  exact ⟨3, 24, by rw [itstep, itstep, itstep, it0, nx63, nx65, nx67, o124]⟩
theorem ok64 : ∃ i j : ℕ, next^[i] 64 = next^[j] 1 := by
  exact ⟨3, 24, by rw [itstep, itstep, itstep, it0, nx64, nx65, nx67, o124]⟩
theorem ok65 : ∃ i j : ℕ, next^[i] 65 = next^[j] 1 := by
  exact ⟨2, 24, by rw [itstep, itstep, it0, nx65, nx67, o124]⟩
theorem ok66 : ∃ i j : ℕ, next^[i] 66 = next^[j] 1 := by
  exact ⟨2, 24, by rw [itstep, itstep, it0, nx66, nx67, o124]⟩
theorem ok67 : ∃ i j : ℕ, next^[i] 67 = next^[j] 1 := by
  exact ⟨1, 24, by rw [itstep, it0, nx67, o124]⟩
theorem ok68 : ∃ i j : ℕ, next^[i] 68 = next^[j] 1 := by
  exact ⟨2, 24, by rw [itstep, itstep, it0, nx68, nx75, o124]⟩
theorem ok69 : ∃ i j : ℕ, next^[i] 69 = next^[j] 1 := by
  exact ⟨0, 22, by rw [it0, o122]⟩
theorem ok70 : ∃ i j : ℕ, next^[i] 70 = next^[j] 1 := by
  exact ⟨2, 26, by rw [itstep, itstep, it0, nx70, nx71, o126]⟩
theorem ok71 : ∃ i j : ℕ, next^[i] 71 = next^[j] 1 := by
  exact ⟨1, 26, by rw [itstep, it0, nx71, o126]⟩
theorem ok72 : ∃ i j : ℕ, next^[i] 72 = next^[j] 1 := by
  exact ⟨1, 25, by rw [itstep, it0, nx72, o125]⟩
theorem ok73 : ∃ i j : ℕ, next^[i] 73 = next^[j] 1 := by
  exact ⟨0, 23, by rw [it0, o123]⟩
theorem ok74 : ∃ i j : ℕ, next^[i] 74 = next^[j] 1 := by
  exact ⟨2, 24, by rw [itstep, itstep, it0, nx74, nx75, o124]⟩
theorem ok75 : ∃ i j : ℕ, next^[i] 75 = next^[j] 1 := by
  exact ⟨1, 24, by rw [itstep, it0, nx75, o124]⟩
theorem ok76 : ∃ i j : ℕ, next^[i] 76 = next^[j] 1 := by
  exact ⟨1, 24, by rw [itstep, it0, nx76, o124]⟩
theorem ok77 : ∃ i j : ℕ, next^[i] 77 = next^[j] 1 := by
  exact ⟨0, 24, by rw [it0, o124]⟩
theorem ok78 : ∃ i j : ℕ, next^[i] 78 = next^[j] 1 := by
  exact ⟨4, 27, by rw [itstep, itstep, itstep, itstep, it0, nx78, nx83, nx85, nx87, o127]⟩
theorem ok79 : ∃ i j : ℕ, next^[i] 79 = next^[j] 1 := by
  exact ⟨0, 25, by rw [it0, o125]⟩
theorem ok80 : ∃ i j : ℕ, next^[i] 80 = next^[j] 1 := by
  exact ⟨1, 26, by rw [itstep, it0, nx80, o126]⟩
theorem ok81 : ∃ i j : ℕ, next^[i] 81 = next^[j] 1 := by
  exact ⟨0, 26, by rw [it0, o126]⟩
theorem ok82 : ∃ i j : ℕ, next^[i] 82 = next^[j] 1 := by
  exact ⟨2, 27, by rw [itstep, itstep, it0, nx82, nx87, o127]⟩
theorem ok83 : ∃ i j : ℕ, next^[i] 83 = next^[j] 1 := by
  exact ⟨3, 27, by rw [itstep, itstep, itstep, it0, nx83, nx85, nx87, o127]⟩
theorem ok84 : ∃ i j : ℕ, next^[i] 84 = next^[j] 1 := by
  exact ⟨1, 27, by rw [itstep, it0, nx84, o127]⟩
theorem ok85 : ∃ i j : ℕ, next^[i] 85 = next^[j] 1 := by
  exact ⟨2, 27, by rw [itstep, itstep, it0, nx85, nx87, o127]⟩
theorem ok86 : ∃ i j : ℕ, next^[i] 86 = next^[j] 1 := by
  exact ⟨1, 28, by rw [itstep, it0, nx86, o128]⟩
theorem ok87 : ∃ i j : ℕ, next^[i] 87 = next^[j] 1 := by
  exact ⟨1, 27, by rw [itstep, it0, nx87, o127]⟩
theorem ok88 : ∃ i j : ℕ, next^[i] 88 = next^[j] 1 := by
  exact ⟨2, 29, by rw [itstep, itstep, it0, nx88, nx93, o129]⟩
theorem ok89 : ∃ i j : ℕ, next^[i] 89 = next^[j] 1 := by
  exact ⟨0, 27, by rw [it0, o127]⟩
theorem ok90 : ∃ i j : ℕ, next^[i] 90 = next^[j] 1 := by
  exact ⟨1, 28, by rw [itstep, it0, nx90, o128]⟩
theorem ok91 : ∃ i j : ℕ, next^[i] 91 = next^[j] 1 := by
  exact ⟨0, 28, by rw [it0, o128]⟩
theorem ok92 : ∃ i j : ℕ, next^[i] 92 = next^[j] 1 := by
  exact ⟨2, 29, by rw [itstep, itstep, it0, nx92, nx93, o129]⟩
theorem ok93 : ∃ i j : ℕ, next^[i] 93 = next^[j] 1 := by
  exact ⟨1, 29, by rw [itstep, it0, nx93, o129]⟩
theorem ok94 : ∃ i j : ℕ, next^[i] 94 = next^[j] 1 := by
  exact ⟨1, 29, by rw [itstep, it0, nx94, o129]⟩
theorem ok95 : ∃ i j : ℕ, next^[i] 95 = next^[j] 1 := by
  exact ⟨0, 29, by rw [it0, o129]⟩
theorem ok96 : ∃ i j : ℕ, next^[i] 96 = next^[j] 1 := by
  exact ⟨2, 31, by rw [itstep, itstep, it0, nx96, nx101, o131]⟩
theorem ok97 : ∃ i j : ℕ, next^[i] 97 = next^[j] 1 := by
  exact ⟨4, 35, by rw [itstep, itstep, itstep, itstep, it0, nx97, nx99, nx109, nx113, o135]⟩
theorem ok98 : ∃ i j : ℕ, next^[i] 98 = next^[j] 1 := by
  exact ⟨3, 33, by rw [itstep, itstep, itstep, it0, nx98, nx111, nx115, o133]⟩
theorem ok99 : ∃ i j : ℕ, next^[i] 99 = next^[j] 1 := by
  exact ⟨3, 35, by rw [itstep, itstep, itstep, it0, nx99, nx109, nx113, o135]⟩
theorem ok100 : ∃ i j : ℕ, next^[i] 100 = next^[j] 1 := by
  exact ⟨1, 32, by rw [itstep, it0, nx100, o132]⟩
theorem ok101 : ∃ i j : ℕ, next^[i] 101 = next^[j] 1 := by
  exact ⟨1, 31, by rw [itstep, it0, nx101, o131]⟩
theorem ok102 : ∃ i j : ℕ, next^[i] 102 = next^[j] 1 := by
  exact ⟨1, 30, by rw [itstep, it0, nx102, o130]⟩
theorem ok103 : ∃ i j : ℕ, next^[i] 103 = next^[j] 1 := by
  exact ⟨0, 30, by rw [it0, o130]⟩
theorem ok104 : ∃ i j : ℕ, next^[i] 104 = next^[j] 1 := by
  exact ⟨1, 31, by rw [itstep, it0, nx104, o131]⟩
theorem ok105 : ∃ i j : ℕ, next^[i] 105 = next^[j] 1 := by
  exact ⟨0, 31, by rw [it0, o131]⟩
theorem ok106 : ∃ i j : ℕ, next^[i] 106 = next^[j] 1 := by
  exact ⟨1, 34, by rw [itstep, it0, nx106, o134]⟩
theorem ok107 : ∃ i j : ℕ, next^[i] 107 = next^[j] 1 := by
  exact ⟨0, 32, by rw [it0, o132]⟩
theorem ok108 : ∃ i j : ℕ, next^[i] 108 = next^[j] 1 := by
  exact ⟨2, 33, by rw [itstep, itstep, it0, nx108, nx115, o133]⟩
theorem ok109 : ∃ i j : ℕ, next^[i] 109 = next^[j] 1 := by
  exact ⟨2, 35, by rw [itstep, itstep, it0, nx109, nx113, o135]⟩
theorem ok110 : ∃ i j : ℕ, next^[i] 110 = next^[j] 1 := by
  exact ⟨3, 33, by rw [itstep, itstep, itstep, it0, nx110, nx111, nx115, o133]⟩
theorem ok111 : ∃ i j : ℕ, next^[i] 111 = next^[j] 1 := by
  exact ⟨2, 33, by rw [itstep, itstep, it0, nx111, nx115, o133]⟩
theorem ok112 : ∃ i j : ℕ, next^[i] 112 = next^[j] 1 := by
  exact ⟨2, 35, by rw [itstep, itstep, it0, nx112, nx113, o135]⟩
theorem ok113 : ∃ i j : ℕ, next^[i] 113 = next^[j] 1 := by
  exact ⟨1, 35, by rw [itstep, it0, nx113, o135]⟩
theorem ok114 : ∃ i j : ℕ, next^[i] 114 = next^[j] 1 := by
  exact ⟨1, 34, by rw [itstep, it0, nx114, o134]⟩
theorem ok115 : ∃ i j : ℕ, next^[i] 115 = next^[j] 1 := by
  exact ⟨1, 33, by rw [itstep, it0, nx115, o133]⟩
theorem ok116 : ∃ i j : ℕ, next^[i] 116 = next^[j] 1 := by
  exact ⟨1, 33, by rw [itstep, it0, nx116, o133]⟩
theorem ok117 : ∃ i j : ℕ, next^[i] 117 = next^[j] 1 := by
  exact ⟨0, 33, by rw [it0, o133]⟩
theorem ok118 : ∃ i j : ℕ, next^[i] 118 = next^[j] 1 := by
  exact ⟨3, 37, by rw [itstep, itstep, itstep, it0, nx118, nx123, nx127, o137]⟩
theorem ok119 : ∃ i j : ℕ, next^[i] 119 = next^[j] 1 := by
  exact ⟨0, 34, by rw [it0, o134]⟩
theorem ok120 : ∃ i j : ℕ, next^[i] 120 = next^[j] 1 := by
  exact ⟨2, 37, by rw [itstep, itstep, it0, nx120, nx127, o137]⟩
theorem ok121 : ∃ i j : ℕ, next^[i] 121 = next^[j] 1 := by
  exact ⟨0, 35, by rw [it0, o135]⟩
theorem ok122 : ∃ i j : ℕ, next^[i] 122 = next^[j] 1 := by
  exact ⟨3, 37, by rw [itstep, itstep, itstep, it0, nx122, nx123, nx127, o137]⟩
theorem ok123 : ∃ i j : ℕ, next^[i] 123 = next^[j] 1 := by
  exact ⟨2, 37, by rw [itstep, itstep, it0, nx123, nx127, o137]⟩
theorem ok124 : ∃ i j : ℕ, next^[i] 124 = next^[j] 1 := by
  exact ⟨1, 36, by rw [itstep, it0, nx124, o136]⟩
theorem ok125 : ∃ i j : ℕ, next^[i] 125 = next^[j] 1 := by
  exact ⟨0, 36, by rw [it0, o136]⟩
theorem ok126 : ∃ i j : ℕ, next^[i] 126 = next^[j] 1 := by
  exact ⟨2, 37, by rw [itstep, itstep, it0, nx126, nx127, o137]⟩
theorem ok127 : ∃ i j : ℕ, next^[i] 127 = next^[j] 1 := by
  exact ⟨1, 37, by rw [itstep, it0, nx127, o137]⟩
theorem ok128 : ∃ i j : ℕ, next^[i] 128 = next^[j] 1 := by
  exact ⟨2, 39, by rw [itstep, itstep, it0, nx128, nx133, o139]⟩
theorem ok129 : ∃ i j : ℕ, next^[i] 129 = next^[j] 1 := by
  exact ⟨0, 37, by rw [it0, o137]⟩
theorem ok130 : ∃ i j : ℕ, next^[i] 130 = next^[j] 1 := by
  exact ⟨3, 42, by rw [itstep, itstep, itstep, it0, nx130, nx137, nx145, o142]⟩
theorem ok131 : ∃ i j : ℕ, next^[i] 131 = next^[j] 1 := by
  exact ⟨0, 38, by rw [it0, o138]⟩
theorem ok132 : ∃ i j : ℕ, next^[i] 132 = next^[j] 1 := by
  exact ⟨2, 39, by rw [itstep, itstep, it0, nx132, nx133, o139]⟩
theorem ok133 : ∃ i j : ℕ, next^[i] 133 = next^[j] 1 := by
  exact ⟨1, 39, by rw [itstep, it0, nx133, o139]⟩
theorem ok134 : ∃ i j : ℕ, next^[i] 134 = next^[j] 1 := by
  exact ⟨1, 41, by rw [itstep, it0, nx134, o141]⟩
theorem ok135 : ∃ i j : ℕ, next^[i] 135 = next^[j] 1 := by
  exact ⟨0, 39, by rw [it0, o139]⟩
theorem ok136 : ∃ i j : ℕ, next^[i] 136 = next^[j] 1 := by
  exact ⟨3, 42, by rw [itstep, itstep, itstep, it0, nx136, nx137, nx145, o142]⟩
theorem ok137 : ∃ i j : ℕ, next^[i] 137 = next^[j] 1 := by
  exact ⟨2, 42, by rw [itstep, itstep, it0, nx137, nx145, o142]⟩
theorem ok138 : ∃ i j : ℕ, next^[i] 138 = next^[j] 1 := by
  exact ⟨3, 42, by rw [itstep, itstep, itstep, it0, nx138, nx143, nx145, o142]⟩
theorem ok139 : ∃ i j : ℕ, next^[i] 139 = next^[j] 1 := by
  exact ⟨0, 40, by rw [it0, o140]⟩
theorem ok140 : ∃ i j : ℕ, next^[i] 140 = next^[j] 1 := by
  exact ⟨1, 41, by rw [itstep, it0, nx140, o141]⟩
theorem ok141 : ∃ i j : ℕ, next^[i] 141 = next^[j] 1 := by
  exact ⟨0, 41, by rw [it0, o141]⟩
theorem ok142 : ∃ i j : ℕ, next^[i] 142 = next^[j] 1 := by
  exact ⟨2, 42, by rw [itstep, itstep, it0, nx142, nx147, o142]⟩
theorem ok143 : ∃ i j : ℕ, next^[i] 143 = next^[j] 1 := by
  exact ⟨2, 42, by rw [itstep, itstep, it0, nx143, nx145, o142]⟩
theorem ok144 : ∃ i j : ℕ, next^[i] 144 = next^[j] 1 := by
  exact ⟨2, 42, by rw [itstep, itstep, it0, nx144, nx145, o142]⟩
theorem ok145 : ∃ i j : ℕ, next^[i] 145 = next^[j] 1 := by
  exact ⟨1, 42, by rw [itstep, it0, nx145, o142]⟩
theorem ok146 : ∃ i j : ℕ, next^[i] 146 = next^[j] 1 := by
  exact ⟨2, 42, by rw [itstep, itstep, it0, nx146, nx147, o142]⟩
theorem ok147 : ∃ i j : ℕ, next^[i] 147 = next^[j] 1 := by
  exact ⟨1, 42, by rw [itstep, it0, nx147, o142]⟩
theorem ok148 : ∃ i j : ℕ, next^[i] 148 = next^[j] 1 := by
  exact ⟨2, 44, by rw [itstep, itstep, it0, nx148, nx153, o144]⟩
theorem ok149 : ∃ i j : ℕ, next^[i] 149 = next^[j] 1 := by
  exact ⟨0, 42, by rw [it0, o142]⟩
theorem ok150 : ∃ i j : ℕ, next^[i] 150 = next^[j] 1 := by
  exact ⟨1, 45, by rw [itstep, it0, nx150, o145]⟩
theorem ok151 : ∃ i j : ℕ, next^[i] 151 = next^[j] 1 := by
  exact ⟨0, 43, by rw [it0, o143]⟩
theorem ok152 : ∃ i j : ℕ, next^[i] 152 = next^[j] 1 := by
  exact ⟨2, 44, by rw [itstep, itstep, it0, nx152, nx153, o144]⟩
theorem ok153 : ∃ i j : ℕ, next^[i] 153 = next^[j] 1 := by
  exact ⟨1, 44, by rw [itstep, it0, nx153, o144]⟩
theorem ok154 : ∃ i j : ℕ, next^[i] 154 = next^[j] 1 := by
  exact ⟨1, 44, by rw [itstep, it0, nx154, o144]⟩
theorem ok155 : ∃ i j : ℕ, next^[i] 155 = next^[j] 1 := by
  exact ⟨0, 44, by rw [it0, o144]⟩
theorem ok156 : ∃ i j : ℕ, next^[i] 156 = next^[j] 1 := by
  exact ⟨2, 47, by rw [itstep, itstep, it0, nx156, nx167, o147]⟩
theorem ok157 : ∃ i j : ℕ, next^[i] 157 = next^[j] 1 := by
  exact ⟨0, 45, by rw [it0, o145]⟩
theorem ok158 : ∃ i j : ℕ, next^[i] 158 = next^[j] 1 := by
  exact ⟨2, 46, by rw [itstep, itstep, it0, nx158, nx163, o146]⟩
theorem ok159 : ∃ i j : ℕ, next^[i] 159 = next^[j] 1 := by
  exact ⟨2, 46, by rw [itstep, itstep, it0, nx159, nx161, o146]⟩
theorem ok160 : ∃ i j : ℕ, next^[i] 160 = next^[j] 1 := by
  exact ⟨2, 47, by rw [itstep, itstep, it0, nx160, nx167, o147]⟩
theorem ok161 : ∃ i j : ℕ, next^[i] 161 = next^[j] 1 := by
  exact ⟨1, 46, by rw [itstep, it0, nx161, o146]⟩
theorem ok162 : ∃ i j : ℕ, next^[i] 162 = next^[j] 1 := by
  exact ⟨2, 46, by rw [itstep, itstep, it0, nx162, nx163, o146]⟩
theorem ok163 : ∃ i j : ℕ, next^[i] 163 = next^[j] 1 := by
  exact ⟨1, 46, by rw [itstep, it0, nx163, o146]⟩
theorem ok164 : ∃ i j : ℕ, next^[i] 164 = next^[j] 1 := by
  exact ⟨1, 48, by rw [itstep, it0, nx164, o148]⟩
theorem ok165 : ∃ i j : ℕ, next^[i] 165 = next^[j] 1 := by
  exact ⟨0, 46, by rw [it0, o146]⟩
theorem ok166 : ∃ i j : ℕ, next^[i] 166 = next^[j] 1 := by
  exact ⟨2, 47, by rw [itstep, itstep, it0, nx166, nx167, o147]⟩
theorem ok167 : ∃ i j : ℕ, next^[i] 167 = next^[j] 1 := by
  exact ⟨1, 47, by rw [itstep, it0, nx167, o147]⟩
theorem ok168 : ∃ i j : ℕ, next^[i] 168 = next^[j] 1 := by
  exact ⟨3, 51, by rw [itstep, itstep, itstep, it0, nx168, nx173, nx175, o151]⟩
theorem ok169 : ∃ i j : ℕ, next^[i] 169 = next^[j] 1 := by
  exact ⟨0, 47, by rw [it0, o147]⟩
theorem ok170 : ∃ i j : ℕ, next^[i] 170 = next^[j] 1 := by
  exact ⟨5, 51, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx170, nx181, nx185, nx187, nx189, o151]⟩
theorem ok171 : ∃ i j : ℕ, next^[i] 171 = next^[j] 1 := by
  exact ⟨0, 48, by rw [it0, o148]⟩
theorem ok172 : ∃ i j : ℕ, next^[i] 172 = next^[j] 1 := by
  exact ⟨4, 51, by rw [itstep, itstep, itstep, itstep, it0, nx172, nx177, nx187, nx189, o151]⟩
theorem ok173 : ∃ i j : ℕ, next^[i] 173 = next^[j] 1 := by
  exact ⟨2, 51, by rw [itstep, itstep, it0, nx173, nx175, o151]⟩
theorem ok174 : ∃ i j : ℕ, next^[i] 174 = next^[j] 1 := by
  exact ⟨2, 51, by rw [itstep, itstep, it0, nx174, nx175, o151]⟩
theorem ok175 : ∃ i j : ℕ, next^[i] 175 = next^[j] 1 := by
  exact ⟨1, 51, by rw [itstep, it0, nx175, o151]⟩
theorem ok176 : ∃ i j : ℕ, next^[i] 176 = next^[j] 1 := by
  exact ⟨2, 51, by rw [itstep, itstep, it0, nx176, nx189, o151]⟩
theorem ok177 : ∃ i j : ℕ, next^[i] 177 = next^[j] 1 := by
  exact ⟨3, 51, by rw [itstep, itstep, itstep, it0, nx177, nx187, nx189, o151]⟩
theorem ok178 : ∃ i j : ℕ, next^[i] 178 = next^[j] 1 := by
  exact ⟨4, 51, by rw [itstep, itstep, itstep, itstep, it0, nx178, nx185, nx187, nx189, o151]⟩
theorem ok179 : ∃ i j : ℕ, next^[i] 179 = next^[j] 1 := by
  exact ⟨0, 49, by rw [it0, o149]⟩
theorem ok180 : ∃ i j : ℕ, next^[i] 180 = next^[j] 1 := by
  exact ⟨5, 51, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx180, nx181, nx185, nx187, nx189, o151]⟩
theorem ok181 : ∃ i j : ℕ, next^[i] 181 = next^[j] 1 := by
  exact ⟨4, 51, by rw [itstep, itstep, itstep, itstep, it0, nx181, nx185, nx187, nx189, o151]⟩
theorem ok182 : ∃ i j : ℕ, next^[i] 182 = next^[j] 1 := by
  exact ⟨1, 50, by rw [itstep, it0, nx182, o150]⟩
theorem ok183 : ∃ i j : ℕ, next^[i] 183 = next^[j] 1 := by
  exact ⟨0, 50, by rw [it0, o150]⟩
theorem ok184 : ∃ i j : ℕ, next^[i] 184 = next^[j] 1 := by
  exact ⟨2, 51, by rw [itstep, itstep, it0, nx184, nx189, o151]⟩
theorem ok185 : ∃ i j : ℕ, next^[i] 185 = next^[j] 1 := by
  exact ⟨3, 51, by rw [itstep, itstep, itstep, it0, nx185, nx187, nx189, o151]⟩
theorem ok186 : ∃ i j : ℕ, next^[i] 186 = next^[j] 1 := by
  exact ⟨1, 51, by rw [itstep, it0, nx186, o151]⟩
theorem ok187 : ∃ i j : ℕ, next^[i] 187 = next^[j] 1 := by
  exact ⟨2, 51, by rw [itstep, itstep, it0, nx187, nx189, o151]⟩
theorem ok188 : ∃ i j : ℕ, next^[i] 188 = next^[j] 1 := by
  exact ⟨2, 55, by rw [itstep, itstep, it0, nx188, nx193, o155]⟩
theorem ok189 : ∃ i j : ℕ, next^[i] 189 = next^[j] 1 := by
  exact ⟨1, 51, by rw [itstep, it0, nx189, o151]⟩
theorem ok190 : ∃ i j : ℕ, next^[i] 190 = next^[j] 1 := by
  exact ⟨1, 51, by rw [itstep, it0, nx190, o151]⟩
theorem ok191 : ∃ i j : ℕ, next^[i] 191 = next^[j] 1 := by
  exact ⟨0, 51, by rw [it0, o151]⟩
theorem ok192 : ∃ i j : ℕ, next^[i] 192 = next^[j] 1 := by
  exact ⟨2, 55, by rw [itstep, itstep, it0, nx192, nx193, o155]⟩
theorem ok193 : ∃ i j : ℕ, next^[i] 193 = next^[j] 1 := by
  exact ⟨1, 55, by rw [itstep, it0, nx193, o155]⟩
theorem ok194 : ∃ i j : ℕ, next^[i] 194 = next^[j] 1 := by
  exact ⟨1, 54, by rw [itstep, it0, nx194, o154]⟩
theorem ok195 : ∃ i j : ℕ, next^[i] 195 = next^[j] 1 := by
  exact ⟨0, 52, by rw [it0, o152]⟩
theorem ok196 : ∃ i j : ℕ, next^[i] 196 = next^[j] 1 := by
  exact ⟨1, 55, by rw [itstep, it0, nx196, o155]⟩
theorem ok197 : ∃ i j : ℕ, next^[i] 197 = next^[j] 1 := by
  exact ⟨0, 53, by rw [it0, o153]⟩
theorem ok198 : ∃ i j : ℕ, next^[i] 198 = next^[j] 1 := by
  exact ⟨2, 57, by rw [itstep, itstep, it0, nx198, nx203, o157]⟩
theorem ok199 : ∃ i j : ℕ, next^[i] 199 = next^[j] 1 := by
  exact ⟨0, 54, by rw [it0, o154]⟩
theorem ok200 : ∃ i j : ℕ, next^[i] 200 = next^[j] 1 := by
  exact ⟨1, 55, by rw [itstep, it0, nx200, o155]⟩
theorem ok201 : ∃ i j : ℕ, next^[i] 201 = next^[j] 1 := by
  exact ⟨0, 55, by rw [it0, o155]⟩
theorem ok202 : ∃ i j : ℕ, next^[i] 202 = next^[j] 1 := by
  exact ⟨2, 57, by rw [itstep, itstep, it0, nx202, nx203, o157]⟩
theorem ok203 : ∃ i j : ℕ, next^[i] 203 = next^[j] 1 := by
  exact ⟨1, 57, by rw [itstep, it0, nx203, o157]⟩
theorem ok204 : ∃ i j : ℕ, next^[i] 204 = next^[j] 1 := by
  exact ⟨1, 56, by rw [itstep, it0, nx204, o156]⟩
theorem ok205 : ∃ i j : ℕ, next^[i] 205 = next^[j] 1 := by
  exact ⟨0, 56, by rw [it0, o156]⟩
theorem ok206 : ∃ i j : ℕ, next^[i] 206 = next^[j] 1 := by
  exact ⟨1, 57, by rw [itstep, it0, nx206, o157]⟩
theorem ok207 : ∃ i j : ℕ, next^[i] 207 = next^[j] 1 := by
  exact ⟨0, 57, by rw [it0, o157]⟩
theorem ok208 : ∃ i j : ℕ, next^[i] 208 = next^[j] 1 := by
  exact ⟨2, 58, by rw [itstep, itstep, it0, nx208, nx215, o158]⟩
theorem ok209 : ∃ i j : ℕ, next^[i] 209 = next^[j] 1 := by
  exact ⟨3, 58, by rw [itstep, itstep, itstep, it0, nx209, nx213, nx215, o158]⟩
theorem ok210 : ∃ i j : ℕ, next^[i] 210 = next^[j] 1 := by
  exact ⟨2, 59, by rw [itstep, itstep, it0, nx210, nx211, o159]⟩
theorem ok211 : ∃ i j : ℕ, next^[i] 211 = next^[j] 1 := by
  exact ⟨1, 59, by rw [itstep, it0, nx211, o159]⟩
theorem ok212 : ∃ i j : ℕ, next^[i] 212 = next^[j] 1 := by
  exact ⟨1, 58, by rw [itstep, it0, nx212, o158]⟩
theorem ok213 : ∃ i j : ℕ, next^[i] 213 = next^[j] 1 := by
  exact ⟨2, 58, by rw [itstep, itstep, it0, nx213, nx215, o158]⟩
theorem ok214 : ∃ i j : ℕ, next^[i] 214 = next^[j] 1 := by
  exact ⟨2, 58, by rw [itstep, itstep, it0, nx214, nx215, o158]⟩
theorem ok215 : ∃ i j : ℕ, next^[i] 215 = next^[j] 1 := by
  exact ⟨1, 58, by rw [itstep, it0, nx215, o158]⟩
theorem ok216 : ∃ i j : ℕ, next^[i] 216 = next^[j] 1 := by
  exact ⟨1, 60, by rw [itstep, it0, nx216, o160]⟩
theorem ok217 : ∃ i j : ℕ, next^[i] 217 = next^[j] 1 := by
  exact ⟨0, 58, by rw [it0, o158]⟩
theorem ok218 : ∃ i j : ℕ, next^[i] 218 = next^[j] 1 := by
  exact ⟨6, 62, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx218, nx223, nx227, nx229, nx233, nx235, o162]⟩
theorem ok219 : ∃ i j : ℕ, next^[i] 219 = next^[j] 1 := by
  exact ⟨0, 59, by rw [it0, o159]⟩
theorem ok220 : ∃ i j : ℕ, next^[i] 220 = next^[j] 1 := by
  exact ⟨1, 60, by rw [itstep, it0, nx220, o160]⟩
theorem ok221 : ∃ i j : ℕ, next^[i] 221 = next^[j] 1 := by
  exact ⟨0, 60, by rw [it0, o160]⟩
theorem ok222 : ∃ i j : ℕ, next^[i] 222 = next^[j] 1 := by
  exact ⟨4, 62, by rw [itstep, itstep, itstep, itstep, it0, nx222, nx229, nx233, nx235, o162]⟩
theorem ok223 : ∃ i j : ℕ, next^[i] 223 = next^[j] 1 := by
  exact ⟨5, 62, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx223, nx227, nx229, nx233, nx235, o162]⟩
theorem ok224 : ∃ i j : ℕ, next^[i] 224 = next^[j] 1 := by
  exact ⟨6, 62, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx224, nx225, nx227, nx229, nx233, nx235, o162]⟩
theorem ok225 : ∃ i j : ℕ, next^[i] 225 = next^[j] 1 := by
  exact ⟨5, 62, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx225, nx227, nx229, nx233, nx235, o162]⟩
theorem ok226 : ∃ i j : ℕ, next^[i] 226 = next^[j] 1 := by
  exact ⟨1, 61, by rw [itstep, it0, nx226, o161]⟩
theorem ok227 : ∃ i j : ℕ, next^[i] 227 = next^[j] 1 := by
  exact ⟨4, 62, by rw [itstep, itstep, itstep, itstep, it0, nx227, nx229, nx233, nx235, o162]⟩
theorem ok228 : ∃ i j : ℕ, next^[i] 228 = next^[j] 1 := by
  exact ⟨2, 62, by rw [itstep, itstep, it0, nx228, nx235, o162]⟩
theorem ok229 : ∃ i j : ℕ, next^[i] 229 = next^[j] 1 := by
  exact ⟨3, 62, by rw [itstep, itstep, itstep, it0, nx229, nx233, nx235, o162]⟩
theorem ok230 : ∃ i j : ℕ, next^[i] 230 = next^[j] 1 := by
  exact ⟨1, 61, by rw [itstep, it0, nx230, o161]⟩
theorem ok231 : ∃ i j : ℕ, next^[i] 231 = next^[j] 1 := by
  exact ⟨0, 61, by rw [it0, o161]⟩
theorem ok232 : ∃ i j : ℕ, next^[i] 232 = next^[j] 1 := by
  exact ⟨2, 64, by rw [itstep, itstep, it0, nx232, nx237, o164]⟩
theorem ok233 : ∃ i j : ℕ, next^[i] 233 = next^[j] 1 := by
  exact ⟨2, 62, by rw [itstep, itstep, it0, nx233, nx235, o162]⟩
theorem ok234 : ∃ i j : ℕ, next^[i] 234 = next^[j] 1 := by
  exact ⟨1, 63, by rw [itstep, it0, nx234, o163]⟩
theorem ok235 : ∃ i j : ℕ, next^[i] 235 = next^[j] 1 := by
  exact ⟨1, 62, by rw [itstep, it0, nx235, o162]⟩
theorem ok236 : ∃ i j : ℕ, next^[i] 236 = next^[j] 1 := by
  exact ⟨2, 64, by rw [itstep, itstep, it0, nx236, nx237, o164]⟩
theorem ok237 : ∃ i j : ℕ, next^[i] 237 = next^[j] 1 := by
  exact ⟨1, 64, by rw [itstep, it0, nx237, o164]⟩
theorem ok238 : ∃ i j : ℕ, next^[i] 238 = next^[j] 1 := by
  exact ⟨3, 65, by rw [itstep, itstep, itstep, it0, nx238, nx243, nx247, o165]⟩
theorem ok239 : ∃ i j : ℕ, next^[i] 239 = next^[j] 1 := by
  exact ⟨0, 62, by rw [it0, o162]⟩
theorem ok240 : ∃ i j : ℕ, next^[i] 240 = next^[j] 1 := by
  exact ⟨2, 65, by rw [itstep, itstep, it0, nx240, nx247, o165]⟩
theorem ok241 : ∃ i j : ℕ, next^[i] 241 = next^[j] 1 := by
  exact ⟨0, 63, by rw [it0, o163]⟩
theorem ok242 : ∃ i j : ℕ, next^[i] 242 = next^[j] 1 := by
  exact ⟨3, 65, by rw [itstep, itstep, itstep, it0, nx242, nx243, nx247, o165]⟩
theorem ok243 : ∃ i j : ℕ, next^[i] 243 = next^[j] 1 := by
  exact ⟨2, 65, by rw [itstep, itstep, it0, nx243, nx247, o165]⟩
theorem ok244 : ∃ i j : ℕ, next^[i] 244 = next^[j] 1 := by
  exact ⟨1, 64, by rw [itstep, it0, nx244, o164]⟩
theorem ok245 : ∃ i j : ℕ, next^[i] 245 = next^[j] 1 := by
  exact ⟨0, 64, by rw [it0, o164]⟩
theorem ok246 : ∃ i j : ℕ, next^[i] 246 = next^[j] 1 := by
  exact ⟨2, 65, by rw [itstep, itstep, it0, nx246, nx247, o165]⟩
theorem ok247 : ∃ i j : ℕ, next^[i] 247 = next^[j] 1 := by
  exact ⟨1, 65, by rw [itstep, it0, nx247, o165]⟩
theorem ok248 : ∃ i j : ℕ, next^[i] 248 = next^[j] 1 := by
  exact ⟨1, 67, by rw [itstep, it0, nx248, o167]⟩
theorem ok249 : ∃ i j : ℕ, next^[i] 249 = next^[j] 1 := by
  exact ⟨0, 65, by rw [it0, o165]⟩
theorem ok250 : ∃ i j : ℕ, next^[i] 250 = next^[j] 1 := by
  exact ⟨2, 67, by rw [itstep, itstep, it0, nx250, nx251, o167]⟩
theorem ok251 : ∃ i j : ℕ, next^[i] 251 = next^[j] 1 := by
  exact ⟨1, 67, by rw [itstep, it0, nx251, o167]⟩
theorem ok252 : ∃ i j : ℕ, next^[i] 252 = next^[j] 1 := by
  exact ⟨1, 66, by rw [itstep, it0, nx252, o166]⟩
theorem ok253 : ∃ i j : ℕ, next^[i] 253 = next^[j] 1 := by
  exact ⟨0, 66, by rw [it0, o166]⟩
theorem ok254 : ∃ i j : ℕ, next^[i] 254 = next^[j] 1 := by
  exact ⟨12, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx254, nx261, nx265, nx267, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok255 : ∃ i j : ℕ, next^[i] 255 = next^[j] 1 := by
  exact ⟨0, 67, by rw [it0, o167]⟩
theorem ok256 : ∃ i j : ℕ, next^[i] 256 = next^[j] 1 := by
  exact ⟨2, 68, by rw [itstep, itstep, it0, nx256, nx257, o168]⟩
theorem ok257 : ∃ i j : ℕ, next^[i] 257 = next^[j] 1 := by
  exact ⟨1, 68, by rw [itstep, it0, nx257, o168]⟩
theorem ok258 : ∃ i j : ℕ, next^[i] 258 = next^[j] 1 := by
  exact ⟨1, 70, by rw [itstep, it0, nx258, o170]⟩
theorem ok259 : ∃ i j : ℕ, next^[i] 259 = next^[j] 1 := by
  exact ⟨0, 68, by rw [it0, o168]⟩
theorem ok260 : ∃ i j : ℕ, next^[i] 260 = next^[j] 1 := by
  exact ⟨10, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx260, nx267, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok261 : ∃ i j : ℕ, next^[i] 261 = next^[j] 1 := by
  exact ⟨11, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx261, nx265, nx267, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok262 : ∃ i j : ℕ, next^[i] 262 = next^[j] 1 := by
  exact ⟨2, 70, by rw [itstep, itstep, it0, nx262, nx263, o170]⟩
theorem ok263 : ∃ i j : ℕ, next^[i] 263 = next^[j] 1 := by
  exact ⟨1, 70, by rw [itstep, it0, nx263, o170]⟩
theorem ok264 : ∃ i j : ℕ, next^[i] 264 = next^[j] 1 := by
  exact ⟨1, 69, by rw [itstep, it0, nx264, o169]⟩
theorem ok265 : ∃ i j : ℕ, next^[i] 265 = next^[j] 1 := by
  exact ⟨10, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx265, nx267, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok266 : ∃ i j : ℕ, next^[i] 266 = next^[j] 1 := by
  exact ⟨8, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx266, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok267 : ∃ i j : ℕ, next^[i] 267 = next^[j] 1 := by
  exact ⟨9, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx267, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok268 : ∃ i j : ℕ, next^[i] 268 = next^[j] 1 := by
  exact ⟨10, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx268, nx273, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok269 : ∃ i j : ℕ, next^[i] 269 = next^[j] 1 := by
  exact ⟨0, 69, by rw [it0, o169]⟩
theorem ok270 : ∃ i j : ℕ, next^[i] 270 = next^[j] 1 := by
  exact ⟨1, 70, by rw [itstep, it0, nx270, o170]⟩
theorem ok271 : ∃ i j : ℕ, next^[i] 271 = next^[j] 1 := by
  exact ⟨0, 70, by rw [it0, o170]⟩
theorem ok272 : ∃ i j : ℕ, next^[i] 272 = next^[j] 1 := by
  exact ⟨8, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx272, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok273 : ∃ i j : ℕ, next^[i] 273 = next^[j] 1 := by
  exact ⟨9, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx273, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok274 : ∃ i j : ℕ, next^[i] 274 = next^[j] 1 := by
  exact ⟨9, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx274, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok275 : ∃ i j : ℕ, next^[i] 275 = next^[j] 1 := by
  exact ⟨8, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx275, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok276 : ∃ i j : ℕ, next^[i] 276 = next^[j] 1 := by
  exact ⟨8, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx276, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok277 : ∃ i j : ℕ, next^[i] 277 = next^[j] 1 := by
  exact ⟨7, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx277, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok278 : ∃ i j : ℕ, next^[i] 278 = next^[j] 1 := by
  exact ⟨7, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx278, nx283, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok279 : ∃ i j : ℕ, next^[i] 279 = next^[j] 1 := by
  exact ⟨0, 71, by rw [it0, o171]⟩
theorem ok280 : ∃ i j : ℕ, next^[i] 280 = next^[j] 1 := by
  exact ⟨2, 74, by rw [itstep, itstep, it0, nx280, nx293, o174]⟩
theorem ok281 : ∃ i j : ℕ, next^[i] 281 = next^[j] 1 := by
  exact ⟨0, 72, by rw [it0, o172]⟩
theorem ok282 : ∃ i j : ℕ, next^[i] 282 = next^[j] 1 := by
  exact ⟨5, 77, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx282, nx289, nx299, nx309, nx311, o177]⟩
theorem ok283 : ∃ i j : ℕ, next^[i] 283 = next^[j] 1 := by
  exact ⟨6, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx283, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok284 : ∃ i j : ℕ, next^[i] 284 = next^[j] 1 := by
  exact ⟨7, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx284, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok285 : ∃ i j : ℕ, next^[i] 285 = next^[j] 1 := by
  exact ⟨6, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx285, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok286 : ∃ i j : ℕ, next^[i] 286 = next^[j] 1 := by
  exact ⟨6, 77, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx286, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok287 : ∃ i j : ℕ, next^[i] 287 = next^[j] 1 := by
  exact ⟨5, 77, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx287, nx289, nx299, nx309, nx311, o177]⟩
theorem ok288 : ∃ i j : ℕ, next^[i] 288 = next^[j] 1 := by
  exact ⟨5, 77, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx288, nx301, nx305, nx309, nx311, o177]⟩
theorem ok289 : ∃ i j : ℕ, next^[i] 289 = next^[j] 1 := by
  exact ⟨4, 77, by rw [itstep, itstep, itstep, itstep, it0, nx289, nx299, nx309, nx311, o177]⟩
theorem ok290 : ∃ i j : ℕ, next^[i] 290 = next^[j] 1 := by
  exact ⟨1, 75, by rw [itstep, it0, nx290, o175]⟩
theorem ok291 : ∃ i j : ℕ, next^[i] 291 = next^[j] 1 := by
  exact ⟨0, 73, by rw [it0, o173]⟩
theorem ok292 : ∃ i j : ℕ, next^[i] 292 = next^[j] 1 := by
  exact ⟨2, 74, by rw [itstep, itstep, it0, nx292, nx293, o174]⟩
theorem ok293 : ∃ i j : ℕ, next^[i] 293 = next^[j] 1 := by
  exact ⟨1, 74, by rw [itstep, it0, nx293, o174]⟩
theorem ok294 : ∃ i j : ℕ, next^[i] 294 = next^[j] 1 := by
  exact ⟨1, 74, by rw [itstep, it0, nx294, o174]⟩
theorem ok295 : ∃ i j : ℕ, next^[i] 295 = next^[j] 1 := by
  exact ⟨0, 74, by rw [it0, o174]⟩
theorem ok296 : ∃ i j : ℕ, next^[i] 296 = next^[j] 1 := by
  exact ⟨1, 77, by rw [itstep, it0, nx296, o177]⟩
theorem ok297 : ∃ i j : ℕ, next^[i] 297 = next^[j] 1 := by
  exact ⟨0, 75, by rw [it0, o175]⟩
theorem ok298 : ∃ i j : ℕ, next^[i] 298 = next^[j] 1 := by
  exact ⟨2, 77, by rw [itstep, itstep, it0, nx298, nx311, o177]⟩
theorem ok299 : ∃ i j : ℕ, next^[i] 299 = next^[j] 1 := by
  exact ⟨3, 77, by rw [itstep, itstep, itstep, it0, nx299, nx309, nx311, o177]⟩
theorem ok300 : ∃ i j : ℕ, next^[i] 300 = next^[j] 1 := by
  exact ⟨2, 77, by rw [itstep, itstep, it0, nx300, nx307, o177]⟩
theorem ok301 : ∃ i j : ℕ, next^[i] 301 = next^[j] 1 := by
  exact ⟨4, 77, by rw [itstep, itstep, itstep, itstep, it0, nx301, nx305, nx309, nx311, o177]⟩
theorem ok302 : ∃ i j : ℕ, next^[i] 302 = next^[j] 1 := by
  exact ⟨5, 77, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx302, nx303, nx305, nx309, nx311, o177]⟩
theorem ok303 : ∃ i j : ℕ, next^[i] 303 = next^[j] 1 := by
  exact ⟨4, 77, by rw [itstep, itstep, itstep, itstep, it0, nx303, nx305, nx309, nx311, o177]⟩
theorem ok304 : ∃ i j : ℕ, next^[i] 304 = next^[j] 1 := by
  exact ⟨2, 77, by rw [itstep, itstep, it0, nx304, nx311, o177]⟩
theorem ok305 : ∃ i j : ℕ, next^[i] 305 = next^[j] 1 := by
  exact ⟨3, 77, by rw [itstep, itstep, itstep, it0, nx305, nx309, nx311, o177]⟩
theorem ok306 : ∃ i j : ℕ, next^[i] 306 = next^[j] 1 := by
  exact ⟨2, 77, by rw [itstep, itstep, it0, nx306, nx307, o177]⟩
theorem ok307 : ∃ i j : ℕ, next^[i] 307 = next^[j] 1 := by
  exact ⟨1, 77, by rw [itstep, it0, nx307, o177]⟩
theorem ok308 : ∃ i j : ℕ, next^[i] 308 = next^[j] 1 := by
  exact ⟨1, 76, by rw [itstep, it0, nx308, o176]⟩
theorem ok309 : ∃ i j : ℕ, next^[i] 309 = next^[j] 1 := by
  exact ⟨2, 77, by rw [itstep, itstep, it0, nx309, nx311, o177]⟩
theorem ok310 : ∃ i j : ℕ, next^[i] 310 = next^[j] 1 := by
  exact ⟨1, 78, by rw [itstep, it0, nx310, o178]⟩
theorem ok311 : ∃ i j : ℕ, next^[i] 311 = next^[j] 1 := by
  exact ⟨1, 77, by rw [itstep, it0, nx311, o177]⟩
theorem ok312 : ∃ i j : ℕ, next^[i] 312 = next^[j] 1 := by
  exact ⟨1, 76, by rw [itstep, it0, nx312, o176]⟩
theorem ok313 : ∃ i j : ℕ, next^[i] 313 = next^[j] 1 := by
  exact ⟨0, 76, by rw [it0, o176]⟩
theorem ok314 : ∃ i j : ℕ, next^[i] 314 = next^[j] 1 := by
  exact ⟨1, 79, by rw [itstep, it0, nx314, o179]⟩
theorem ok315 : ∃ i j : ℕ, next^[i] 315 = next^[j] 1 := by
  exact ⟨0, 77, by rw [it0, o177]⟩
theorem ok316 : ∃ i j : ℕ, next^[i] 316 = next^[j] 1 := by
  exact ⟨4, 80, by rw [itstep, itstep, itstep, itstep, it0, nx316, nx321, nx325, nx327, o180]⟩
theorem ok317 : ∃ i j : ℕ, next^[i] 317 = next^[j] 1 := by
  exact ⟨0, 78, by rw [it0, o178]⟩
theorem ok318 : ∃ i j : ℕ, next^[i] 318 = next^[j] 1 := by
  exact ⟨5, 84, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx318, nx331, nx335, nx339, nx341, o184]⟩
theorem ok319 : ∃ i j : ℕ, next^[i] 319 = next^[j] 1 := by
  exact ⟨0, 79, by rw [it0, o179]⟩
theorem ok320 : ∃ i j : ℕ, next^[i] 320 = next^[j] 1 := by
  exact ⟨2, 80, by rw [itstep, itstep, it0, nx320, nx327, o180]⟩
theorem ok321 : ∃ i j : ℕ, next^[i] 321 = next^[j] 1 := by
  exact ⟨3, 80, by rw [itstep, itstep, itstep, it0, nx321, nx325, nx327, o180]⟩
theorem ok322 : ∃ i j : ℕ, next^[i] 322 = next^[j] 1 := by
  exact ⟨4, 80, by rw [itstep, itstep, itstep, itstep, it0, nx322, nx323, nx325, nx327, o180]⟩
theorem ok323 : ∃ i j : ℕ, next^[i] 323 = next^[j] 1 := by
  exact ⟨3, 80, by rw [itstep, itstep, itstep, it0, nx323, nx325, nx327, o180]⟩
theorem ok324 : ∃ i j : ℕ, next^[i] 324 = next^[j] 1 := by
  exact ⟨1, 80, by rw [itstep, it0, nx324, o180]⟩
theorem ok325 : ∃ i j : ℕ, next^[i] 325 = next^[j] 1 := by
  exact ⟨2, 80, by rw [itstep, itstep, it0, nx325, nx327, o180]⟩
theorem ok326 : ∃ i j : ℕ, next^[i] 326 = next^[j] 1 := by
  exact ⟨5, 84, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx326, nx331, nx335, nx339, nx341, o184]⟩
theorem ok327 : ∃ i j : ℕ, next^[i] 327 = next^[j] 1 := by
  exact ⟨1, 80, by rw [itstep, it0, nx327, o180]⟩
theorem ok328 : ∃ i j : ℕ, next^[i] 328 = next^[j] 1 := by
  exact ⟨4, 84, by rw [itstep, itstep, itstep, itstep, it0, nx328, nx335, nx339, nx341, o184]⟩
theorem ok329 : ∃ i j : ℕ, next^[i] 329 = next^[j] 1 := by
  exact ⟨0, 80, by rw [it0, o180]⟩
theorem ok330 : ∃ i j : ℕ, next^[i] 330 = next^[j] 1 := by
  exact ⟨5, 84, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx330, nx331, nx335, nx339, nx341, o184]⟩
theorem ok331 : ∃ i j : ℕ, next^[i] 331 = next^[j] 1 := by
  exact ⟨4, 84, by rw [itstep, itstep, itstep, itstep, it0, nx331, nx335, nx339, nx341, o184]⟩
theorem ok332 : ∃ i j : ℕ, next^[i] 332 = next^[j] 1 := by
  exact ⟨1, 81, by rw [itstep, it0, nx332, o181]⟩
theorem ok333 : ∃ i j : ℕ, next^[i] 333 = next^[j] 1 := by
  exact ⟨0, 81, by rw [it0, o181]⟩
theorem ok334 : ∃ i j : ℕ, next^[i] 334 = next^[j] 1 := by
  exact ⟨2, 84, by rw [itstep, itstep, it0, nx334, nx341, o184]⟩
theorem ok335 : ∃ i j : ℕ, next^[i] 335 = next^[j] 1 := by
  exact ⟨3, 84, by rw [itstep, itstep, itstep, it0, nx335, nx339, nx341, o184]⟩
theorem ok336 : ∃ i j : ℕ, next^[i] 336 = next^[j] 1 := by
  exact ⟨4, 84, by rw [itstep, itstep, itstep, itstep, it0, nx336, nx337, nx339, nx341, o184]⟩
theorem ok337 : ∃ i j : ℕ, next^[i] 337 = next^[j] 1 := by
  exact ⟨3, 84, by rw [itstep, itstep, itstep, it0, nx337, nx339, nx341, o184]⟩
theorem ok338 : ∃ i j : ℕ, next^[i] 338 = next^[j] 1 := by
  exact ⟨1, 82, by rw [itstep, it0, nx338, o182]⟩
theorem ok339 : ∃ i j : ℕ, next^[i] 339 = next^[j] 1 := by
  exact ⟨2, 84, by rw [itstep, itstep, it0, nx339, nx341, o184]⟩
theorem ok340 : ∃ i j : ℕ, next^[i] 340 = next^[j] 1 := by
  exact ⟨2, 84, by rw [itstep, itstep, it0, nx340, nx341, o184]⟩
theorem ok341 : ∃ i j : ℕ, next^[i] 341 = next^[j] 1 := by
  exact ⟨1, 84, by rw [itstep, it0, nx341, o184]⟩
theorem ok342 : ∃ i j : ℕ, next^[i] 342 = next^[j] 1 := by
  exact ⟨3, 86, by rw [itstep, itstep, itstep, it0, nx342, nx347, nx355, o186]⟩
theorem ok343 : ∃ i j : ℕ, next^[i] 343 = next^[j] 1 := by
  exact ⟨0, 82, by rw [it0, o182]⟩
theorem ok344 : ∃ i j : ℕ, next^[i] 344 = next^[j] 1 := by
  exact ⟨1, 83, by rw [itstep, it0, nx344, o183]⟩
theorem ok345 : ∃ i j : ℕ, next^[i] 345 = next^[j] 1 := by
  exact ⟨0, 83, by rw [it0, o183]⟩
theorem ok346 : ∃ i j : ℕ, next^[i] 346 = next^[j] 1 := by
  exact ⟨3, 86, by rw [itstep, itstep, itstep, it0, nx346, nx347, nx355, o186]⟩
theorem ok347 : ∃ i j : ℕ, next^[i] 347 = next^[j] 1 := by
  exact ⟨2, 86, by rw [itstep, itstep, it0, nx347, nx355, o186]⟩
theorem ok348 : ∃ i j : ℕ, next^[i] 348 = next^[j] 1 := by
  exact ⟨3, 86, by rw [itstep, itstep, itstep, it0, nx348, nx353, nx355, o186]⟩
theorem ok349 : ∃ i j : ℕ, next^[i] 349 = next^[j] 1 := by
  exact ⟨0, 84, by rw [it0, o184]⟩
theorem ok350 : ∃ i j : ℕ, next^[i] 350 = next^[j] 1 := by
  exact ⟨1, 85, by rw [itstep, it0, nx350, o185]⟩
theorem ok351 : ∃ i j : ℕ, next^[i] 351 = next^[j] 1 := by
  exact ⟨0, 85, by rw [it0, o185]⟩
theorem ok352 : ∃ i j : ℕ, next^[i] 352 = next^[j] 1 := by
  exact ⟨4, 93, by rw [itstep, itstep, itstep, itstep, it0, nx352, nx357, nx373, nx377, o193]⟩
theorem ok353 : ∃ i j : ℕ, next^[i] 353 = next^[j] 1 := by
  exact ⟨2, 86, by rw [itstep, itstep, it0, nx353, nx355, o186]⟩
theorem ok354 : ∃ i j : ℕ, next^[i] 354 = next^[j] 1 := by
  exact ⟨2, 86, by rw [itstep, itstep, it0, nx354, nx355, o186]⟩
theorem ok355 : ∃ i j : ℕ, next^[i] 355 = next^[j] 1 := by
  exact ⟨1, 86, by rw [itstep, it0, nx355, o186]⟩
theorem ok356 : ∃ i j : ℕ, next^[i] 356 = next^[j] 1 := by
  exact ⟨4, 93, by rw [itstep, itstep, itstep, itstep, it0, nx356, nx357, nx373, nx377, o193]⟩
theorem ok357 : ∃ i j : ℕ, next^[i] 357 = next^[j] 1 := by
  exact ⟨3, 93, by rw [itstep, itstep, itstep, it0, nx357, nx373, nx377, o193]⟩
theorem ok358 : ∃ i j : ℕ, next^[i] 358 = next^[j] 1 := by
  exact ⟨1, 88, by rw [itstep, it0, nx358, o188]⟩
theorem ok359 : ∃ i j : ℕ, next^[i] 359 = next^[j] 1 := by
  exact ⟨0, 86, by rw [it0, o186]⟩
theorem ok360 : ∃ i j : ℕ, next^[i] 360 = next^[j] 1 := by
  exact ⟨2, 87, by rw [itstep, itstep, it0, nx360, nx367, o187]⟩
theorem ok361 : ∃ i j : ℕ, next^[i] 361 = next^[j] 1 := by
  exact ⟨3, 87, by rw [itstep, itstep, itstep, it0, nx361, nx365, nx367, o187]⟩
theorem ok362 : ∃ i j : ℕ, next^[i] 362 = next^[j] 1 := by
  exact ⟨4, 87, by rw [itstep, itstep, itstep, itstep, it0, nx362, nx363, nx365, nx367, o187]⟩
theorem ok363 : ∃ i j : ℕ, next^[i] 363 = next^[j] 1 := by
  exact ⟨3, 87, by rw [itstep, itstep, itstep, it0, nx363, nx365, nx367, o187]⟩
theorem ok364 : ∃ i j : ℕ, next^[i] 364 = next^[j] 1 := by
  exact ⟨3, 87, by rw [itstep, itstep, itstep, it0, nx364, nx365, nx367, o187]⟩
theorem ok365 : ∃ i j : ℕ, next^[i] 365 = next^[j] 1 := by
  exact ⟨2, 87, by rw [itstep, itstep, it0, nx365, nx367, o187]⟩
theorem ok366 : ∃ i j : ℕ, next^[i] 366 = next^[j] 1 := by
  exact ⟨1, 88, by rw [itstep, it0, nx366, o188]⟩
theorem ok367 : ∃ i j : ℕ, next^[i] 367 = next^[j] 1 := by
  exact ⟨1, 87, by rw [itstep, it0, nx367, o187]⟩
theorem ok368 : ∃ i j : ℕ, next^[i] 368 = next^[j] 1 := by
  exact ⟨3, 93, by rw [itstep, itstep, itstep, it0, nx368, nx373, nx377, o193]⟩
theorem ok369 : ∃ i j : ℕ, next^[i] 369 = next^[j] 1 := by
  exact ⟨0, 87, by rw [it0, o187]⟩
theorem ok370 : ∃ i j : ℕ, next^[i] 370 = next^[j] 1 := by
  exact ⟨2, 93, by rw [itstep, itstep, it0, nx370, nx377, o193]⟩
theorem ok371 : ∃ i j : ℕ, next^[i] 371 = next^[j] 1 := by
  exact ⟨0, 88, by rw [it0, o188]⟩
theorem ok372 : ∃ i j : ℕ, next^[i] 372 = next^[j] 1 := by
  exact ⟨3, 93, by rw [itstep, itstep, itstep, it0, nx372, nx373, nx377, o193]⟩
theorem ok373 : ∃ i j : ℕ, next^[i] 373 = next^[j] 1 := by
  exact ⟨2, 93, by rw [itstep, itstep, it0, nx373, nx377, o193]⟩
theorem ok374 : ∃ i j : ℕ, next^[i] 374 = next^[j] 1 := by
  exact ⟨1, 89, by rw [itstep, it0, nx374, o189]⟩
theorem ok375 : ∃ i j : ℕ, next^[i] 375 = next^[j] 1 := by
  exact ⟨0, 89, by rw [it0, o189]⟩
theorem ok376 : ∃ i j : ℕ, next^[i] 376 = next^[j] 1 := by
  exact ⟨2, 93, by rw [itstep, itstep, it0, nx376, nx377, o193]⟩
theorem ok377 : ∃ i j : ℕ, next^[i] 377 = next^[j] 1 := by
  exact ⟨1, 93, by rw [itstep, it0, nx377, o193]⟩
theorem ok378 : ∃ i j : ℕ, next^[i] 378 = next^[j] 1 := by
  exact ⟨1, 92, by rw [itstep, it0, nx378, o192]⟩
theorem ok379 : ∃ i j : ℕ, next^[i] 379 = next^[j] 1 := by
  exact ⟨0, 90, by rw [it0, o190]⟩
theorem ok380 : ∃ i j : ℕ, next^[i] 380 = next^[j] 1 := by
  exact ⟨2, 94, by rw [itstep, itstep, it0, nx380, nx391, o194]⟩
theorem ok381 : ∃ i j : ℕ, next^[i] 381 = next^[j] 1 := by
  exact ⟨2, 91, by rw [itstep, itstep, it0, nx381, nx389, o191]⟩
theorem ok382 : ∃ i j : ℕ, next^[i] 382 = next^[j] 1 := by
  exact ⟨3, 91, by rw [itstep, itstep, itstep, it0, nx382, nx387, nx389, o191]⟩
theorem ok383 : ∃ i j : ℕ, next^[i] 383 = next^[j] 1 := by
  exact ⟨2, 91, by rw [itstep, itstep, it0, nx383, nx385, o191]⟩
theorem ok384 : ∃ i j : ℕ, next^[i] 384 = next^[j] 1 := by
  exact ⟨2, 91, by rw [itstep, itstep, it0, nx384, nx385, o191]⟩
theorem ok385 : ∃ i j : ℕ, next^[i] 385 = next^[j] 1 := by
  exact ⟨1, 91, by rw [itstep, it0, nx385, o191]⟩
theorem ok386 : ∃ i j : ℕ, next^[i] 386 = next^[j] 1 := by
  exact ⟨2, 94, by rw [itstep, itstep, it0, nx386, nx391, o194]⟩
theorem ok387 : ∃ i j : ℕ, next^[i] 387 = next^[j] 1 := by
  exact ⟨2, 91, by rw [itstep, itstep, it0, nx387, nx389, o191]⟩
theorem ok388 : ∃ i j : ℕ, next^[i] 388 = next^[j] 1 := by
  exact ⟨1, 92, by rw [itstep, it0, nx388, o192]⟩
theorem ok389 : ∃ i j : ℕ, next^[i] 389 = next^[j] 1 := by
  exact ⟨1, 91, by rw [itstep, it0, nx389, o191]⟩
theorem ok390 : ∃ i j : ℕ, next^[i] 390 = next^[j] 1 := by
  exact ⟨2, 94, by rw [itstep, itstep, it0, nx390, nx391, o194]⟩
theorem ok391 : ∃ i j : ℕ, next^[i] 391 = next^[j] 1 := by
  exact ⟨1, 94, by rw [itstep, it0, nx391, o194]⟩
theorem ok392 : ∃ i j : ℕ, next^[i] 392 = next^[j] 1 := by
  exact ⟨1, 93, by rw [itstep, it0, nx392, o193]⟩
theorem ok393 : ∃ i j : ℕ, next^[i] 393 = next^[j] 1 := by
  exact ⟨0, 91, by rw [it0, o191]⟩
theorem ok394 : ∃ i j : ℕ, next^[i] 394 = next^[j] 1 := by
  exact ⟨1, 94, by rw [itstep, it0, nx394, o194]⟩
theorem ok395 : ∃ i j : ℕ, next^[i] 395 = next^[j] 1 := by
  exact ⟨0, 92, by rw [it0, o192]⟩
theorem ok396 : ∃ i j : ℕ, next^[i] 396 = next^[j] 1 := by
  exact ⟨2, 98, by rw [itstep, itstep, it0, nx396, nx401, o198]⟩
theorem ok397 : ∃ i j : ℕ, next^[i] 397 = next^[j] 1 := by
  exact ⟨0, 93, by rw [it0, o193]⟩
theorem ok398 : ∃ i j : ℕ, next^[i] 398 = next^[j] 1 := by
  exact ⟨2, 96, by rw [itstep, itstep, it0, nx398, nx405, o196]⟩
theorem ok399 : ∃ i j : ℕ, next^[i] 399 = next^[j] 1 := by
  exact ⟨0, 94, by rw [it0, o194]⟩
theorem ok400 : ∃ i j : ℕ, next^[i] 400 = next^[j] 1 := by
  exact ⟨2, 98, by rw [itstep, itstep, it0, nx400, nx401, o198]⟩
theorem ok401 : ∃ i j : ℕ, next^[i] 401 = next^[j] 1 := by
  exact ⟨1, 98, by rw [itstep, it0, nx401, o198]⟩
theorem ok402 : ∃ i j : ℕ, next^[i] 402 = next^[j] 1 := by
  exact ⟨1, 97, by rw [itstep, it0, nx402, o197]⟩
theorem ok403 : ∃ i j : ℕ, next^[i] 403 = next^[j] 1 := by
  exact ⟨0, 95, by rw [it0, o195]⟩
theorem ok404 : ∃ i j : ℕ, next^[i] 404 = next^[j] 1 := by
  exact ⟨2, 96, by rw [itstep, itstep, it0, nx404, nx405, o196]⟩
theorem ok405 : ∃ i j : ℕ, next^[i] 405 = next^[j] 1 := by
  exact ⟨1, 96, by rw [itstep, it0, nx405, o196]⟩
theorem ok406 : ∃ i j : ℕ, next^[i] 406 = next^[j] 1 := by
  exact ⟨1, 98, by rw [itstep, it0, nx406, o198]⟩
theorem ok407 : ∃ i j : ℕ, next^[i] 407 = next^[j] 1 := by
  exact ⟨0, 96, by rw [it0, o196]⟩
theorem ok408 : ∃ i j : ℕ, next^[i] 408 = next^[j] 1 := by
  exact ⟨4, 102, by rw [itstep, itstep, itstep, itstep, it0, nx408, nx413, nx423, nx431, o1102]⟩
theorem ok409 : ∃ i j : ℕ, next^[i] 409 = next^[j] 1 := by
  exact ⟨0, 97, by rw [it0, o197]⟩
theorem ok410 : ∃ i j : ℕ, next^[i] 410 = next^[j] 1 := by
  exact ⟨1, 98, by rw [itstep, it0, nx410, o198]⟩
theorem ok411 : ∃ i j : ℕ, next^[i] 411 = next^[j] 1 := by
  exact ⟨0, 98, by rw [it0, o198]⟩
theorem ok412 : ∃ i j : ℕ, next^[i] 412 = next^[j] 1 := by
  exact ⟨4, 102, by rw [itstep, itstep, itstep, itstep, it0, nx412, nx413, nx423, nx431, o1102]⟩
theorem ok413 : ∃ i j : ℕ, next^[i] 413 = next^[j] 1 := by
  exact ⟨3, 102, by rw [itstep, itstep, itstep, it0, nx413, nx423, nx431, o1102]⟩
theorem ok414 : ∃ i j : ℕ, next^[i] 414 = next^[j] 1 := by
  exact ⟨1, 101, by rw [itstep, it0, nx414, o1101]⟩
theorem ok415 : ∃ i j : ℕ, next^[i] 415 = next^[j] 1 := by
  exact ⟨0, 99, by rw [it0, o199]⟩
theorem ok416 : ∃ i j : ℕ, next^[i] 416 = next^[j] 1 := by
  exact ⟨6, 102, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx416, nx417, nx425, nx427, nx429, nx431, o1102]⟩
theorem ok417 : ∃ i j : ℕ, next^[i] 417 = next^[j] 1 := by
  exact ⟨5, 102, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx417, nx425, nx427, nx429, nx431, o1102]⟩
theorem ok418 : ∃ i j : ℕ, next^[i] 418 = next^[j] 1 := by
  exact ⟨3, 102, by rw [itstep, itstep, itstep, it0, nx418, nx423, nx431, o1102]⟩
theorem ok419 : ∃ i j : ℕ, next^[i] 419 = next^[j] 1 := by
  exact ⟨0, 100, by rw [it0, o1100]⟩
theorem ok420 : ∃ i j : ℕ, next^[i] 420 = next^[j] 1 := by
  exact ⟨1, 103, by rw [itstep, it0, nx420, o1103]⟩
theorem ok421 : ∃ i j : ℕ, next^[i] 421 = next^[j] 1 := by
  exact ⟨0, 101, by rw [it0, o1101]⟩
theorem ok422 : ∃ i j : ℕ, next^[i] 422 = next^[j] 1 := by
  exact ⟨2, 102, by rw [itstep, itstep, it0, nx422, nx433, o1102]⟩
theorem ok423 : ∃ i j : ℕ, next^[i] 423 = next^[j] 1 := by
  exact ⟨2, 102, by rw [itstep, itstep, it0, nx423, nx431, o1102]⟩
theorem ok424 : ∃ i j : ℕ, next^[i] 424 = next^[j] 1 := by
  exact ⟨3, 102, by rw [itstep, itstep, itstep, it0, nx424, nx429, nx431, o1102]⟩
theorem ok425 : ∃ i j : ℕ, next^[i] 425 = next^[j] 1 := by
  exact ⟨4, 102, by rw [itstep, itstep, itstep, itstep, it0, nx425, nx427, nx429, nx431, o1102]⟩
theorem ok426 : ∃ i j : ℕ, next^[i] 426 = next^[j] 1 := by
  exact ⟨4, 102, by rw [itstep, itstep, itstep, itstep, it0, nx426, nx427, nx429, nx431, o1102]⟩
theorem ok427 : ∃ i j : ℕ, next^[i] 427 = next^[j] 1 := by
  exact ⟨3, 102, by rw [itstep, itstep, itstep, it0, nx427, nx429, nx431, o1102]⟩
theorem ok428 : ∃ i j : ℕ, next^[i] 428 = next^[j] 1 := by
  exact ⟨2, 102, by rw [itstep, itstep, it0, nx428, nx433, o1102]⟩
theorem ok429 : ∃ i j : ℕ, next^[i] 429 = next^[j] 1 := by
  exact ⟨2, 102, by rw [itstep, itstep, it0, nx429, nx431, o1102]⟩
theorem ok430 : ∃ i j : ℕ, next^[i] 430 = next^[j] 1 := by
  exact ⟨2, 102, by rw [itstep, itstep, it0, nx430, nx431, o1102]⟩
theorem ok431 : ∃ i j : ℕ, next^[i] 431 = next^[j] 1 := by
  exact ⟨1, 102, by rw [itstep, it0, nx431, o1102]⟩
theorem ok432 : ∃ i j : ℕ, next^[i] 432 = next^[j] 1 := by
  exact ⟨2, 102, by rw [itstep, itstep, it0, nx432, nx433, o1102]⟩
theorem ok433 : ∃ i j : ℕ, next^[i] 433 = next^[j] 1 := by
  exact ⟨1, 102, by rw [itstep, it0, nx433, o1102]⟩
theorem ok434 : ∃ i j : ℕ, next^[i] 434 = next^[j] 1 := by
  exact ⟨1, 102, by rw [itstep, it0, nx434, o1102]⟩
theorem ok435 : ∃ i j : ℕ, next^[i] 435 = next^[j] 1 := by
  exact ⟨0, 102, by rw [it0, o1102]⟩
theorem ok436 : ∃ i j : ℕ, next^[i] 436 = next^[j] 1 := by
  exact ⟨6, 106, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx436, nx447, nx467, nx475, nx477, nx479, o1106]⟩
theorem ok437 : ∃ i j : ℕ, next^[i] 437 = next^[j] 1 := by
  exact ⟨0, 103, by rw [it0, o1103]⟩
theorem ok438 : ∃ i j : ℕ, next^[i] 438 = next^[j] 1 := by
  exact ⟨5, 106, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx438, nx443, nx475, nx477, nx479, o1106]⟩
theorem ok439 : ∃ i j : ℕ, next^[i] 439 = next^[j] 1 := by
  exact ⟨2, 104, by rw [itstep, itstep, it0, nx439, nx441, o1104]⟩
theorem ok440 : ∃ i j : ℕ, next^[i] 440 = next^[j] 1 := by
  exact ⟨2, 104, by rw [itstep, itstep, it0, nx440, nx441, o1104]⟩
theorem ok441 : ∃ i j : ℕ, next^[i] 441 = next^[j] 1 := by
  exact ⟨1, 104, by rw [itstep, it0, nx441, o1104]⟩
theorem ok442 : ∃ i j : ℕ, next^[i] 442 = next^[j] 1 := by
  exact ⟨5, 106, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx442, nx443, nx475, nx477, nx479, o1106]⟩
theorem ok443 : ∃ i j : ℕ, next^[i] 443 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx443, nx475, nx477, nx479, o1106]⟩
theorem ok444 : ∃ i j : ℕ, next^[i] 444 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx444, nx473, nx477, nx479, o1106]⟩
theorem ok445 : ∃ i j : ℕ, next^[i] 445 = next^[j] 1 := by
  exact ⟨0, 104, by rw [it0, o1104]⟩
theorem ok446 : ∃ i j : ℕ, next^[i] 446 = next^[j] 1 := by
  exact ⟨2, 105, by rw [itstep, itstep, it0, nx446, nx469, o1105]⟩
theorem ok447 : ∃ i j : ℕ, next^[i] 447 = next^[j] 1 := by
  exact ⟨5, 106, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx447, nx467, nx475, nx477, nx479, o1106]⟩
theorem ok448 : ∃ i j : ℕ, next^[i] 448 = next^[j] 1 := by
  exact ⟨3, 105, by rw [itstep, itstep, itstep, it0, nx448, nx465, nx469, o1105]⟩
theorem ok449 : ∃ i j : ℕ, next^[i] 449 = next^[j] 1 := by
  exact ⟨5, 106, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx449, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok450 : ∃ i j : ℕ, next^[i] 450 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx450, nx461, nx477, nx479, o1106]⟩
theorem ok451 : ∃ i j : ℕ, next^[i] 451 = next^[j] 1 := by
  exact ⟨6, 106, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx451, nx459, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok452 : ∃ i j : ℕ, next^[i] 452 = next^[j] 1 := by
  exact ⟨7, 106, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx452, nx457, nx459, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok453 : ∃ i j : ℕ, next^[i] 453 = next^[j] 1 := by
  exact ⟨8, 106, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx453, nx455, nx457, nx459, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok454 : ∃ i j : ℕ, next^[i] 454 = next^[j] 1 := by
  exact ⟨6, 106, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx454, nx459, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok455 : ∃ i j : ℕ, next^[i] 455 = next^[j] 1 := by
  exact ⟨7, 106, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx455, nx457, nx459, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok456 : ∃ i j : ℕ, next^[i] 456 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx456, nx461, nx477, nx479, o1106]⟩
theorem ok457 : ∃ i j : ℕ, next^[i] 457 = next^[j] 1 := by
  exact ⟨6, 106, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx457, nx459, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok458 : ∃ i j : ℕ, next^[i] 458 = next^[j] 1 := by
  exact ⟨3, 105, by rw [itstep, itstep, itstep, it0, nx458, nx465, nx469, o1105]⟩
theorem ok459 : ∃ i j : ℕ, next^[i] 459 = next^[j] 1 := by
  exact ⟨5, 106, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx459, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok460 : ∃ i j : ℕ, next^[i] 460 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx460, nx461, nx477, nx479, o1106]⟩
theorem ok461 : ∃ i j : ℕ, next^[i] 461 = next^[j] 1 := by
  exact ⟨3, 106, by rw [itstep, itstep, itstep, it0, nx461, nx477, nx479, o1106]⟩
theorem ok462 : ∃ i j : ℕ, next^[i] 462 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx462, nx475, nx477, nx479, o1106]⟩
theorem ok463 : ∃ i j : ℕ, next^[i] 463 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx463, nx473, nx477, nx479, o1106]⟩
theorem ok464 : ∃ i j : ℕ, next^[i] 464 = next^[j] 1 := by
  exact ⟨1, 105, by rw [itstep, it0, nx464, o1105]⟩
theorem ok465 : ∃ i j : ℕ, next^[i] 465 = next^[j] 1 := by
  exact ⟨2, 105, by rw [itstep, itstep, it0, nx465, nx469, o1105]⟩
theorem ok466 : ∃ i j : ℕ, next^[i] 466 = next^[j] 1 := by
  exact ⟨5, 106, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx466, nx467, nx475, nx477, nx479, o1106]⟩
theorem ok467 : ∃ i j : ℕ, next^[i] 467 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx467, nx475, nx477, nx479, o1106]⟩
theorem ok468 : ∃ i j : ℕ, next^[i] 468 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx468, nx473, nx477, nx479, o1106]⟩
theorem ok469 : ∃ i j : ℕ, next^[i] 469 = next^[j] 1 := by
  exact ⟨1, 105, by rw [itstep, it0, nx469, o1105]⟩
theorem ok470 : ∃ i j : ℕ, next^[i] 470 = next^[j] 1 := by
  exact ⟨2, 107, by rw [itstep, itstep, it0, nx470, nx483, o1107]⟩
theorem ok471 : ∃ i j : ℕ, next^[i] 471 = next^[j] 1 := by
  exact ⟨0, 105, by rw [it0, o1105]⟩
theorem ok472 : ∃ i j : ℕ, next^[i] 472 = next^[j] 1 := by
  exact ⟨2, 106, by rw [itstep, itstep, it0, nx472, nx479, o1106]⟩
theorem ok473 : ∃ i j : ℕ, next^[i] 473 = next^[j] 1 := by
  exact ⟨3, 106, by rw [itstep, itstep, itstep, it0, nx473, nx477, nx479, o1106]⟩
theorem ok474 : ∃ i j : ℕ, next^[i] 474 = next^[j] 1 := by
  exact ⟨4, 106, by rw [itstep, itstep, itstep, itstep, it0, nx474, nx475, nx477, nx479, o1106]⟩
theorem ok475 : ∃ i j : ℕ, next^[i] 475 = next^[j] 1 := by
  exact ⟨3, 106, by rw [itstep, itstep, itstep, it0, nx475, nx477, nx479, o1106]⟩
theorem ok476 : ∃ i j : ℕ, next^[i] 476 = next^[j] 1 := by
  exact ⟨3, 106, by rw [itstep, itstep, itstep, it0, nx476, nx477, nx479, o1106]⟩
theorem ok477 : ∃ i j : ℕ, next^[i] 477 = next^[j] 1 := by
  exact ⟨2, 106, by rw [itstep, itstep, it0, nx477, nx479, o1106]⟩
theorem ok478 : ∃ i j : ℕ, next^[i] 478 = next^[j] 1 := by
  exact ⟨2, 107, by rw [itstep, itstep, it0, nx478, nx483, o1107]⟩
theorem ok479 : ∃ i j : ℕ, next^[i] 479 = next^[j] 1 := by
  exact ⟨1, 106, by rw [itstep, it0, nx479, o1106]⟩
theorem ok480 : ∃ i j : ℕ, next^[i] 480 = next^[j] 1 := by
  exact ⟨2, 111, by rw [itstep, itstep, it0, nx480, nx487, o1111]⟩
theorem ok481 : ∃ i j : ℕ, next^[i] 481 = next^[j] 1 := by
  exact ⟨0, 106, by rw [it0, o1106]⟩
theorem ok482 : ∃ i j : ℕ, next^[i] 482 = next^[j] 1 := by
  exact ⟨2, 107, by rw [itstep, itstep, it0, nx482, nx483, o1107]⟩
theorem ok483 : ∃ i j : ℕ, next^[i] 483 = next^[j] 1 := by
  exact ⟨1, 107, by rw [itstep, it0, nx483, o1107]⟩
theorem ok484 : ∃ i j : ℕ, next^[i] 484 = next^[j] 1 := by
  exact ⟨1, 107, by rw [itstep, it0, nx484, o1107]⟩
theorem ok485 : ∃ i j : ℕ, next^[i] 485 = next^[j] 1 := by
  exact ⟨0, 107, by rw [it0, o1107]⟩
theorem ok486 : ∃ i j : ℕ, next^[i] 486 = next^[j] 1 := by
  exact ⟨2, 111, by rw [itstep, itstep, it0, nx486, nx487, o1111]⟩
theorem ok487 : ∃ i j : ℕ, next^[i] 487 = next^[j] 1 := by
  exact ⟨1, 111, by rw [itstep, it0, nx487, o1111]⟩
theorem ok488 : ∃ i j : ℕ, next^[i] 488 = next^[j] 1 := by
  exact ⟨1, 110, by rw [itstep, it0, nx488, o1110]⟩
theorem ok489 : ∃ i j : ℕ, next^[i] 489 = next^[j] 1 := by
  exact ⟨0, 108, by rw [it0, o1108]⟩
theorem ok490 : ∃ i j : ℕ, next^[i] 490 = next^[j] 1 := by
  exact ⟨2, 112, by rw [itstep, itstep, it0, nx490, nx491, o1112]⟩
theorem ok491 : ∃ i j : ℕ, next^[i] 491 = next^[j] 1 := by
  exact ⟨1, 112, by rw [itstep, it0, nx491, o1112]⟩
theorem ok492 : ∃ i j : ℕ, next^[i] 492 = next^[j] 1 := by
  exact ⟨1, 111, by rw [itstep, it0, nx492, o1111]⟩
theorem ok493 : ∃ i j : ℕ, next^[i] 493 = next^[j] 1 := by
  exact ⟨0, 109, by rw [it0, o1109]⟩
theorem ok494 : ∃ i j : ℕ, next^[i] 494 = next^[j] 1 := by
  exact ⟨1, 110, by rw [itstep, it0, nx494, o1110]⟩
theorem ok495 : ∃ i j : ℕ, next^[i] 495 = next^[j] 1 := by
  exact ⟨0, 110, by rw [it0, o1110]⟩
theorem ok496 : ∃ i j : ℕ, next^[i] 496 = next^[j] 1 := by
  exact ⟨1, 111, by rw [itstep, it0, nx496, o1111]⟩
theorem ok497 : ∃ i j : ℕ, next^[i] 497 = next^[j] 1 := by
  exact ⟨0, 111, by rw [it0, o1111]⟩
theorem ok498 : ∃ i j : ℕ, next^[i] 498 = next^[j] 1 := by
  exact ⟨3, 115, by rw [itstep, itstep, itstep, it0, nx498, nx503, nx505, o1115]⟩
theorem ok499 : ∃ i j : ℕ, next^[i] 499 = next^[j] 1 := by
  exact ⟨0, 112, by rw [it0, o1112]⟩
theorem ok500 : ∃ i j : ℕ, next^[i] 500 = next^[j] 1 := by
  exact ⟨2, 118, by rw [itstep, itstep, it0, nx500, nx511, o1118]⟩
theorem ok501 : ∃ i j : ℕ, next^[i] 501 = next^[j] 1 := by
  exact ⟨0, 113, by rw [it0, o1113]⟩
theorem ok502 : ∃ i j : ℕ, next^[i] 502 = next^[j] 1 := by
  exact ⟨2, 114, by rw [itstep, itstep, it0, nx502, nx507, o1114]⟩
theorem ok503 : ∃ i j : ℕ, next^[i] 503 = next^[j] 1 := by
  exact ⟨2, 115, by rw [itstep, itstep, it0, nx503, nx505, o1115]⟩
theorem ok504 : ∃ i j : ℕ, next^[i] 504 = next^[j] 1 := by
  exact ⟨2, 117, by rw [itstep, itstep, it0, nx504, nx515, o1117]⟩
theorem ok505 : ∃ i j : ℕ, next^[i] 505 = next^[j] 1 := by
  exact ⟨1, 115, by rw [itstep, it0, nx505, o1115]⟩
theorem ok506 : ∃ i j : ℕ, next^[i] 506 = next^[j] 1 := by
  exact ⟨2, 118, by rw [itstep, itstep, it0, nx506, nx511, o1118]⟩
theorem ok507 : ∃ i j : ℕ, next^[i] 507 = next^[j] 1 := by
  exact ⟨1, 114, by rw [itstep, it0, nx507, o1114]⟩
theorem ok508 : ∃ i j : ℕ, next^[i] 508 = next^[j] 1 := by
  exact ⟨2, 117, by rw [itstep, itstep, it0, nx508, nx515, o1117]⟩
theorem ok509 : ∃ i j : ℕ, next^[i] 509 = next^[j] 1 := by
  exact ⟨0, 114, by rw [it0, o1114]⟩
theorem ok510 : ∃ i j : ℕ, next^[i] 510 = next^[j] 1 := by
  exact ⟨2, 118, by rw [itstep, itstep, it0, nx510, nx511, o1118]⟩
theorem ok511 : ∃ i j : ℕ, next^[i] 511 = next^[j] 1 := by
  exact ⟨1, 118, by rw [itstep, it0, nx511, o1118]⟩
theorem ok512 : ∃ i j : ℕ, next^[i] 512 = next^[j] 1 := by
  exact ⟨1, 117, by rw [itstep, it0, nx512, o1117]⟩
theorem ok513 : ∃ i j : ℕ, next^[i] 513 = next^[j] 1 := by
  exact ⟨0, 115, by rw [it0, o1115]⟩
theorem ok514 : ∃ i j : ℕ, next^[i] 514 = next^[j] 1 := by
  exact ⟨2, 117, by rw [itstep, itstep, it0, nx514, nx515, o1117]⟩
theorem ok515 : ∃ i j : ℕ, next^[i] 515 = next^[j] 1 := by
  exact ⟨1, 117, by rw [itstep, it0, nx515, o1117]⟩
theorem ok516 : ∃ i j : ℕ, next^[i] 516 = next^[j] 1 := by
  exact ⟨1, 116, by rw [itstep, it0, nx516, o1116]⟩
theorem ok517 : ∃ i j : ℕ, next^[i] 517 = next^[j] 1 := by
  exact ⟨0, 116, by rw [it0, o1116]⟩
theorem ok518 : ∃ i j : ℕ, next^[i] 518 = next^[j] 1 := by
  exact ⟨2, 119, by rw [itstep, itstep, it0, nx518, nx523, o1119]⟩
theorem ok519 : ∃ i j : ℕ, next^[i] 519 = next^[j] 1 := by
  exact ⟨0, 117, by rw [it0, o1117]⟩
theorem ok520 : ∃ i j : ℕ, next^[i] 520 = next^[j] 1 := by
  exact ⟨2, 120, by rw [itstep, itstep, it0, nx520, nx527, o1120]⟩
theorem ok521 : ∃ i j : ℕ, next^[i] 521 = next^[j] 1 := by
  exact ⟨0, 118, by rw [it0, o1118]⟩
theorem ok522 : ∃ i j : ℕ, next^[i] 522 = next^[j] 1 := by
  exact ⟨2, 119, by rw [itstep, itstep, it0, nx522, nx523, o1119]⟩
theorem ok523 : ∃ i j : ℕ, next^[i] 523 = next^[j] 1 := by
  exact ⟨1, 119, by rw [itstep, it0, nx523, o1119]⟩
theorem ok524 : ∃ i j : ℕ, next^[i] 524 = next^[j] 1 := by
  exact ⟨4, 121, by rw [itstep, itstep, itstep, itstep, it0, nx524, nx531, nx535, nx537, o1121]⟩
theorem ok525 : ∃ i j : ℕ, next^[i] 525 = next^[j] 1 := by
  exact ⟨0, 119, by rw [it0, o1119]⟩
theorem ok526 : ∃ i j : ℕ, next^[i] 526 = next^[j] 1 := by
  exact ⟨2, 120, by rw [itstep, itstep, it0, nx526, nx527, o1120]⟩
theorem ok527 : ∃ i j : ℕ, next^[i] 527 = next^[j] 1 := by
  exact ⟨1, 120, by rw [itstep, it0, nx527, o1120]⟩
theorem ok528 : ∃ i j : ℕ, next^[i] 528 = next^[j] 1 := by
  exact ⟨1, 122, by rw [itstep, it0, nx528, o1122]⟩
theorem ok529 : ∃ i j : ℕ, next^[i] 529 = next^[j] 1 := by
  exact ⟨0, 120, by rw [it0, o1120]⟩
theorem ok530 : ∃ i j : ℕ, next^[i] 530 = next^[j] 1 := by
  exact ⟨2, 121, by rw [itstep, itstep, it0, nx530, nx537, o1121]⟩
theorem ok531 : ∃ i j : ℕ, next^[i] 531 = next^[j] 1 := by
  exact ⟨3, 121, by rw [itstep, itstep, itstep, it0, nx531, nx535, nx537, o1121]⟩
theorem ok532 : ∃ i j : ℕ, next^[i] 532 = next^[j] 1 := by
  exact ⟨4, 121, by rw [itstep, itstep, itstep, itstep, it0, nx532, nx533, nx535, nx537, o1121]⟩
theorem ok533 : ∃ i j : ℕ, next^[i] 533 = next^[j] 1 := by
  exact ⟨3, 121, by rw [itstep, itstep, itstep, it0, nx533, nx535, nx537, o1121]⟩
theorem ok534 : ∃ i j : ℕ, next^[i] 534 = next^[j] 1 := by
  exact ⟨1, 121, by rw [itstep, it0, nx534, o1121]⟩
theorem ok535 : ∃ i j : ℕ, next^[i] 535 = next^[j] 1 := by
  exact ⟨2, 121, by rw [itstep, itstep, it0, nx535, nx537, o1121]⟩
theorem ok536 : ∃ i j : ℕ, next^[i] 536 = next^[j] 1 := by
  exact ⟨2, 121, by rw [itstep, itstep, it0, nx536, nx537, o1121]⟩
theorem ok537 : ∃ i j : ℕ, next^[i] 537 = next^[j] 1 := by
  exact ⟨1, 121, by rw [itstep, it0, nx537, o1121]⟩
theorem ok538 : ∃ i j : ℕ, next^[i] 538 = next^[j] 1 := by
  exact ⟨6, 128, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx538, nx543, nx551, nx555, nx557, nx579, o1128]⟩
theorem ok539 : ∃ i j : ℕ, next^[i] 539 = next^[j] 1 := by
  exact ⟨0, 121, by rw [it0, o1121]⟩
theorem ok540 : ∃ i j : ℕ, next^[i] 540 = next^[j] 1 := by
  exact ⟨1, 122, by rw [itstep, it0, nx540, o1122]⟩
theorem ok541 : ∃ i j : ℕ, next^[i] 541 = next^[j] 1 := by
  exact ⟨0, 122, by rw [it0, o1122]⟩
theorem ok542 : ∃ i j : ℕ, next^[i] 542 = next^[j] 1 := by
  exact ⟨6, 128, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx542, nx543, nx551, nx555, nx557, nx579, o1128]⟩
theorem ok543 : ∃ i j : ℕ, next^[i] 543 = next^[j] 1 := by
  exact ⟨5, 128, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx543, nx551, nx555, nx557, nx579, o1128]⟩
theorem ok544 : ∃ i j : ℕ, next^[i] 544 = next^[j] 1 := by
  exact ⟨3, 127, by rw [itstep, itstep, itstep, it0, nx544, nx549, nx559, o1127]⟩
theorem ok545 : ∃ i j : ℕ, next^[i] 545 = next^[j] 1 := by
  exact ⟨0, 123, by rw [it0, o1123]⟩
theorem ok546 : ∃ i j : ℕ, next^[i] 546 = next^[j] 1 := by
  exact ⟨2, 126, by rw [itstep, itstep, it0, nx546, nx565, o1126]⟩
theorem ok547 : ∃ i j : ℕ, next^[i] 547 = next^[j] 1 := by
  exact ⟨0, 124, by rw [it0, o1124]⟩
theorem ok548 : ∃ i j : ℕ, next^[i] 548 = next^[j] 1 := by
  exact ⟨4, 128, by rw [itstep, itstep, itstep, itstep, it0, nx548, nx561, nx571, nx579, o1128]⟩
theorem ok549 : ∃ i j : ℕ, next^[i] 549 = next^[j] 1 := by
  exact ⟨2, 127, by rw [itstep, itstep, it0, nx549, nx559, o1127]⟩
theorem ok550 : ∃ i j : ℕ, next^[i] 550 = next^[j] 1 := by
  exact ⟨3, 128, by rw [itstep, itstep, itstep, it0, nx550, nx557, nx579, o1128]⟩
theorem ok551 : ∃ i j : ℕ, next^[i] 551 = next^[j] 1 := by
  exact ⟨4, 128, by rw [itstep, itstep, itstep, itstep, it0, nx551, nx555, nx557, nx579, o1128]⟩
theorem ok552 : ∃ i j : ℕ, next^[i] 552 = next^[j] 1 := by
  exact ⟨4, 128, by rw [itstep, itstep, itstep, itstep, it0, nx552, nx553, nx557, nx579, o1128]⟩
theorem ok553 : ∃ i j : ℕ, next^[i] 553 = next^[j] 1 := by
  exact ⟨3, 128, by rw [itstep, itstep, itstep, it0, nx553, nx557, nx579, o1128]⟩
theorem ok554 : ∃ i j : ℕ, next^[i] 554 = next^[j] 1 := by
  exact ⟨4, 128, by rw [itstep, itstep, itstep, itstep, it0, nx554, nx555, nx557, nx579, o1128]⟩
theorem ok555 : ∃ i j : ℕ, next^[i] 555 = next^[j] 1 := by
  exact ⟨3, 128, by rw [itstep, itstep, itstep, it0, nx555, nx557, nx579, o1128]⟩
theorem ok556 : ∃ i j : ℕ, next^[i] 556 = next^[j] 1 := by
  exact ⟨3, 128, by rw [itstep, itstep, itstep, it0, nx556, nx557, nx579, o1128]⟩
theorem ok557 : ∃ i j : ℕ, next^[i] 557 = next^[j] 1 := by
  exact ⟨2, 128, by rw [itstep, itstep, it0, nx557, nx579, o1128]⟩
theorem ok558 : ∃ i j : ℕ, next^[i] 558 = next^[j] 1 := by
  exact ⟨3, 128, by rw [itstep, itstep, itstep, it0, nx558, nx577, nx579, o1128]⟩
theorem ok559 : ∃ i j : ℕ, next^[i] 559 = next^[j] 1 := by
  exact ⟨1, 127, by rw [itstep, it0, nx559, o1127]⟩
theorem ok560 : ∃ i j : ℕ, next^[i] 560 = next^[j] 1 := by
  exact ⟨2, 127, by rw [itstep, itstep, it0, nx560, nx573, o1127]⟩
theorem ok561 : ∃ i j : ℕ, next^[i] 561 = next^[j] 1 := by
  exact ⟨3, 128, by rw [itstep, itstep, itstep, it0, nx561, nx571, nx579, o1128]⟩
theorem ok562 : ∃ i j : ℕ, next^[i] 562 = next^[j] 1 := by
  exact ⟨4, 128, by rw [itstep, itstep, itstep, itstep, it0, nx562, nx569, nx571, nx579, o1128]⟩
theorem ok563 : ∃ i j : ℕ, next^[i] 563 = next^[j] 1 := by
  exact ⟨0, 125, by rw [it0, o1125]⟩
theorem ok564 : ∃ i j : ℕ, next^[i] 564 = next^[j] 1 := by
  exact ⟨2, 126, by rw [itstep, itstep, it0, nx564, nx565, o1126]⟩
theorem ok565 : ∃ i j : ℕ, next^[i] 565 = next^[j] 1 := by
  exact ⟨1, 126, by rw [itstep, it0, nx565, o1126]⟩
theorem ok566 : ∃ i j : ℕ, next^[i] 566 = next^[j] 1 := by
  exact ⟨1, 126, by rw [itstep, it0, nx566, o1126]⟩
theorem ok567 : ∃ i j : ℕ, next^[i] 567 = next^[j] 1 := by
  exact ⟨0, 126, by rw [it0, o1126]⟩
theorem ok568 : ∃ i j : ℕ, next^[i] 568 = next^[j] 1 := by
  exact ⟨2, 127, by rw [itstep, itstep, it0, nx568, nx573, o1127]⟩
theorem ok569 : ∃ i j : ℕ, next^[i] 569 = next^[j] 1 := by
  exact ⟨3, 128, by rw [itstep, itstep, itstep, it0, nx569, nx571, nx579, o1128]⟩
theorem ok570 : ∃ i j : ℕ, next^[i] 570 = next^[j] 1 := by
  exact ⟨5, 130, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx570, nx581, nx585, nx589, nx599, o1130]⟩
theorem ok571 : ∃ i j : ℕ, next^[i] 571 = next^[j] 1 := by
  exact ⟨2, 128, by rw [itstep, itstep, it0, nx571, nx579, o1128]⟩
theorem ok572 : ∃ i j : ℕ, next^[i] 572 = next^[j] 1 := by
  exact ⟨3, 128, by rw [itstep, itstep, itstep, it0, nx572, nx577, nx579, o1128]⟩
theorem ok573 : ∃ i j : ℕ, next^[i] 573 = next^[j] 1 := by
  exact ⟨1, 127, by rw [itstep, it0, nx573, o1127]⟩
theorem ok574 : ∃ i j : ℕ, next^[i] 574 = next^[j] 1 := by
  exact ⟨1, 127, by rw [itstep, it0, nx574, o1127]⟩
theorem ok575 : ∃ i j : ℕ, next^[i] 575 = next^[j] 1 := by
  exact ⟨0, 127, by rw [it0, o1127]⟩
theorem ok576 : ∃ i j : ℕ, next^[i] 576 = next^[j] 1 := by
  exact ⟨5, 130, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx576, nx581, nx585, nx589, nx599, o1130]⟩
theorem ok577 : ∃ i j : ℕ, next^[i] 577 = next^[j] 1 := by
  exact ⟨2, 128, by rw [itstep, itstep, it0, nx577, nx579, o1128]⟩
theorem ok578 : ∃ i j : ℕ, next^[i] 578 = next^[j] 1 := by
  exact ⟨4, 130, by rw [itstep, itstep, itstep, itstep, it0, nx578, nx585, nx589, nx599, o1130]⟩
theorem ok579 : ∃ i j : ℕ, next^[i] 579 = next^[j] 1 := by
  exact ⟨1, 128, by rw [itstep, it0, nx579, o1128]⟩
theorem ok580 : ∃ i j : ℕ, next^[i] 580 = next^[j] 1 := by
  exact ⟨5, 130, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx580, nx581, nx585, nx589, nx599, o1130]⟩
theorem ok581 : ∃ i j : ℕ, next^[i] 581 = next^[j] 1 := by
  exact ⟨4, 130, by rw [itstep, itstep, itstep, itstep, it0, nx581, nx585, nx589, nx599, o1130]⟩
theorem ok582 : ∃ i j : ℕ, next^[i] 582 = next^[j] 1 := by
  exact ⟨1, 128, by rw [itstep, it0, nx582, o1128]⟩
theorem ok583 : ∃ i j : ℕ, next^[i] 583 = next^[j] 1 := by
  exact ⟨0, 128, by rw [it0, o1128]⟩
theorem ok584 : ∃ i j : ℕ, next^[i] 584 = next^[j] 1 := by
  exact ⟨4, 130, by rw [itstep, itstep, itstep, itstep, it0, nx584, nx585, nx589, nx599, o1130]⟩
theorem ok585 : ∃ i j : ℕ, next^[i] 585 = next^[j] 1 := by
  exact ⟨3, 130, by rw [itstep, itstep, itstep, it0, nx585, nx589, nx599, o1130]⟩
theorem ok586 : ∃ i j : ℕ, next^[i] 586 = next^[j] 1 := by
  exact ⟨1, 129, by rw [itstep, it0, nx586, o1129]⟩
theorem ok587 : ∃ i j : ℕ, next^[i] 587 = next^[j] 1 := by
  exact ⟨0, 129, by rw [it0, o1129]⟩
theorem ok588 : ∃ i j : ℕ, next^[i] 588 = next^[j] 1 := by
  exact ⟨3, 132, by rw [itstep, itstep, itstep, it0, nx588, nx601, nx609, o1132]⟩
theorem ok589 : ∃ i j : ℕ, next^[i] 589 = next^[j] 1 := by
  exact ⟨2, 130, by rw [itstep, itstep, it0, nx589, nx599, o1130]⟩
theorem ok590 : ∃ i j : ℕ, next^[i] 590 = next^[j] 1 := by
  exact ⟨4, 132, by rw [itstep, itstep, itstep, itstep, it0, nx590, nx597, nx607, nx609, o1132]⟩
theorem ok591 : ∃ i j : ℕ, next^[i] 591 = next^[j] 1 := by
  exact ⟨5, 132, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx591, nx595, nx597, nx607, nx609, o1132]⟩
theorem ok592 : ∃ i j : ℕ, next^[i] 592 = next^[j] 1 := by
  exact ⟨5, 132, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx592, nx593, nx597, nx607, nx609, o1132]⟩
theorem ok593 : ∃ i j : ℕ, next^[i] 593 = next^[j] 1 := by
  exact ⟨4, 132, by rw [itstep, itstep, itstep, itstep, it0, nx593, nx597, nx607, nx609, o1132]⟩
theorem ok594 : ∃ i j : ℕ, next^[i] 594 = next^[j] 1 := by
  exact ⟨5, 132, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx594, nx595, nx597, nx607, nx609, o1132]⟩
theorem ok595 : ∃ i j : ℕ, next^[i] 595 = next^[j] 1 := by
  exact ⟨4, 132, by rw [itstep, itstep, itstep, itstep, it0, nx595, nx597, nx607, nx609, o1132]⟩
theorem ok596 : ∃ i j : ℕ, next^[i] 596 = next^[j] 1 := by
  exact ⟨4, 132, by rw [itstep, itstep, itstep, itstep, it0, nx596, nx597, nx607, nx609, o1132]⟩
theorem ok597 : ∃ i j : ℕ, next^[i] 597 = next^[j] 1 := by
  exact ⟨3, 132, by rw [itstep, itstep, itstep, it0, nx597, nx607, nx609, o1132]⟩
theorem ok598 : ∃ i j : ℕ, next^[i] 598 = next^[j] 1 := by
  exact ⟨1, 131, by rw [itstep, it0, nx598, o1131]⟩
theorem ok599 : ∃ i j : ℕ, next^[i] 599 = next^[j] 1 := by
  exact ⟨1, 130, by rw [itstep, it0, nx599, o1130]⟩
theorem ok600 : ∃ i j : ℕ, next^[i] 600 = next^[j] 1 := by
  exact ⟨3, 132, by rw [itstep, itstep, itstep, it0, nx600, nx601, nx609, o1132]⟩
theorem ok601 : ∃ i j : ℕ, next^[i] 601 = next^[j] 1 := by
  exact ⟨2, 132, by rw [itstep, itstep, it0, nx601, nx609, o1132]⟩
theorem ok602 : ∃ i j : ℕ, next^[i] 602 = next^[j] 1 := by
  exact ⟨3, 132, by rw [itstep, itstep, itstep, it0, nx602, nx607, nx609, o1132]⟩
theorem ok603 : ∃ i j : ℕ, next^[i] 603 = next^[j] 1 := by
  exact ⟨0, 130, by rw [it0, o1130]⟩
theorem ok604 : ∃ i j : ℕ, next^[i] 604 = next^[j] 1 := by
  exact ⟨3, 135, by rw [itstep, itstep, itstep, it0, nx604, nx615, nx617, o1135]⟩
theorem ok605 : ∃ i j : ℕ, next^[i] 605 = next^[j] 1 := by
  exact ⟨0, 131, by rw [it0, o1131]⟩
theorem ok606 : ∃ i j : ℕ, next^[i] 606 = next^[j] 1 := by
  exact ⟨2, 134, by rw [itstep, itstep, it0, nx606, nx611, o1134]⟩
theorem ok607 : ∃ i j : ℕ, next^[i] 607 = next^[j] 1 := by
  exact ⟨2, 132, by rw [itstep, itstep, it0, nx607, nx609, o1132]⟩
theorem ok608 : ∃ i j : ℕ, next^[i] 608 = next^[j] 1 := by
  exact ⟨3, 135, by rw [itstep, itstep, itstep, it0, nx608, nx615, nx617, o1135]⟩
theorem ok609 : ∃ i j : ℕ, next^[i] 609 = next^[j] 1 := by
  exact ⟨1, 132, by rw [itstep, it0, nx609, o1132]⟩
theorem ok610 : ∃ i j : ℕ, next^[i] 610 = next^[j] 1 := by
  exact ⟨2, 134, by rw [itstep, itstep, it0, nx610, nx611, o1134]⟩
theorem ok611 : ∃ i j : ℕ, next^[i] 611 = next^[j] 1 := by
  exact ⟨1, 134, by rw [itstep, it0, nx611, o1134]⟩
theorem ok612 : ∃ i j : ℕ, next^[i] 612 = next^[j] 1 := by
  exact ⟨2, 134, by rw [itstep, itstep, it0, nx612, nx623, o1134]⟩
theorem ok613 : ∃ i j : ℕ, next^[i] 613 = next^[j] 1 := by
  exact ⟨0, 132, by rw [it0, o1132]⟩
theorem ok614 : ∃ i j : ℕ, next^[i] 614 = next^[j] 1 := by
  exact ⟨3, 134, by rw [itstep, itstep, itstep, it0, nx614, nx619, nx623, o1134]⟩
theorem ok615 : ∃ i j : ℕ, next^[i] 615 = next^[j] 1 := by
  exact ⟨2, 135, by rw [itstep, itstep, it0, nx615, nx617, o1135]⟩
theorem ok616 : ∃ i j : ℕ, next^[i] 616 = next^[j] 1 := by
  exact ⟨3, 138, by rw [itstep, itstep, itstep, it0, nx616, nx629, nx631, o1138]⟩
theorem ok617 : ∃ i j : ℕ, next^[i] 617 = next^[j] 1 := by
  exact ⟨1, 135, by rw [itstep, it0, nx617, o1135]⟩
theorem ok618 : ∃ i j : ℕ, next^[i] 618 = next^[j] 1 := by
  exact ⟨1, 134, by rw [itstep, it0, nx618, o1134]⟩
theorem ok619 : ∃ i j : ℕ, next^[i] 619 = next^[j] 1 := by
  exact ⟨2, 134, by rw [itstep, itstep, it0, nx619, nx623, o1134]⟩
theorem ok620 : ∃ i j : ℕ, next^[i] 620 = next^[j] 1 := by
  exact ⟨1, 133, by rw [itstep, it0, nx620, o1133]⟩
theorem ok621 : ∃ i j : ℕ, next^[i] 621 = next^[j] 1 := by
  exact ⟨0, 133, by rw [it0, o1133]⟩
theorem ok622 : ∃ i j : ℕ, next^[i] 622 = next^[j] 1 := by
  exact ⟨2, 134, by rw [itstep, itstep, it0, nx622, nx623, o1134]⟩
theorem ok623 : ∃ i j : ℕ, next^[i] 623 = next^[j] 1 := by
  exact ⟨1, 134, by rw [itstep, it0, nx623, o1134]⟩
theorem ok624 : ∃ i j : ℕ, next^[i] 624 = next^[j] 1 := by
  exact ⟨1, 134, by rw [itstep, it0, nx624, o1134]⟩
theorem ok625 : ∃ i j : ℕ, next^[i] 625 = next^[j] 1 := by
  exact ⟨0, 134, by rw [it0, o1134]⟩
theorem ok626 : ∃ i j : ℕ, next^[i] 626 = next^[j] 1 := by
  exact ⟨1, 135, by rw [itstep, it0, nx626, o1135]⟩
theorem ok627 : ∃ i j : ℕ, next^[i] 627 = next^[j] 1 := by
  exact ⟨0, 135, by rw [it0, o1135]⟩
theorem ok628 : ∃ i j : ℕ, next^[i] 628 = next^[j] 1 := by
  exact ⟨2, 136, by rw [itstep, itstep, it0, nx628, nx633, o1136]⟩
theorem ok629 : ∃ i j : ℕ, next^[i] 629 = next^[j] 1 := by
  exact ⟨2, 138, by rw [itstep, itstep, it0, nx629, nx631, o1138]⟩
theorem ok630 : ∃ i j : ℕ, next^[i] 630 = next^[j] 1 := by
  exact ⟨13, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx630, nx641, nx649, nx651, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok631 : ∃ i j : ℕ, next^[i] 631 = next^[j] 1 := by
  exact ⟨1, 138, by rw [itstep, it0, nx631, o1138]⟩
theorem ok632 : ∃ i j : ℕ, next^[i] 632 = next^[j] 1 := by
  exact ⟨1, 137, by rw [itstep, it0, nx632, o1137]⟩
theorem ok633 : ∃ i j : ℕ, next^[i] 633 = next^[j] 1 := by
  exact ⟨1, 136, by rw [itstep, it0, nx633, o1136]⟩
theorem ok634 : ∃ i j : ℕ, next^[i] 634 = next^[j] 1 := by
  exact ⟨1, 138, by rw [itstep, it0, nx634, o1138]⟩
theorem ok635 : ∃ i j : ℕ, next^[i] 635 = next^[j] 1 := by
  exact ⟨0, 136, by rw [it0, o1136]⟩
theorem ok636 : ∃ i j : ℕ, next^[i] 636 = next^[j] 1 := by
  exact ⟨13, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx636, nx641, nx649, nx651, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok637 : ∃ i j : ℕ, next^[i] 637 = next^[j] 1 := by
  exact ⟨0, 137, by rw [it0, o1137]⟩
theorem ok638 : ∃ i j : ℕ, next^[i] 638 = next^[j] 1 := by
  exact ⟨3, 140, by rw [itstep, itstep, itstep, it0, nx638, nx655, nx663, o1140]⟩
theorem ok639 : ∃ i j : ℕ, next^[i] 639 = next^[j] 1 := by
  exact ⟨0, 138, by rw [it0, o1138]⟩
theorem ok640 : ∃ i j : ℕ, next^[i] 640 = next^[j] 1 := by
  exact ⟨11, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx640, nx651, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok641 : ∃ i j : ℕ, next^[i] 641 = next^[j] 1 := by
  exact ⟨12, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx641, nx649, nx651, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok642 : ∃ i j : ℕ, next^[i] 642 = next^[j] 1 := by
  exact ⟨4, 140, by rw [itstep, itstep, itstep, itstep, it0, nx642, nx647, nx655, nx663, o1140]⟩
theorem ok643 : ∃ i j : ℕ, next^[i] 643 = next^[j] 1 := by
  exact ⟨5, 140, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx643, nx645, nx659, nx661, nx665, o1140]⟩
theorem ok644 : ∃ i j : ℕ, next^[i] 644 = next^[j] 1 := by
  exact ⟨5, 140, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx644, nx645, nx659, nx661, nx665, o1140]⟩
theorem ok645 : ∃ i j : ℕ, next^[i] 645 = next^[j] 1 := by
  exact ⟨4, 140, by rw [itstep, itstep, itstep, itstep, it0, nx645, nx659, nx661, nx665, o1140]⟩
theorem ok646 : ∃ i j : ℕ, next^[i] 646 = next^[j] 1 := by
  exact ⟨5, 140, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx646, nx657, nx659, nx661, nx665, o1140]⟩
theorem ok647 : ∃ i j : ℕ, next^[i] 647 = next^[j] 1 := by
  exact ⟨3, 140, by rw [itstep, itstep, itstep, it0, nx647, nx655, nx663, o1140]⟩
theorem ok648 : ∃ i j : ℕ, next^[i] 648 = next^[j] 1 := by
  exact ⟨1, 139, by rw [itstep, it0, nx648, o1139]⟩
theorem ok649 : ∃ i j : ℕ, next^[i] 649 = next^[j] 1 := by
  exact ⟨11, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx649, nx651, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok650 : ∃ i j : ℕ, next^[i] 650 = next^[j] 1 := by
  exact ⟨11, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx650, nx651, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok651 : ∃ i j : ℕ, next^[i] 651 = next^[j] 1 := by
  exact ⟨10, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx651, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok652 : ∃ i j : ℕ, next^[i] 652 = next^[j] 1 := by
  exact ⟨1, 141, by rw [itstep, it0, nx652, o1141]⟩
theorem ok653 : ∃ i j : ℕ, next^[i] 653 = next^[j] 1 := by
  exact ⟨0, 139, by rw [it0, o1139]⟩
theorem ok654 : ∃ i j : ℕ, next^[i] 654 = next^[j] 1 := by
  exact ⟨2, 140, by rw [itstep, itstep, it0, nx654, nx665, o1140]⟩
theorem ok655 : ∃ i j : ℕ, next^[i] 655 = next^[j] 1 := by
  exact ⟨2, 140, by rw [itstep, itstep, it0, nx655, nx663, o1140]⟩
theorem ok656 : ∃ i j : ℕ, next^[i] 656 = next^[j] 1 := by
  exact ⟨3, 140, by rw [itstep, itstep, itstep, it0, nx656, nx661, nx665, o1140]⟩
theorem ok657 : ∃ i j : ℕ, next^[i] 657 = next^[j] 1 := by
  exact ⟨4, 140, by rw [itstep, itstep, itstep, itstep, it0, nx657, nx659, nx661, nx665, o1140]⟩
theorem ok658 : ∃ i j : ℕ, next^[i] 658 = next^[j] 1 := by
  exact ⟨2, 140, by rw [itstep, itstep, it0, nx658, nx663, o1140]⟩
theorem ok659 : ∃ i j : ℕ, next^[i] 659 = next^[j] 1 := by
  exact ⟨3, 140, by rw [itstep, itstep, itstep, it0, nx659, nx661, nx665, o1140]⟩
theorem ok660 : ∃ i j : ℕ, next^[i] 660 = next^[j] 1 := by
  exact ⟨1, 140, by rw [itstep, it0, nx660, o1140]⟩
theorem ok661 : ∃ i j : ℕ, next^[i] 661 = next^[j] 1 := by
  exact ⟨2, 140, by rw [itstep, itstep, it0, nx661, nx665, o1140]⟩
theorem ok662 : ∃ i j : ℕ, next^[i] 662 = next^[j] 1 := by
  exact ⟨2, 140, by rw [itstep, itstep, it0, nx662, nx663, o1140]⟩
theorem ok663 : ∃ i j : ℕ, next^[i] 663 = next^[j] 1 := by
  exact ⟨1, 140, by rw [itstep, it0, nx663, o1140]⟩
theorem ok664 : ∃ i j : ℕ, next^[i] 664 = next^[j] 1 := by
  exact ⟨2, 140, by rw [itstep, itstep, it0, nx664, nx665, o1140]⟩
theorem ok665 : ∃ i j : ℕ, next^[i] 665 = next^[j] 1 := by
  exact ⟨1, 140, by rw [itstep, it0, nx665, o1140]⟩
theorem ok666 : ∃ i j : ℕ, next^[i] 666 = next^[j] 1 := by
  exact ⟨1, 140, by rw [itstep, it0, nx666, o1140]⟩
theorem ok667 : ∃ i j : ℕ, next^[i] 667 = next^[j] 1 := by
  exact ⟨0, 140, by rw [it0, o1140]⟩
theorem ok668 : ∃ i j : ℕ, next^[i] 668 = next^[j] 1 := by
  exact ⟨9, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx668, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok669 : ∃ i j : ℕ, next^[i] 669 = next^[j] 1 := by
  exact ⟨0, 141, by rw [it0, o1141]⟩
theorem ok670 : ∃ i j : ℕ, next^[i] 670 = next^[j] 1 := by
  exact ⟨10, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx670, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok671 : ∃ i j : ℕ, next^[i] 671 = next^[j] 1 := by
  exact ⟨9, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx671, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok672 : ∃ i j : ℕ, next^[i] 672 = next^[j] 1 := by
  exact ⟨1, 142, by rw [itstep, it0, nx672, o1142]⟩
theorem ok673 : ∃ i j : ℕ, next^[i] 673 = next^[j] 1 := by
  exact ⟨0, 142, by rw [it0, o1142]⟩
theorem ok674 : ∃ i j : ℕ, next^[i] 674 = next^[j] 1 := by
  exact ⟨2, 143, by rw [itstep, itstep, it0, nx674, nx679, o1143]⟩
theorem ok675 : ∃ i j : ℕ, next^[i] 675 = next^[j] 1 := by
  exact ⟨8, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx675, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok676 : ∃ i j : ℕ, next^[i] 676 = next^[j] 1 := by
  exact ⟨8, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx676, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok677 : ∃ i j : ℕ, next^[i] 677 = next^[j] 1 := by
  exact ⟨7, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx677, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok678 : ∃ i j : ℕ, next^[i] 678 = next^[j] 1 := by
  exact ⟨4, 144, by rw [itstep, itstep, itstep, itstep, it0, nx678, nx683, nx687, nx689, o1144]⟩
theorem ok679 : ∃ i j : ℕ, next^[i] 679 = next^[j] 1 := by
  exact ⟨1, 143, by rw [itstep, it0, nx679, o1143]⟩
theorem ok680 : ∃ i j : ℕ, next^[i] 680 = next^[j] 1 := by
  exact ⟨6, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx680, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok681 : ∃ i j : ℕ, next^[i] 681 = next^[j] 1 := by
  exact ⟨0, 143, by rw [it0, o1143]⟩
theorem ok682 : ∃ i j : ℕ, next^[i] 682 = next^[j] 1 := by
  exact ⟨2, 144, by rw [itstep, itstep, it0, nx682, nx689, o1144]⟩
theorem ok683 : ∃ i j : ℕ, next^[i] 683 = next^[j] 1 := by
  exact ⟨3, 144, by rw [itstep, itstep, itstep, it0, nx683, nx687, nx689, o1144]⟩
theorem ok684 : ∃ i j : ℕ, next^[i] 684 = next^[j] 1 := by
  exact ⟨7, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx684, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok685 : ∃ i j : ℕ, next^[i] 685 = next^[j] 1 := by
  exact ⟨6, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx685, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok686 : ∃ i j : ℕ, next^[i] 686 = next^[j] 1 := by
  exact ⟨1, 144, by rw [itstep, it0, nx686, o1144]⟩
theorem ok687 : ∃ i j : ℕ, next^[i] 687 = next^[j] 1 := by
  exact ⟨2, 144, by rw [itstep, itstep, it0, nx687, nx689, o1144]⟩
theorem ok688 : ∃ i j : ℕ, next^[i] 688 = next^[j] 1 := by
  exact ⟨6, 150, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx688, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok689 : ∃ i j : ℕ, next^[i] 689 = next^[j] 1 := by
  exact ⟨1, 144, by rw [itstep, it0, nx689, o1144]⟩
theorem ok690 : ∃ i j : ℕ, next^[i] 690 = next^[j] 1 := by
  exact ⟨1, 146, by rw [itstep, it0, nx690, o1146]⟩
theorem ok691 : ∃ i j : ℕ, next^[i] 691 = next^[j] 1 := by
  exact ⟨0, 144, by rw [it0, o1144]⟩
theorem ok692 : ∃ i j : ℕ, next^[i] 692 = next^[j] 1 := by
  exact ⟨4, 150, by rw [itstep, itstep, itstep, itstep, it0, nx692, nx697, nx705, nx719, o1150]⟩
theorem ok693 : ∃ i j : ℕ, next^[i] 693 = next^[j] 1 := by
  exact ⟨5, 150, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx693, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok694 : ∃ i j : ℕ, next^[i] 694 = next^[j] 1 := by
  exact ⟨5, 150, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx694, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok695 : ∃ i j : ℕ, next^[i] 695 = next^[j] 1 := by
  exact ⟨4, 150, by rw [itstep, itstep, itstep, itstep, it0, nx695, nx697, nx705, nx719, o1150]⟩
theorem ok696 : ∃ i j : ℕ, next^[i] 696 = next^[j] 1 := by
  exact ⟨4, 150, by rw [itstep, itstep, itstep, itstep, it0, nx696, nx697, nx705, nx719, o1150]⟩
theorem ok697 : ∃ i j : ℕ, next^[i] 697 = next^[j] 1 := by
  exact ⟨3, 150, by rw [itstep, itstep, itstep, it0, nx697, nx705, nx719, o1150]⟩
theorem ok698 : ∃ i j : ℕ, next^[i] 698 = next^[j] 1 := by
  exact ⟨4, 150, by rw [itstep, itstep, itstep, itstep, it0, nx698, nx703, nx705, nx719, o1150]⟩
theorem ok699 : ∃ i j : ℕ, next^[i] 699 = next^[j] 1 := by
  exact ⟨0, 145, by rw [it0, o1145]⟩
theorem ok700 : ∃ i j : ℕ, next^[i] 700 = next^[j] 1 := by
  exact ⟨1, 148, by rw [itstep, it0, nx700, o1148]⟩
theorem ok701 : ∃ i j : ℕ, next^[i] 701 = next^[j] 1 := by
  exact ⟨0, 146, by rw [it0, o1146]⟩
theorem ok702 : ∃ i j : ℕ, next^[i] 702 = next^[j] 1 := by
  exact ⟨2, 149, by rw [itstep, itstep, it0, nx702, nx707, o1149]⟩
theorem ok703 : ∃ i j : ℕ, next^[i] 703 = next^[j] 1 := by
  exact ⟨3, 150, by rw [itstep, itstep, itstep, it0, nx703, nx705, nx719, o1150]⟩
theorem ok704 : ∃ i j : ℕ, next^[i] 704 = next^[j] 1 := by
  exact ⟨3, 150, by rw [itstep, itstep, itstep, it0, nx704, nx705, nx719, o1150]⟩
theorem ok705 : ∃ i j : ℕ, next^[i] 705 = next^[j] 1 := by
  exact ⟨2, 150, by rw [itstep, itstep, it0, nx705, nx719, o1150]⟩
theorem ok706 : ∃ i j : ℕ, next^[i] 706 = next^[j] 1 := by
  exact ⟨3, 150, by rw [itstep, itstep, itstep, it0, nx706, nx717, nx719, o1150]⟩
theorem ok707 : ∃ i j : ℕ, next^[i] 707 = next^[j] 1 := by
  exact ⟨1, 149, by rw [itstep, it0, nx707, o1149]⟩
theorem ok708 : ∃ i j : ℕ, next^[i] 708 = next^[j] 1 := by
  exact ⟨2, 149, by rw [itstep, itstep, it0, nx708, nx713, o1149]⟩
theorem ok709 : ∃ i j : ℕ, next^[i] 709 = next^[j] 1 := by
  exact ⟨0, 147, by rw [it0, o1147]⟩
theorem ok710 : ∃ i j : ℕ, next^[i] 710 = next^[j] 1 := by
  exact ⟨1, 148, by rw [itstep, it0, nx710, o1148]⟩
theorem ok711 : ∃ i j : ℕ, next^[i] 711 = next^[j] 1 := by
  exact ⟨0, 148, by rw [it0, o1148]⟩
theorem ok712 : ∃ i j : ℕ, next^[i] 712 = next^[j] 1 := by
  exact ⟨2, 149, by rw [itstep, itstep, it0, nx712, nx713, o1149]⟩
theorem ok713 : ∃ i j : ℕ, next^[i] 713 = next^[j] 1 := by
  exact ⟨1, 149, by rw [itstep, it0, nx713, o1149]⟩
theorem ok714 : ∃ i j : ℕ, next^[i] 714 = next^[j] 1 := by
  exact ⟨1, 149, by rw [itstep, it0, nx714, o1149]⟩
theorem ok715 : ∃ i j : ℕ, next^[i] 715 = next^[j] 1 := by
  exact ⟨0, 149, by rw [it0, o1149]⟩
theorem ok716 : ∃ i j : ℕ, next^[i] 716 = next^[j] 1 := by
  exact ⟨2, 152, by rw [itstep, itstep, it0, nx716, nx721, o1152]⟩
theorem ok717 : ∃ i j : ℕ, next^[i] 717 = next^[j] 1 := by
  exact ⟨2, 150, by rw [itstep, itstep, it0, nx717, nx719, o1150]⟩
theorem ok718 : ∃ i j : ℕ, next^[i] 718 = next^[j] 1 := by
  exact ⟨8, 156, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx718, nx725, nx729, nx745, nx747, nx749, nx753, nx761, o1156]⟩
theorem ok719 : ∃ i j : ℕ, next^[i] 719 = next^[j] 1 := by
  exact ⟨1, 150, by rw [itstep, it0, nx719, o1150]⟩
theorem ok720 : ∃ i j : ℕ, next^[i] 720 = next^[j] 1 := by
  exact ⟨2, 152, by rw [itstep, itstep, it0, nx720, nx721, o1152]⟩
theorem ok721 : ∃ i j : ℕ, next^[i] 721 = next^[j] 1 := by
  exact ⟨1, 152, by rw [itstep, it0, nx721, o1152]⟩
theorem ok722 : ∃ i j : ℕ, next^[i] 722 = next^[j] 1 := by
  exact ⟨2, 152, by rw [itstep, itstep, it0, nx722, nx735, o1152]⟩
theorem ok723 : ∃ i j : ℕ, next^[i] 723 = next^[j] 1 := by
  exact ⟨0, 150, by rw [it0, o1150]⟩
theorem ok724 : ∃ i j : ℕ, next^[i] 724 = next^[j] 1 := by
  exact ⟨7, 157, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx724, nx731, nx741, nx755, nx757, nx759, nx763, o1157]⟩
theorem ok725 : ∃ i j : ℕ, next^[i] 725 = next^[j] 1 := by
  exact ⟨7, 156, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx725, nx729, nx745, nx747, nx749, nx753, nx761, o1156]⟩
theorem ok726 : ∃ i j : ℕ, next^[i] 726 = next^[j] 1 := by
  exact ⟨5, 156, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx726, nx727, nx749, nx753, nx761, o1156]⟩
theorem ok727 : ∃ i j : ℕ, next^[i] 727 = next^[j] 1 := by
  exact ⟨4, 156, by rw [itstep, itstep, itstep, itstep, it0, nx727, nx749, nx753, nx761, o1156]⟩
theorem ok728 : ∃ i j : ℕ, next^[i] 728 = next^[j] 1 := by
  exact ⟨5, 156, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx728, nx747, nx749, nx753, nx761, o1156]⟩
theorem ok729 : ∃ i j : ℕ, next^[i] 729 = next^[j] 1 := by
  exact ⟨6, 156, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx729, nx745, nx747, nx749, nx753, nx761, o1156]⟩
theorem ok730 : ∃ i j : ℕ, next^[i] 730 = next^[j] 1 := by
  exact ⟨1, 154, by rw [itstep, it0, nx730, o1154]⟩
theorem ok731 : ∃ i j : ℕ, next^[i] 731 = next^[j] 1 := by
  exact ⟨6, 157, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx731, nx741, nx755, nx757, nx759, nx763, o1157]⟩
theorem ok732 : ∃ i j : ℕ, next^[i] 732 = next^[j] 1 := by
  exact ⟨1, 153, by rw [itstep, it0, nx732, o1153]⟩
theorem ok733 : ∃ i j : ℕ, next^[i] 733 = next^[j] 1 := by
  exact ⟨0, 151, by rw [it0, o1151]⟩
theorem ok734 : ∃ i j : ℕ, next^[i] 734 = next^[j] 1 := by
  exact ⟨2, 152, by rw [itstep, itstep, it0, nx734, nx735, o1152]⟩
theorem ok735 : ∃ i j : ℕ, next^[i] 735 = next^[j] 1 := by
  exact ⟨1, 152, by rw [itstep, it0, nx735, o1152]⟩
theorem ok736 : ∃ i j : ℕ, next^[i] 736 = next^[j] 1 := by
  exact ⟨6, 157, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx736, nx741, nx755, nx757, nx759, nx763, o1157]⟩
theorem ok737 : ∃ i j : ℕ, next^[i] 737 = next^[j] 1 := by
  exact ⟨0, 152, by rw [it0, o1152]⟩
theorem ok738 : ∃ i j : ℕ, next^[i] 738 = next^[j] 1 := by
  exact ⟨6, 156, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx738, nx745, nx747, nx749, nx753, nx761, o1156]⟩
theorem ok739 : ∃ i j : ℕ, next^[i] 739 = next^[j] 1 := by
  exact ⟨0, 153, by rw [it0, o1153]⟩
theorem ok740 : ∃ i j : ℕ, next^[i] 740 = next^[j] 1 := by
  exact ⟨6, 157, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx740, nx741, nx755, nx757, nx759, nx763, o1157]⟩
theorem ok741 : ∃ i j : ℕ, next^[i] 741 = next^[j] 1 := by
  exact ⟨5, 157, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx741, nx755, nx757, nx759, nx763, o1157]⟩
theorem ok742 : ∃ i j : ℕ, next^[i] 742 = next^[j] 1 := by
  exact ⟨3, 156, by rw [itstep, itstep, itstep, it0, nx742, nx753, nx761, o1156]⟩
theorem ok743 : ∃ i j : ℕ, next^[i] 743 = next^[j] 1 := by
  exact ⟨0, 154, by rw [it0, o1154]⟩
theorem ok744 : ∃ i j : ℕ, next^[i] 744 = next^[j] 1 := by
  exact ⟨4, 156, by rw [itstep, itstep, itstep, itstep, it0, nx744, nx749, nx753, nx761, o1156]⟩
theorem ok745 : ∃ i j : ℕ, next^[i] 745 = next^[j] 1 := by
  exact ⟨5, 156, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx745, nx747, nx749, nx753, nx761, o1156]⟩
theorem ok746 : ∃ i j : ℕ, next^[i] 746 = next^[j] 1 := by
  exact ⟨5, 156, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx746, nx747, nx749, nx753, nx761, o1156]⟩
theorem ok747 : ∃ i j : ℕ, next^[i] 747 = next^[j] 1 := by
  exact ⟨4, 156, by rw [itstep, itstep, itstep, itstep, it0, nx747, nx749, nx753, nx761, o1156]⟩
theorem ok748 : ∃ i j : ℕ, next^[i] 748 = next^[j] 1 := by
  exact ⟨5, 157, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx748, nx755, nx757, nx759, nx763, o1157]⟩
theorem ok749 : ∃ i j : ℕ, next^[i] 749 = next^[j] 1 := by
  exact ⟨3, 156, by rw [itstep, itstep, itstep, it0, nx749, nx753, nx761, o1156]⟩
theorem ok750 : ∃ i j : ℕ, next^[i] 750 = next^[j] 1 := by
  exact ⟨1, 155, by rw [itstep, it0, nx750, o1155]⟩
theorem ok751 : ∃ i j : ℕ, next^[i] 751 = next^[j] 1 := by
  exact ⟨0, 155, by rw [it0, o1155]⟩
theorem ok752 : ∃ i j : ℕ, next^[i] 752 = next^[j] 1 := by
  exact ⟨2, 157, by rw [itstep, itstep, it0, nx752, nx763, o1157]⟩
theorem ok753 : ∃ i j : ℕ, next^[i] 753 = next^[j] 1 := by
  exact ⟨2, 156, by rw [itstep, itstep, it0, nx753, nx761, o1156]⟩
theorem ok754 : ∃ i j : ℕ, next^[i] 754 = next^[j] 1 := by
  exact ⟨3, 157, by rw [itstep, itstep, itstep, it0, nx754, nx759, nx763, o1157]⟩
theorem ok755 : ∃ i j : ℕ, next^[i] 755 = next^[j] 1 := by
  exact ⟨4, 157, by rw [itstep, itstep, itstep, itstep, it0, nx755, nx757, nx759, nx763, o1157]⟩
theorem ok756 : ∃ i j : ℕ, next^[i] 756 = next^[j] 1 := by
  exact ⟨4, 157, by rw [itstep, itstep, itstep, itstep, it0, nx756, nx757, nx759, nx763, o1157]⟩
theorem ok757 : ∃ i j : ℕ, next^[i] 757 = next^[j] 1 := by
  exact ⟨3, 157, by rw [itstep, itstep, itstep, it0, nx757, nx759, nx763, o1157]⟩
theorem ok758 : ∃ i j : ℕ, next^[i] 758 = next^[j] 1 := by
  exact ⟨1, 156, by rw [itstep, it0, nx758, o1156]⟩
theorem ok759 : ∃ i j : ℕ, next^[i] 759 = next^[j] 1 := by
  exact ⟨2, 157, by rw [itstep, itstep, it0, nx759, nx763, o1157]⟩
theorem ok760 : ∃ i j : ℕ, next^[i] 760 = next^[j] 1 := by
  exact ⟨2, 156, by rw [itstep, itstep, it0, nx760, nx761, o1156]⟩
theorem ok761 : ∃ i j : ℕ, next^[i] 761 = next^[j] 1 := by
  exact ⟨1, 156, by rw [itstep, it0, nx761, o1156]⟩
theorem ok762 : ∃ i j : ℕ, next^[i] 762 = next^[j] 1 := by
  exact ⟨2, 157, by rw [itstep, itstep, it0, nx762, nx763, o1157]⟩
theorem ok763 : ∃ i j : ℕ, next^[i] 763 = next^[j] 1 := by
  exact ⟨1, 157, by rw [itstep, it0, nx763, o1157]⟩
theorem ok764 : ∃ i j : ℕ, next^[i] 764 = next^[j] 1 := by
  exact ⟨1, 156, by rw [itstep, it0, nx764, o1156]⟩
theorem ok765 : ∃ i j : ℕ, next^[i] 765 = next^[j] 1 := by
  exact ⟨0, 156, by rw [it0, o1156]⟩
theorem ok766 : ∃ i j : ℕ, next^[i] 766 = next^[j] 1 := by
  exact ⟨4, 160, by rw [itstep, itstep, itstep, itstep, it0, nx766, nx777, nx779, nx781, o1160]⟩
theorem ok767 : ∃ i j : ℕ, next^[i] 767 = next^[j] 1 := by
  exact ⟨0, 157, by rw [it0, o1157]⟩
theorem ok768 : ∃ i j : ℕ, next^[i] 768 = next^[j] 1 := by
  exact ⟨2, 161, by rw [itstep, itstep, it0, nx768, nx773, o1161]⟩
theorem ok769 : ∃ i j : ℕ, next^[i] 769 = next^[j] 1 := by
  exact ⟨4, 163, by rw [itstep, itstep, itstep, itstep, it0, nx769, nx771, nx791, nx795, o1163]⟩
theorem ok770 : ∃ i j : ℕ, next^[i] 770 = next^[j] 1 := by
  exact ⟨4, 163, by rw [itstep, itstep, itstep, itstep, it0, nx770, nx771, nx791, nx795, o1163]⟩
theorem ok771 : ∃ i j : ℕ, next^[i] 771 = next^[j] 1 := by
  exact ⟨3, 163, by rw [itstep, itstep, itstep, it0, nx771, nx791, nx795, o1163]⟩
theorem ok772 : ∃ i j : ℕ, next^[i] 772 = next^[j] 1 := by
  exact ⟨4, 163, by rw [itstep, itstep, itstep, itstep, it0, nx772, nx789, nx793, nx795, o1163]⟩
theorem ok773 : ∃ i j : ℕ, next^[i] 773 = next^[j] 1 := by
  exact ⟨1, 161, by rw [itstep, it0, nx773, o1161]⟩
theorem ok774 : ∃ i j : ℕ, next^[i] 774 = next^[j] 1 := by
  exact ⟨1, 160, by rw [itstep, it0, nx774, o1160]⟩
theorem ok775 : ∃ i j : ℕ, next^[i] 775 = next^[j] 1 := by
  exact ⟨0, 158, by rw [it0, o1158]⟩
theorem ok776 : ∃ i j : ℕ, next^[i] 776 = next^[j] 1 := by
  exact ⟨2, 160, by rw [itstep, itstep, it0, nx776, nx781, o1160]⟩
theorem ok777 : ∃ i j : ℕ, next^[i] 777 = next^[j] 1 := by
  exact ⟨3, 160, by rw [itstep, itstep, itstep, it0, nx777, nx779, nx781, o1160]⟩
theorem ok778 : ∃ i j : ℕ, next^[i] 778 = next^[j] 1 := by
  exact ⟨1, 159, by rw [itstep, it0, nx778, o1159]⟩
theorem ok779 : ∃ i j : ℕ, next^[i] 779 = next^[j] 1 := by
  exact ⟨2, 160, by rw [itstep, itstep, it0, nx779, nx781, o1160]⟩
theorem ok780 : ∃ i j : ℕ, next^[i] 780 = next^[j] 1 := by
  exact ⟨2, 160, by rw [itstep, itstep, it0, nx780, nx781, o1160]⟩
theorem ok781 : ∃ i j : ℕ, next^[i] 781 = next^[j] 1 := by
  exact ⟨1, 160, by rw [itstep, it0, nx781, o1160]⟩
theorem ok782 : ∃ i j : ℕ, next^[i] 782 = next^[j] 1 := by
  exact ⟨1, 159, by rw [itstep, it0, nx782, o1159]⟩
theorem ok783 : ∃ i j : ℕ, next^[i] 783 = next^[j] 1 := by
  exact ⟨0, 159, by rw [it0, o1159]⟩
theorem ok784 : ∃ i j : ℕ, next^[i] 784 = next^[j] 1 := by
  exact ⟨4, 163, by rw [itstep, itstep, itstep, itstep, it0, nx784, nx789, nx793, nx795, o1163]⟩
theorem ok785 : ∃ i j : ℕ, next^[i] 785 = next^[j] 1 := by
  exact ⟨0, 160, by rw [it0, o1160]⟩
theorem ok786 : ∃ i j : ℕ, next^[i] 786 = next^[j] 1 := by
  exact ⟨1, 163, by rw [itstep, it0, nx786, o1163]⟩
theorem ok787 : ∃ i j : ℕ, next^[i] 787 = next^[j] 1 := by
  exact ⟨0, 161, by rw [it0, o1161]⟩
theorem ok788 : ∃ i j : ℕ, next^[i] 788 = next^[j] 1 := by
  exact ⟨2, 163, by rw [itstep, itstep, it0, nx788, nx795, o1163]⟩
theorem ok789 : ∃ i j : ℕ, next^[i] 789 = next^[j] 1 := by
  exact ⟨3, 163, by rw [itstep, itstep, itstep, it0, nx789, nx793, nx795, o1163]⟩
theorem ok790 : ∃ i j : ℕ, next^[i] 790 = next^[j] 1 := by
  exact ⟨3, 163, by rw [itstep, itstep, itstep, it0, nx790, nx791, nx795, o1163]⟩
theorem ok791 : ∃ i j : ℕ, next^[i] 791 = next^[j] 1 := by
  exact ⟨2, 163, by rw [itstep, itstep, it0, nx791, nx795, o1163]⟩
theorem ok792 : ∃ i j : ℕ, next^[i] 792 = next^[j] 1 := by
  exact ⟨3, 163, by rw [itstep, itstep, itstep, it0, nx792, nx793, nx795, o1163]⟩
theorem ok793 : ∃ i j : ℕ, next^[i] 793 = next^[j] 1 := by
  exact ⟨2, 163, by rw [itstep, itstep, it0, nx793, nx795, o1163]⟩
theorem ok794 : ∃ i j : ℕ, next^[i] 794 = next^[j] 1 := by
  exact ⟨2, 163, by rw [itstep, itstep, it0, nx794, nx795, o1163]⟩
theorem ok795 : ∃ i j : ℕ, next^[i] 795 = next^[j] 1 := by
  exact ⟨1, 163, by rw [itstep, it0, nx795, o1163]⟩
theorem ok796 : ∃ i j : ℕ, next^[i] 796 = next^[j] 1 := by
  exact ⟨1, 162, by rw [itstep, it0, nx796, o1162]⟩
theorem ok797 : ∃ i j : ℕ, next^[i] 797 = next^[j] 1 := by
  exact ⟨0, 162, by rw [it0, o1162]⟩
theorem ok798 : ∃ i j : ℕ, next^[i] 798 = next^[j] 1 := by
  exact ⟨4, 165, by rw [itstep, itstep, itstep, itstep, it0, nx798, nx803, nx805, nx807, o1165]⟩
theorem ok799 : ∃ i j : ℕ, next^[i] 799 = next^[j] 1 := by
  exact ⟨0, 163, by rw [it0, o1163]⟩
theorem ok800 : ∃ i j : ℕ, next^[i] 800 = next^[j] 1 := by
  exact ⟨4, 168, by rw [itstep, itstep, itstep, itstep, it0, nx800, nx811, nx815, nx817, o1168]⟩
theorem ok801 : ∃ i j : ℕ, next^[i] 801 = next^[j] 1 := by
  exact ⟨0, 164, by rw [it0, o1164]⟩
theorem ok802 : ∃ i j : ℕ, next^[i] 802 = next^[j] 1 := by
  exact ⟨2, 165, by rw [itstep, itstep, it0, nx802, nx807, o1165]⟩
theorem ok803 : ∃ i j : ℕ, next^[i] 803 = next^[j] 1 := by
  exact ⟨3, 165, by rw [itstep, itstep, itstep, it0, nx803, nx805, nx807, o1165]⟩
theorem ok804 : ∃ i j : ℕ, next^[i] 804 = next^[j] 1 := by
  exact ⟨1, 165, by rw [itstep, it0, nx804, o1165]⟩
theorem ok805 : ∃ i j : ℕ, next^[i] 805 = next^[j] 1 := by
  exact ⟨2, 165, by rw [itstep, itstep, it0, nx805, nx807, o1165]⟩
theorem ok806 : ∃ i j : ℕ, next^[i] 806 = next^[j] 1 := by
  exact ⟨4, 168, by rw [itstep, itstep, itstep, itstep, it0, nx806, nx811, nx815, nx817, o1168]⟩
theorem ok807 : ∃ i j : ℕ, next^[i] 807 = next^[j] 1 := by
  exact ⟨1, 165, by rw [itstep, it0, nx807, o1165]⟩
theorem ok808 : ∃ i j : ℕ, next^[i] 808 = next^[j] 1 := by
  exact ⟨1, 167, by rw [itstep, it0, nx808, o1167]⟩
theorem ok809 : ∃ i j : ℕ, next^[i] 809 = next^[j] 1 := by
  exact ⟨0, 165, by rw [it0, o1165]⟩
theorem ok810 : ∃ i j : ℕ, next^[i] 810 = next^[j] 1 := by
  exact ⟨2, 168, by rw [itstep, itstep, it0, nx810, nx817, o1168]⟩
theorem ok811 : ∃ i j : ℕ, next^[i] 811 = next^[j] 1 := by
  exact ⟨3, 168, by rw [itstep, itstep, itstep, it0, nx811, nx815, nx817, o1168]⟩
theorem ok812 : ∃ i j : ℕ, next^[i] 812 = next^[j] 1 := by
  exact ⟨4, 168, by rw [itstep, itstep, itstep, itstep, it0, nx812, nx813, nx815, nx817, o1168]⟩
theorem ok813 : ∃ i j : ℕ, next^[i] 813 = next^[j] 1 := by
  exact ⟨3, 168, by rw [itstep, itstep, itstep, it0, nx813, nx815, nx817, o1168]⟩
theorem ok814 : ∃ i j : ℕ, next^[i] 814 = next^[j] 1 := by
  exact ⟨1, 166, by rw [itstep, it0, nx814, o1166]⟩
theorem ok815 : ∃ i j : ℕ, next^[i] 815 = next^[j] 1 := by
  exact ⟨2, 168, by rw [itstep, itstep, it0, nx815, nx817, o1168]⟩
theorem ok816 : ∃ i j : ℕ, next^[i] 816 = next^[j] 1 := by
  exact ⟨1, 169, by rw [itstep, it0, nx816, o1169]⟩
theorem ok817 : ∃ i j : ℕ, next^[i] 817 = next^[j] 1 := by
  exact ⟨1, 168, by rw [itstep, it0, nx817, o1168]⟩
theorem ok818 : ∃ i j : ℕ, next^[i] 818 = next^[j] 1 := by
  exact ⟨2, 169, by rw [itstep, itstep, it0, nx818, nx823, o1169]⟩
theorem ok819 : ∃ i j : ℕ, next^[i] 819 = next^[j] 1 := by
  exact ⟨0, 166, by rw [it0, o1166]⟩
theorem ok820 : ∃ i j : ℕ, next^[i] 820 = next^[j] 1 := by
  exact ⟨1, 169, by rw [itstep, it0, nx820, o1169]⟩
theorem ok821 : ∃ i j : ℕ, next^[i] 821 = next^[j] 1 := by
  exact ⟨0, 167, by rw [it0, o1167]⟩
theorem ok822 : ∃ i j : ℕ, next^[i] 822 = next^[j] 1 := by
  exact ⟨2, 169, by rw [itstep, itstep, it0, nx822, nx823, o1169]⟩
theorem ok823 : ∃ i j : ℕ, next^[i] 823 = next^[j] 1 := by
  exact ⟨1, 169, by rw [itstep, it0, nx823, o1169]⟩
theorem ok824 : ∃ i j : ℕ, next^[i] 824 = next^[j] 1 := by
  exact ⟨1, 168, by rw [itstep, it0, nx824, o1168]⟩
theorem ok825 : ∃ i j : ℕ, next^[i] 825 = next^[j] 1 := by
  exact ⟨0, 168, by rw [it0, o1168]⟩
theorem ok826 : ∃ i j : ℕ, next^[i] 826 = next^[j] 1 := by
  exact ⟨1, 171, by rw [itstep, it0, nx826, o1171]⟩
theorem ok827 : ∃ i j : ℕ, next^[i] 827 = next^[j] 1 := by
  exact ⟨0, 169, by rw [it0, o1169]⟩
theorem ok828 : ∃ i j : ℕ, next^[i] 828 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx828, nx847, o1170]⟩
theorem ok829 : ∃ i j : ℕ, next^[i] 829 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx829, nx845, o1170]⟩
theorem ok830 : ∃ i j : ℕ, next^[i] 830 = next^[j] 1 := by
  exact ⟨3, 170, by rw [itstep, itstep, itstep, it0, nx830, nx843, nx845, o1170]⟩
theorem ok831 : ∃ i j : ℕ, next^[i] 831 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx831, nx841, o1170]⟩
theorem ok832 : ∃ i j : ℕ, next^[i] 832 = next^[j] 1 := by
  exact ⟨4, 170, by rw [itstep, itstep, itstep, itstep, it0, nx832, nx839, nx843, nx845, o1170]⟩
theorem ok833 : ∃ i j : ℕ, next^[i] 833 = next^[j] 1 := by
  exact ⟨3, 170, by rw [itstep, itstep, itstep, it0, nx833, nx837, nx847, o1170]⟩
theorem ok834 : ∃ i j : ℕ, next^[i] 834 = next^[j] 1 := by
  exact ⟨2, 171, by rw [itstep, itstep, it0, nx834, nx835, o1171]⟩
theorem ok835 : ∃ i j : ℕ, next^[i] 835 = next^[j] 1 := by
  exact ⟨1, 171, by rw [itstep, it0, nx835, o1171]⟩
theorem ok836 : ∃ i j : ℕ, next^[i] 836 = next^[j] 1 := by
  exact ⟨1, 170, by rw [itstep, it0, nx836, o1170]⟩
theorem ok837 : ∃ i j : ℕ, next^[i] 837 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx837, nx847, o1170]⟩
theorem ok838 : ∃ i j : ℕ, next^[i] 838 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx838, nx845, o1170]⟩
theorem ok839 : ∃ i j : ℕ, next^[i] 839 = next^[j] 1 := by
  exact ⟨3, 170, by rw [itstep, itstep, itstep, it0, nx839, nx843, nx845, o1170]⟩
theorem ok840 : ∃ i j : ℕ, next^[i] 840 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx840, nx841, o1170]⟩
theorem ok841 : ∃ i j : ℕ, next^[i] 841 = next^[j] 1 := by
  exact ⟨1, 170, by rw [itstep, it0, nx841, o1170]⟩
theorem ok842 : ∃ i j : ℕ, next^[i] 842 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx842, nx847, o1170]⟩
theorem ok843 : ∃ i j : ℕ, next^[i] 843 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx843, nx845, o1170]⟩
theorem ok844 : ∃ i j : ℕ, next^[i] 844 = next^[j] 1 := by
  exact ⟨1, 171, by rw [itstep, it0, nx844, o1171]⟩
theorem ok845 : ∃ i j : ℕ, next^[i] 845 = next^[j] 1 := by
  exact ⟨1, 170, by rw [itstep, it0, nx845, o1170]⟩
theorem ok846 : ∃ i j : ℕ, next^[i] 846 = next^[j] 1 := by
  exact ⟨2, 170, by rw [itstep, itstep, it0, nx846, nx847, o1170]⟩
theorem ok847 : ∃ i j : ℕ, next^[i] 847 = next^[j] 1 := by
  exact ⟨1, 170, by rw [itstep, it0, nx847, o1170]⟩
theorem ok848 : ∃ i j : ℕ, next^[i] 848 = next^[j] 1 := by
  exact ⟨3, 175, by rw [itstep, itstep, itstep, it0, nx848, nx853, nx873, o1175]⟩
theorem ok849 : ∃ i j : ℕ, next^[i] 849 = next^[j] 1 := by
  exact ⟨0, 170, by rw [it0, o1170]⟩
theorem ok850 : ∃ i j : ℕ, next^[i] 850 = next^[j] 1 := by
  exact ⟨1, 171, by rw [itstep, it0, nx850, o1171]⟩
theorem ok851 : ∃ i j : ℕ, next^[i] 851 = next^[j] 1 := by
  exact ⟨0, 171, by rw [it0, o1171]⟩
theorem ok852 : ∃ i j : ℕ, next^[i] 852 = next^[j] 1 := by
  exact ⟨3, 175, by rw [itstep, itstep, itstep, it0, nx852, nx853, nx873, o1175]⟩
theorem ok853 : ∃ i j : ℕ, next^[i] 853 = next^[j] 1 := by
  exact ⟨2, 175, by rw [itstep, itstep, it0, nx853, nx873, o1175]⟩
theorem ok854 : ∃ i j : ℕ, next^[i] 854 = next^[j] 1 := by
  exact ⟨1, 174, by rw [itstep, it0, nx854, o1174]⟩
theorem ok855 : ∃ i j : ℕ, next^[i] 855 = next^[j] 1 := by
  exact ⟨0, 172, by rw [it0, o1172]⟩
theorem ok856 : ∃ i j : ℕ, next^[i] 856 = next^[j] 1 := by
  exact ⟨2, 175, by rw [itstep, itstep, it0, nx856, nx867, o1175]⟩
theorem ok857 : ∃ i j : ℕ, next^[i] 857 = next^[j] 1 := by
  exact ⟨5, 179, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx857, nx865, nx879, nx889, nx893, o1179]⟩
theorem ok858 : ∃ i j : ℕ, next^[i] 858 = next^[j] 1 := by
  exact ⟨6, 179, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx858, nx863, nx865, nx879, nx889, nx893, o1179]⟩
theorem ok859 : ∃ i j : ℕ, next^[i] 859 = next^[j] 1 := by
  exact ⟨2, 173, by rw [itstep, itstep, it0, nx859, nx861, o1173]⟩
theorem ok860 : ∃ i j : ℕ, next^[i] 860 = next^[j] 1 := by
  exact ⟨1, 174, by rw [itstep, it0, nx860, o1174]⟩
theorem ok861 : ∃ i j : ℕ, next^[i] 861 = next^[j] 1 := by
  exact ⟨1, 173, by rw [itstep, it0, nx861, o1173]⟩
theorem ok862 : ∃ i j : ℕ, next^[i] 862 = next^[j] 1 := by
  exact ⟨2, 175, by rw [itstep, itstep, it0, nx862, nx867, o1175]⟩
theorem ok863 : ∃ i j : ℕ, next^[i] 863 = next^[j] 1 := by
  exact ⟨5, 179, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx863, nx865, nx879, nx889, nx893, o1179]⟩
theorem ok864 : ∃ i j : ℕ, next^[i] 864 = next^[j] 1 := by
  exact ⟨5, 179, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx864, nx865, nx879, nx889, nx893, o1179]⟩
theorem ok865 : ∃ i j : ℕ, next^[i] 865 = next^[j] 1 := by
  exact ⟨4, 179, by rw [itstep, itstep, itstep, itstep, it0, nx865, nx879, nx889, nx893, o1179]⟩
theorem ok866 : ∃ i j : ℕ, next^[i] 866 = next^[j] 1 := by
  exact ⟨5, 179, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx866, nx877, nx879, nx889, nx893, o1179]⟩
theorem ok867 : ∃ i j : ℕ, next^[i] 867 = next^[j] 1 := by
  exact ⟨1, 175, by rw [itstep, it0, nx867, o1175]⟩
theorem ok868 : ∃ i j : ℕ, next^[i] 868 = next^[j] 1 := by
  exact ⟨2, 175, by rw [itstep, itstep, it0, nx868, nx873, o1175]⟩
theorem ok869 : ∃ i j : ℕ, next^[i] 869 = next^[j] 1 := by
  exact ⟨0, 173, by rw [it0, o1173]⟩
theorem ok870 : ∃ i j : ℕ, next^[i] 870 = next^[j] 1 := by
  exact ⟨5, 179, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx870, nx877, nx879, nx889, nx893, o1179]⟩
theorem ok871 : ∃ i j : ℕ, next^[i] 871 = next^[j] 1 := by
  exact ⟨0, 174, by rw [it0, o1174]⟩
theorem ok872 : ∃ i j : ℕ, next^[i] 872 = next^[j] 1 := by
  exact ⟨2, 175, by rw [itstep, itstep, it0, nx872, nx873, o1175]⟩
theorem ok873 : ∃ i j : ℕ, next^[i] 873 = next^[j] 1 := by
  exact ⟨1, 175, by rw [itstep, it0, nx873, o1175]⟩
theorem ok874 : ∃ i j : ℕ, next^[i] 874 = next^[j] 1 := by
  exact ⟨5, 179, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx874, nx885, nx887, nx889, nx893, o1179]⟩
theorem ok875 : ∃ i j : ℕ, next^[i] 875 = next^[j] 1 := by
  exact ⟨0, 175, by rw [it0, o1175]⟩
theorem ok876 : ∃ i j : ℕ, next^[i] 876 = next^[j] 1 := by
  exact ⟨6, 179, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx876, nx881, nx885, nx887, nx889, nx893, o1179]⟩
theorem ok877 : ∃ i j : ℕ, next^[i] 877 = next^[j] 1 := by
  exact ⟨4, 179, by rw [itstep, itstep, itstep, itstep, it0, nx877, nx879, nx889, nx893, o1179]⟩
theorem ok878 : ∃ i j : ℕ, next^[i] 878 = next^[j] 1 := by
  exact ⟨1, 177, by rw [itstep, it0, nx878, o1177]⟩
theorem ok879 : ∃ i j : ℕ, next^[i] 879 = next^[j] 1 := by
  exact ⟨3, 179, by rw [itstep, itstep, itstep, it0, nx879, nx889, nx893, o1179]⟩
theorem ok880 : ∃ i j : ℕ, next^[i] 880 = next^[j] 1 := by
  exact ⟨4, 179, by rw [itstep, itstep, itstep, itstep, it0, nx880, nx887, nx889, nx893, o1179]⟩
theorem ok881 : ∃ i j : ℕ, next^[i] 881 = next^[j] 1 := by
  exact ⟨5, 179, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx881, nx885, nx887, nx889, nx893, o1179]⟩
theorem ok882 : ∃ i j : ℕ, next^[i] 882 = next^[j] 1 := by
  exact ⟨1, 176, by rw [itstep, it0, nx882, o1176]⟩
theorem ok883 : ∃ i j : ℕ, next^[i] 883 = next^[j] 1 := by
  exact ⟨0, 176, by rw [it0, o1176]⟩
theorem ok884 : ∃ i j : ℕ, next^[i] 884 = next^[j] 1 := by
  exact ⟨3, 179, by rw [itstep, itstep, itstep, it0, nx884, nx889, nx893, o1179]⟩
theorem ok885 : ∃ i j : ℕ, next^[i] 885 = next^[j] 1 := by
  exact ⟨4, 179, by rw [itstep, itstep, itstep, itstep, it0, nx885, nx887, nx889, nx893, o1179]⟩
theorem ok886 : ∃ i j : ℕ, next^[i] 886 = next^[j] 1 := by
  exact ⟨4, 179, by rw [itstep, itstep, itstep, itstep, it0, nx886, nx887, nx889, nx893, o1179]⟩
theorem ok887 : ∃ i j : ℕ, next^[i] 887 = next^[j] 1 := by
  exact ⟨3, 179, by rw [itstep, itstep, itstep, it0, nx887, nx889, nx893, o1179]⟩
theorem ok888 : ∃ i j : ℕ, next^[i] 888 = next^[j] 1 := by
  exact ⟨1, 178, by rw [itstep, it0, nx888, o1178]⟩
theorem ok889 : ∃ i j : ℕ, next^[i] 889 = next^[j] 1 := by
  exact ⟨2, 179, by rw [itstep, itstep, it0, nx889, nx893, o1179]⟩
theorem ok890 : ∃ i j : ℕ, next^[i] 890 = next^[j] 1 := by
  exact ⟨1, 177, by rw [itstep, it0, nx890, o1177]⟩
theorem ok891 : ∃ i j : ℕ, next^[i] 891 = next^[j] 1 := by
  exact ⟨0, 177, by rw [it0, o1177]⟩
theorem ok892 : ∃ i j : ℕ, next^[i] 892 = next^[j] 1 := by
  exact ⟨2, 179, by rw [itstep, itstep, it0, nx892, nx893, o1179]⟩
theorem ok893 : ∃ i j : ℕ, next^[i] 893 = next^[j] 1 := by
  exact ⟨1, 179, by rw [itstep, it0, nx893, o1179]⟩
theorem ok894 : ∃ i j : ℕ, next^[i] 894 = next^[j] 1 := by
  exact ⟨1, 178, by rw [itstep, it0, nx894, o1178]⟩
theorem ok895 : ∃ i j : ℕ, next^[i] 895 = next^[j] 1 := by
  exact ⟨0, 178, by rw [it0, o1178]⟩
theorem ok896 : ∃ i j : ℕ, next^[i] 896 = next^[j] 1 := by
  exact ⟨1, 179, by rw [itstep, it0, nx896, o1179]⟩
theorem ok897 : ∃ i j : ℕ, next^[i] 897 = next^[j] 1 := by
  exact ⟨0, 179, by rw [it0, o1179]⟩
theorem ok898 : ∃ i j : ℕ, next^[i] 898 = next^[j] 1 := by
  exact ⟨2, 182, by rw [itstep, itstep, it0, nx898, nx903, o1182]⟩
theorem ok899 : ∃ i j : ℕ, next^[i] 899 = next^[j] 1 := by
  exact ⟨0, 180, by rw [it0, o1180]⟩
theorem ok900 : ∃ i j : ℕ, next^[i] 900 = next^[j] 1 := by
  exact ⟨3, 185, by rw [itstep, itstep, itstep, it0, nx900, nx907, nx915, o1185]⟩
theorem ok901 : ∃ i j : ℕ, next^[i] 901 = next^[j] 1 := by
  exact ⟨0, 181, by rw [it0, o1181]⟩
theorem ok902 : ∃ i j : ℕ, next^[i] 902 = next^[j] 1 := by
  exact ⟨2, 182, by rw [itstep, itstep, it0, nx902, nx903, o1182]⟩
theorem ok903 : ∃ i j : ℕ, next^[i] 903 = next^[j] 1 := by
  exact ⟨1, 182, by rw [itstep, it0, nx903, o1182]⟩
theorem ok904 : ∃ i j : ℕ, next^[i] 904 = next^[j] 1 := by
  exact ⟨1, 182, by rw [itstep, it0, nx904, o1182]⟩
theorem ok905 : ∃ i j : ℕ, next^[i] 905 = next^[j] 1 := by
  exact ⟨0, 182, by rw [it0, o1182]⟩
theorem ok906 : ∃ i j : ℕ, next^[i] 906 = next^[j] 1 := by
  exact ⟨3, 185, by rw [itstep, itstep, itstep, it0, nx906, nx907, nx915, o1185]⟩
theorem ok907 : ∃ i j : ℕ, next^[i] 907 = next^[j] 1 := by
  exact ⟨2, 185, by rw [itstep, itstep, it0, nx907, nx915, o1185]⟩
theorem ok908 : ∃ i j : ℕ, next^[i] 908 = next^[j] 1 := by
  exact ⟨3, 185, by rw [itstep, itstep, itstep, it0, nx908, nx913, nx915, o1185]⟩
theorem ok909 : ∃ i j : ℕ, next^[i] 909 = next^[j] 1 := by
  exact ⟨0, 183, by rw [it0, o1183]⟩
theorem ok910 : ∃ i j : ℕ, next^[i] 910 = next^[j] 1 := by
  exact ⟨1, 184, by rw [itstep, it0, nx910, o1184]⟩
theorem ok911 : ∃ i j : ℕ, next^[i] 911 = next^[j] 1 := by
  exact ⟨0, 184, by rw [it0, o1184]⟩
theorem ok912 : ∃ i j : ℕ, next^[i] 912 = next^[j] 1 := by
  exact ⟨2, 185, by rw [itstep, itstep, it0, nx912, nx917, o1185]⟩
theorem ok913 : ∃ i j : ℕ, next^[i] 913 = next^[j] 1 := by
  exact ⟨2, 185, by rw [itstep, itstep, it0, nx913, nx915, o1185]⟩
theorem ok914 : ∃ i j : ℕ, next^[i] 914 = next^[j] 1 := by
  exact ⟨4, 188, by rw [itstep, itstep, itstep, itstep, it0, nx914, nx921, nx925, nx927, o1188]⟩
theorem ok915 : ∃ i j : ℕ, next^[i] 915 = next^[j] 1 := by
  exact ⟨1, 185, by rw [itstep, it0, nx915, o1185]⟩
theorem ok916 : ∃ i j : ℕ, next^[i] 916 = next^[j] 1 := by
  exact ⟨2, 185, by rw [itstep, itstep, it0, nx916, nx917, o1185]⟩
theorem ok917 : ∃ i j : ℕ, next^[i] 917 = next^[j] 1 := by
  exact ⟨1, 185, by rw [itstep, it0, nx917, o1185]⟩
theorem ok918 : ∃ i j : ℕ, next^[i] 918 = next^[j] 1 := by
  exact ⟨1, 187, by rw [itstep, it0, nx918, o1187]⟩
theorem ok919 : ∃ i j : ℕ, next^[i] 919 = next^[j] 1 := by
  exact ⟨0, 185, by rw [it0, o1185]⟩
theorem ok920 : ∃ i j : ℕ, next^[i] 920 = next^[j] 1 := by
  exact ⟨2, 188, by rw [itstep, itstep, it0, nx920, nx927, o1188]⟩
theorem ok921 : ∃ i j : ℕ, next^[i] 921 = next^[j] 1 := by
  exact ⟨3, 188, by rw [itstep, itstep, itstep, it0, nx921, nx925, nx927, o1188]⟩
theorem ok922 : ∃ i j : ℕ, next^[i] 922 = next^[j] 1 := by
  exact ⟨2, 187, by rw [itstep, itstep, it0, nx922, nx923, o1187]⟩
theorem ok923 : ∃ i j : ℕ, next^[i] 923 = next^[j] 1 := by
  exact ⟨1, 187, by rw [itstep, it0, nx923, o1187]⟩
theorem ok924 : ∃ i j : ℕ, next^[i] 924 = next^[j] 1 := by
  exact ⟨1, 186, by rw [itstep, it0, nx924, o1186]⟩
theorem ok925 : ∃ i j : ℕ, next^[i] 925 = next^[j] 1 := by
  exact ⟨2, 188, by rw [itstep, itstep, it0, nx925, nx927, o1188]⟩
theorem ok926 : ∃ i j : ℕ, next^[i] 926 = next^[j] 1 := by
  exact ⟨4, 189, by rw [itstep, itstep, itstep, itstep, it0, nx926, nx937, nx945, nx947, o1189]⟩
theorem ok927 : ∃ i j : ℕ, next^[i] 927 = next^[j] 1 := by
  exact ⟨1, 188, by rw [itstep, it0, nx927, o1188]⟩
theorem ok928 : ∃ i j : ℕ, next^[i] 928 = next^[j] 1 := by
  exact ⟨2, 188, by rw [itstep, itstep, it0, nx928, nx933, o1188]⟩
theorem ok929 : ∃ i j : ℕ, next^[i] 929 = next^[j] 1 := by
  exact ⟨0, 186, by rw [it0, o1186]⟩
theorem ok930 : ∃ i j : ℕ, next^[i] 930 = next^[j] 1 := by
  exact ⟨1, 187, by rw [itstep, it0, nx930, o1187]⟩
theorem ok931 : ∃ i j : ℕ, next^[i] 931 = next^[j] 1 := by
  exact ⟨0, 187, by rw [it0, o1187]⟩
theorem ok932 : ∃ i j : ℕ, next^[i] 932 = next^[j] 1 := by
  exact ⟨2, 188, by rw [itstep, itstep, it0, nx932, nx933, o1188]⟩
theorem ok933 : ∃ i j : ℕ, next^[i] 933 = next^[j] 1 := by
  exact ⟨1, 188, by rw [itstep, it0, nx933, o1188]⟩
theorem ok934 : ∃ i j : ℕ, next^[i] 934 = next^[j] 1 := by
  exact ⟨1, 188, by rw [itstep, it0, nx934, o1188]⟩
theorem ok935 : ∃ i j : ℕ, next^[i] 935 = next^[j] 1 := by
  exact ⟨0, 188, by rw [it0, o1188]⟩
theorem ok936 : ∃ i j : ℕ, next^[i] 936 = next^[j] 1 := by
  exact ⟨2, 189, by rw [itstep, itstep, it0, nx936, nx947, o1189]⟩
theorem ok937 : ∃ i j : ℕ, next^[i] 937 = next^[j] 1 := by
  exact ⟨3, 189, by rw [itstep, itstep, itstep, it0, nx937, nx945, nx947, o1189]⟩
theorem ok938 : ∃ i j : ℕ, next^[i] 938 = next^[j] 1 := by
  exact ⟨3, 189, by rw [itstep, itstep, itstep, it0, nx938, nx943, nx947, o1189]⟩
theorem ok939 : ∃ i j : ℕ, next^[i] 939 = next^[j] 1 := by
  exact ⟨3, 191, by rw [itstep, itstep, itstep, it0, nx939, nx941, nx951, o1191]⟩
theorem ok940 : ∃ i j : ℕ, next^[i] 940 = next^[j] 1 := by
  exact ⟨1, 190, by rw [itstep, it0, nx940, o1190]⟩
theorem ok941 : ∃ i j : ℕ, next^[i] 941 = next^[j] 1 := by
  exact ⟨2, 191, by rw [itstep, itstep, it0, nx941, nx951, o1191]⟩
theorem ok942 : ∃ i j : ℕ, next^[i] 942 = next^[j] 1 := by
  exact ⟨1, 189, by rw [itstep, it0, nx942, o1189]⟩
theorem ok943 : ∃ i j : ℕ, next^[i] 943 = next^[j] 1 := by
  exact ⟨2, 189, by rw [itstep, itstep, it0, nx943, nx947, o1189]⟩
theorem ok944 : ∃ i j : ℕ, next^[i] 944 = next^[j] 1 := by
  exact ⟨3, 189, by rw [itstep, itstep, itstep, it0, nx944, nx945, nx947, o1189]⟩
theorem ok945 : ∃ i j : ℕ, next^[i] 945 = next^[j] 1 := by
  exact ⟨2, 189, by rw [itstep, itstep, it0, nx945, nx947, o1189]⟩
theorem ok946 : ∃ i j : ℕ, next^[i] 946 = next^[j] 1 := by
  exact ⟨2, 191, by rw [itstep, itstep, it0, nx946, nx951, o1191]⟩
theorem ok947 : ∃ i j : ℕ, next^[i] 947 = next^[j] 1 := by
  exact ⟨1, 189, by rw [itstep, it0, nx947, o1189]⟩
theorem ok948 : ∃ i j : ℕ, next^[i] 948 = next^[j] 1 := by
  exact ⟨1, 191, by rw [itstep, it0, nx948, o1191]⟩
theorem ok949 : ∃ i j : ℕ, next^[i] 949 = next^[j] 1 := by
  exact ⟨0, 189, by rw [it0, o1189]⟩
theorem ok950 : ∃ i j : ℕ, next^[i] 950 = next^[j] 1 := by
  exact ⟨2, 191, by rw [itstep, itstep, it0, nx950, nx951, o1191]⟩
theorem ok951 : ∃ i j : ℕ, next^[i] 951 = next^[j] 1 := by
  exact ⟨1, 191, by rw [itstep, it0, nx951, o1191]⟩
theorem ok952 : ∃ i j : ℕ, next^[i] 952 = next^[j] 1 := by
  exact ⟨1, 190, by rw [itstep, it0, nx952, o1190]⟩
theorem ok953 : ∃ i j : ℕ, next^[i] 953 = next^[j] 1 := by
  exact ⟨0, 190, by rw [it0, o1190]⟩
theorem ok954 : ∃ i j : ℕ, next^[i] 954 = next^[j] 1 := by
  exact ⟨1, 193, by rw [itstep, it0, nx954, o1193]⟩
theorem ok955 : ∃ i j : ℕ, next^[i] 955 = next^[j] 1 := by
  exact ⟨0, 191, by rw [it0, o1191]⟩
theorem ok956 : ∃ i j : ℕ, next^[i] 956 = next^[j] 1 := by
  exact ⟨2, 192, by rw [itstep, itstep, it0, nx956, nx967, o1192]⟩
theorem ok957 : ∃ i j : ℕ, next^[i] 957 = next^[j] 1 := by
  exact ⟨3, 192, by rw [itstep, itstep, itstep, it0, nx957, nx965, nx967, o1192]⟩
theorem ok958 : ∃ i j : ℕ, next^[i] 958 = next^[j] 1 := by
  exact ⟨2, 193, by rw [itstep, itstep, it0, nx958, nx963, o1193]⟩
theorem ok959 : ∃ i j : ℕ, next^[i] 959 = next^[j] 1 := by
  exact ⟨4, 192, by rw [itstep, itstep, itstep, itstep, it0, nx959, nx961, nx965, nx967, o1192]⟩
theorem ok960 : ∃ i j : ℕ, next^[i] 960 = next^[j] 1 := by
  exact ⟨2, 192, by rw [itstep, itstep, it0, nx960, nx967, o1192]⟩
theorem ok961 : ∃ i j : ℕ, next^[i] 961 = next^[j] 1 := by
  exact ⟨3, 192, by rw [itstep, itstep, itstep, it0, nx961, nx965, nx967, o1192]⟩
theorem ok962 : ∃ i j : ℕ, next^[i] 962 = next^[j] 1 := by
  exact ⟨2, 193, by rw [itstep, itstep, it0, nx962, nx963, o1193]⟩
theorem ok963 : ∃ i j : ℕ, next^[i] 963 = next^[j] 1 := by
  exact ⟨1, 193, by rw [itstep, it0, nx963, o1193]⟩
theorem ok964 : ∃ i j : ℕ, next^[i] 964 = next^[j] 1 := by
  exact ⟨1, 192, by rw [itstep, it0, nx964, o1192]⟩
theorem ok965 : ∃ i j : ℕ, next^[i] 965 = next^[j] 1 := by
  exact ⟨2, 192, by rw [itstep, itstep, it0, nx965, nx967, o1192]⟩
theorem ok966 : ∃ i j : ℕ, next^[i] 966 = next^[j] 1 := by
  exact ⟨1, 193, by rw [itstep, it0, nx966, o1193]⟩
theorem ok967 : ∃ i j : ℕ, next^[i] 967 = next^[j] 1 := by
  exact ⟨1, 192, by rw [itstep, it0, nx967, o1192]⟩
theorem ok968 : ∃ i j : ℕ, next^[i] 968 = next^[j] 1 := by
  exact ⟨3, 199, by rw [itstep, itstep, itstep, it0, nx968, nx973, nx981, o1199]⟩
theorem ok969 : ∃ i j : ℕ, next^[i] 969 = next^[j] 1 := by
  exact ⟨0, 192, by rw [it0, o1192]⟩
theorem ok970 : ∃ i j : ℕ, next^[i] 970 = next^[j] 1 := by
  exact ⟨1, 195, by rw [itstep, it0, nx970, o1195]⟩
theorem ok971 : ∃ i j : ℕ, next^[i] 971 = next^[j] 1 := by
  exact ⟨0, 193, by rw [it0, o1193]⟩
theorem ok972 : ∃ i j : ℕ, next^[i] 972 = next^[j] 1 := by
  exact ⟨3, 199, by rw [itstep, itstep, itstep, it0, nx972, nx973, nx981, o1199]⟩
theorem ok973 : ∃ i j : ℕ, next^[i] 973 = next^[j] 1 := by
  exact ⟨2, 199, by rw [itstep, itstep, it0, nx973, nx981, o1199]⟩
theorem ok974 : ∃ i j : ℕ, next^[i] 974 = next^[j] 1 := by
  exact ⟨3, 199, by rw [itstep, itstep, itstep, it0, nx974, nx979, nx981, o1199]⟩
theorem ok975 : ∃ i j : ℕ, next^[i] 975 = next^[j] 1 := by
  exact ⟨0, 194, by rw [it0, o1194]⟩
theorem ok976 : ∃ i j : ℕ, next^[i] 976 = next^[j] 1 := by
  exact ⟨1, 197, by rw [itstep, it0, nx976, o1197]⟩
theorem ok977 : ∃ i j : ℕ, next^[i] 977 = next^[j] 1 := by
  exact ⟨0, 195, by rw [it0, o1195]⟩
theorem ok978 : ∃ i j : ℕ, next^[i] 978 = next^[j] 1 := by
  exact ⟨2, 197, by rw [itstep, itstep, it0, nx978, nx983, o1197]⟩
theorem ok979 : ∃ i j : ℕ, next^[i] 979 = next^[j] 1 := by
  exact ⟨2, 199, by rw [itstep, itstep, it0, nx979, nx981, o1199]⟩
theorem ok980 : ∃ i j : ℕ, next^[i] 980 = next^[j] 1 := by
  exact ⟨12, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx980, nx993, nx1013, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok981 : ∃ i j : ℕ, next^[i] 981 = next^[j] 1 := by
  exact ⟨1, 199, by rw [itstep, it0, nx981, o1199]⟩
theorem ok982 : ∃ i j : ℕ, next^[i] 982 = next^[j] 1 := by
  exact ⟨1, 198, by rw [itstep, it0, nx982, o1198]⟩
theorem ok983 : ∃ i j : ℕ, next^[i] 983 = next^[j] 1 := by
  exact ⟨1, 197, by rw [itstep, it0, nx983, o1197]⟩
theorem ok984 : ∃ i j : ℕ, next^[i] 984 = next^[j] 1 := by
  exact ⟨1, 196, by rw [itstep, it0, nx984, o1196]⟩
theorem ok985 : ∃ i j : ℕ, next^[i] 985 = next^[j] 1 := by
  exact ⟨0, 196, by rw [it0, o1196]⟩
theorem ok986 : ∃ i j : ℕ, next^[i] 986 = next^[j] 1 := by
  exact ⟨1, 199, by rw [itstep, it0, nx986, o1199]⟩
theorem ok987 : ∃ i j : ℕ, next^[i] 987 = next^[j] 1 := by
  exact ⟨0, 197, by rw [it0, o1197]⟩
theorem ok988 : ∃ i j : ℕ, next^[i] 988 = next^[j] 1 := by
  exact ⟨12, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx988, nx993, nx1013, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok989 : ∃ i j : ℕ, next^[i] 989 = next^[j] 1 := by
  exact ⟨0, 198, by rw [it0, o1198]⟩
theorem ok990 : ∃ i j : ℕ, next^[i] 990 = next^[j] 1 := by
  exact ⟨1, 199, by rw [itstep, it0, nx990, o1199]⟩
theorem ok991 : ∃ i j : ℕ, next^[i] 991 = next^[j] 1 := by
  exact ⟨0, 199, by rw [it0, o1199]⟩
theorem ok992 : ∃ i j : ℕ, next^[i] 992 = next^[j] 1 := by
  exact ⟨10, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx992, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok993 : ∃ i j : ℕ, next^[i] 993 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx993, nx1013, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok994 : ∃ i j : ℕ, next^[i] 994 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx994, nx1011, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok995 : ∃ i j : ℕ, next^[i] 995 = next^[j] 1 := by
  exact ⟨10, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx995, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok996 : ∃ i j : ℕ, next^[i] 996 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx996, nx1007, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok997 : ∃ i j : ℕ, next^[i] 997 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx997, nx1005, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok998 : ∃ i j : ℕ, next^[i] 998 = next^[j] 1 := by
  exact ⟨12, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx998, nx1003, nx1005, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok999 : ∃ i j : ℕ, next^[i] 999 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx999, nx1001, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1000 : ∃ i j : ℕ, next^[i] 1000 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1000, nx1001, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1001 : ∃ i j : ℕ, next^[i] 1001 = next^[j] 1 := by
  exact ⟨10, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1001, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1002 : ∃ i j : ℕ, next^[i] 1002 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1002, nx1007, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1003 : ∃ i j : ℕ, next^[i] 1003 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1003, nx1005, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1004 : ∃ i j : ℕ, next^[i] 1004 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1004, nx1011, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1005 : ∃ i j : ℕ, next^[i] 1005 = next^[j] 1 := by
  exact ⟨10, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1005, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1006 : ∃ i j : ℕ, next^[i] 1006 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1006, nx1007, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1007 : ∃ i j : ℕ, next^[i] 1007 = next^[j] 1 := by
  exact ⟨10, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1007, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1008 : ∃ i j : ℕ, next^[i] 1008 = next^[j] 1 := by
  exact ⟨3, 202, by rw [itstep, itstep, itstep, it0, nx1008, nx1021, nx1025, o1202]⟩
theorem ok1009 : ∃ i j : ℕ, next^[i] 1009 = next^[j] 1 := by
  exact ⟨9, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1009, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1010 : ∃ i j : ℕ, next^[i] 1010 = next^[j] 1 := by
  exact ⟨1, 200, by rw [itstep, it0, nx1010, o1200]⟩
theorem ok1011 : ∃ i j : ℕ, next^[i] 1011 = next^[j] 1 := by
  exact ⟨10, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1011, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1012 : ∃ i j : ℕ, next^[i] 1012 = next^[j] 1 := by
  exact ⟨11, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1012, nx1013, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1013 : ∃ i j : ℕ, next^[i] 1013 = next^[j] 1 := by
  exact ⟨10, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1013, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1014 : ∃ i j : ℕ, next^[i] 1014 = next^[j] 1 := by
  exact ⟨3, 202, by rw [itstep, itstep, itstep, it0, nx1014, nx1021, nx1025, o1202]⟩
theorem ok1015 : ∃ i j : ℕ, next^[i] 1015 = next^[j] 1 := by
  exact ⟨9, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1015, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1016 : ∃ i j : ℕ, next^[i] 1016 = next^[j] 1 := by
  exact ⟨1, 200, by rw [itstep, it0, nx1016, o1200]⟩
theorem ok1017 : ∃ i j : ℕ, next^[i] 1017 = next^[j] 1 := by
  exact ⟨0, 200, by rw [it0, o1200]⟩
theorem ok1018 : ∃ i j : ℕ, next^[i] 1018 = next^[j] 1 := by
  exact ⟨2, 202, by rw [itstep, itstep, it0, nx1018, nx1025, o1202]⟩
theorem ok1019 : ∃ i j : ℕ, next^[i] 1019 = next^[j] 1 := by
  exact ⟨8, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1019, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1020 : ∃ i j : ℕ, next^[i] 1020 = next^[j] 1 := by
  exact ⟨3, 202, by rw [itstep, itstep, itstep, it0, nx1020, nx1021, nx1025, o1202]⟩
theorem ok1021 : ∃ i j : ℕ, next^[i] 1021 = next^[j] 1 := by
  exact ⟨2, 202, by rw [itstep, itstep, it0, nx1021, nx1025, o1202]⟩
theorem ok1022 : ∃ i j : ℕ, next^[i] 1022 = next^[j] 1 := by
  exact ⟨8, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1022, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1023 : ∃ i j : ℕ, next^[i] 1023 = next^[j] 1 := by
  exact ⟨7, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1023, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1024 : ∃ i j : ℕ, next^[i] 1024 = next^[j] 1 := by
  exact ⟨1, 203, by rw [itstep, it0, nx1024, o1203]⟩
theorem ok1025 : ∃ i j : ℕ, next^[i] 1025 = next^[j] 1 := by
  exact ⟨1, 202, by rw [itstep, it0, nx1025, o1202]⟩
theorem ok1026 : ∃ i j : ℕ, next^[i] 1026 = next^[j] 1 := by
  exact ⟨1, 201, by rw [itstep, it0, nx1026, o1201]⟩
theorem ok1027 : ∃ i j : ℕ, next^[i] 1027 = next^[j] 1 := by
  exact ⟨0, 201, by rw [it0, o1201]⟩
theorem ok1028 : ∃ i j : ℕ, next^[i] 1028 = next^[j] 1 := by
  exact ⟨7, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1028, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1029 : ∃ i j : ℕ, next^[i] 1029 = next^[j] 1 := by
  exact ⟨0, 202, by rw [it0, o1202]⟩
theorem ok1030 : ∃ i j : ℕ, next^[i] 1030 = next^[j] 1 := by
  exact ⟨4, 207, by rw [itstep, itstep, itstep, itstep, it0, nx1030, nx1049, nx1065, nx1073, o1207]⟩
theorem ok1031 : ∃ i j : ℕ, next^[i] 1031 = next^[j] 1 := by
  exact ⟨0, 203, by rw [it0, o1203]⟩
theorem ok1032 : ∃ i j : ℕ, next^[i] 1032 = next^[j] 1 := by
  exact ⟨2, 204, by rw [itstep, itstep, it0, nx1032, nx1045, o1204]⟩
theorem ok1033 : ∃ i j : ℕ, next^[i] 1033 = next^[j] 1 := by
  exact ⟨6, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1033, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1034 : ∃ i j : ℕ, next^[i] 1034 = next^[j] 1 := by
  exact ⟨5, 205, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1034, nx1041, nx1055, nx1057, nx1067, o1205]⟩
theorem ok1035 : ∃ i j : ℕ, next^[i] 1035 = next^[j] 1 := by
  exact ⟨6, 205, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1035, nx1039, nx1041, nx1055, nx1057, nx1067, o1205]⟩
theorem ok1036 : ∃ i j : ℕ, next^[i] 1036 = next^[j] 1 := by
  exact ⟨3, 204, by rw [itstep, itstep, itstep, it0, nx1036, nx1037, nx1045, o1204]⟩
theorem ok1037 : ∃ i j : ℕ, next^[i] 1037 = next^[j] 1 := by
  exact ⟨2, 204, by rw [itstep, itstep, it0, nx1037, nx1045, o1204]⟩
theorem ok1038 : ∃ i j : ℕ, next^[i] 1038 = next^[j] 1 := by
  exact ⟨6, 207, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1038, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1039 : ∃ i j : ℕ, next^[i] 1039 = next^[j] 1 := by
  exact ⟨5, 205, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1039, nx1041, nx1055, nx1057, nx1067, o1205]⟩
theorem ok1040 : ∃ i j : ℕ, next^[i] 1040 = next^[j] 1 := by
  exact ⟨5, 205, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1040, nx1041, nx1055, nx1057, nx1067, o1205]⟩
theorem ok1041 : ∃ i j : ℕ, next^[i] 1041 = next^[j] 1 := by
  exact ⟨4, 205, by rw [itstep, itstep, itstep, itstep, it0, nx1041, nx1055, nx1057, nx1067, o1205]⟩
theorem ok1042 : ∃ i j : ℕ, next^[i] 1042 = next^[j] 1 := by
  exact ⟨4, 205, by rw [itstep, itstep, itstep, itstep, it0, nx1042, nx1053, nx1057, nx1067, o1205]⟩
theorem ok1043 : ∃ i j : ℕ, next^[i] 1043 = next^[j] 1 := by
  exact ⟨5, 207, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1043, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1044 : ∃ i j : ℕ, next^[i] 1044 = next^[j] 1 := by
  exact ⟨4, 207, by rw [itstep, itstep, itstep, itstep, it0, nx1044, nx1049, nx1065, nx1073, o1207]⟩
theorem ok1045 : ∃ i j : ℕ, next^[i] 1045 = next^[j] 1 := by
  exact ⟨1, 204, by rw [itstep, it0, nx1045, o1204]⟩
theorem ok1046 : ∃ i j : ℕ, next^[i] 1046 = next^[j] 1 := by
  exact ⟨1, 206, by rw [itstep, it0, nx1046, o1206]⟩
theorem ok1047 : ∃ i j : ℕ, next^[i] 1047 = next^[j] 1 := by
  exact ⟨0, 204, by rw [it0, o1204]⟩
theorem ok1048 : ∃ i j : ℕ, next^[i] 1048 = next^[j] 1 := by
  exact ⟨2, 205, by rw [itstep, itstep, it0, nx1048, nx1067, o1205]⟩
theorem ok1049 : ∃ i j : ℕ, next^[i] 1049 = next^[j] 1 := by
  exact ⟨3, 207, by rw [itstep, itstep, itstep, it0, nx1049, nx1065, nx1073, o1207]⟩
theorem ok1050 : ∃ i j : ℕ, next^[i] 1050 = next^[j] 1 := by
  exact ⟨4, 207, by rw [itstep, itstep, itstep, itstep, it0, nx1050, nx1063, nx1065, nx1073, o1207]⟩
theorem ok1051 : ∃ i j : ℕ, next^[i] 1051 = next^[j] 1 := by
  exact ⟨4, 207, by rw [itstep, itstep, itstep, itstep, it0, nx1051, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1052 : ∃ i j : ℕ, next^[i] 1052 = next^[j] 1 := by
  exact ⟨5, 207, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1052, nx1059, nx1063, nx1065, nx1073, o1207]⟩
theorem ok1053 : ∃ i j : ℕ, next^[i] 1053 = next^[j] 1 := by
  exact ⟨3, 205, by rw [itstep, itstep, itstep, it0, nx1053, nx1057, nx1067, o1205]⟩
theorem ok1054 : ∃ i j : ℕ, next^[i] 1054 = next^[j] 1 := by
  exact ⟨4, 205, by rw [itstep, itstep, itstep, itstep, it0, nx1054, nx1055, nx1057, nx1067, o1205]⟩
theorem ok1055 : ∃ i j : ℕ, next^[i] 1055 = next^[j] 1 := by
  exact ⟨3, 205, by rw [itstep, itstep, itstep, it0, nx1055, nx1057, nx1067, o1205]⟩
theorem ok1056 : ∃ i j : ℕ, next^[i] 1056 = next^[j] 1 := by
  exact ⟨3, 205, by rw [itstep, itstep, itstep, it0, nx1056, nx1057, nx1067, o1205]⟩
theorem ok1057 : ∃ i j : ℕ, next^[i] 1057 = next^[j] 1 := by
  exact ⟨2, 205, by rw [itstep, itstep, it0, nx1057, nx1067, o1205]⟩
theorem ok1058 : ∃ i j : ℕ, next^[i] 1058 = next^[j] 1 := by
  exact ⟨3, 207, by rw [itstep, itstep, itstep, it0, nx1058, nx1065, nx1073, o1207]⟩
theorem ok1059 : ∃ i j : ℕ, next^[i] 1059 = next^[j] 1 := by
  exact ⟨4, 207, by rw [itstep, itstep, itstep, itstep, it0, nx1059, nx1063, nx1065, nx1073, o1207]⟩
theorem ok1060 : ∃ i j : ℕ, next^[i] 1060 = next^[j] 1 := by
  exact ⟨4, 207, by rw [itstep, itstep, itstep, itstep, it0, nx1060, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1061 : ∃ i j : ℕ, next^[i] 1061 = next^[j] 1 := by
  exact ⟨3, 207, by rw [itstep, itstep, itstep, it0, nx1061, nx1065, nx1073, o1207]⟩
theorem ok1062 : ∃ i j : ℕ, next^[i] 1062 = next^[j] 1 := by
  exact ⟨4, 207, by rw [itstep, itstep, itstep, itstep, it0, nx1062, nx1063, nx1065, nx1073, o1207]⟩
theorem ok1063 : ∃ i j : ℕ, next^[i] 1063 = next^[j] 1 := by
  exact ⟨3, 207, by rw [itstep, itstep, itstep, it0, nx1063, nx1065, nx1073, o1207]⟩
theorem ok1064 : ∃ i j : ℕ, next^[i] 1064 = next^[j] 1 := by
  exact ⟨1, 207, by rw [itstep, it0, nx1064, o1207]⟩
theorem ok1065 : ∃ i j : ℕ, next^[i] 1065 = next^[j] 1 := by
  exact ⟨2, 207, by rw [itstep, itstep, it0, nx1065, nx1073, o1207]⟩
theorem ok1066 : ∃ i j : ℕ, next^[i] 1066 = next^[j] 1 := by
  exact ⟨1, 206, by rw [itstep, it0, nx1066, o1206]⟩
theorem ok1067 : ∃ i j : ℕ, next^[i] 1067 = next^[j] 1 := by
  exact ⟨1, 205, by rw [itstep, it0, nx1067, o1205]⟩
theorem ok1068 : ∃ i j : ℕ, next^[i] 1068 = next^[j] 1 := by
  exact ⟨2, 207, by rw [itstep, itstep, it0, nx1068, nx1073, o1207]⟩
theorem ok1069 : ∃ i j : ℕ, next^[i] 1069 = next^[j] 1 := by
  exact ⟨0, 205, by rw [it0, o1205]⟩
theorem ok1070 : ∃ i j : ℕ, next^[i] 1070 = next^[j] 1 := by
  exact ⟨12, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1070, nx1077, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1071 : ∃ i j : ℕ, next^[i] 1071 = next^[j] 1 := by
  exact ⟨0, 206, by rw [it0, o1206]⟩
theorem ok1072 : ∃ i j : ℕ, next^[i] 1072 = next^[j] 1 := by
  exact ⟨2, 207, by rw [itstep, itstep, it0, nx1072, nx1073, o1207]⟩
theorem ok1073 : ∃ i j : ℕ, next^[i] 1073 = next^[j] 1 := by
  exact ⟨1, 207, by rw [itstep, it0, nx1073, o1207]⟩
theorem ok1074 : ∃ i j : ℕ, next^[i] 1074 = next^[j] 1 := by
  exact ⟨3, 209, by rw [itstep, itstep, itstep, it0, nx1074, nx1081, nx1089, o1209]⟩
theorem ok1075 : ∃ i j : ℕ, next^[i] 1075 = next^[j] 1 := by
  exact ⟨0, 207, by rw [it0, o1207]⟩
theorem ok1076 : ∃ i j : ℕ, next^[i] 1076 = next^[j] 1 := by
  exact ⟨12, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1076, nx1077, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1077 : ∃ i j : ℕ, next^[i] 1077 = next^[j] 1 := by
  exact ⟨11, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1077, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1078 : ∃ i j : ℕ, next^[i] 1078 = next^[j] 1 := by
  exact ⟨10, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1078, nx1095, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1079 : ∃ i j : ℕ, next^[i] 1079 = next^[j] 1 := by
  exact ⟨0, 208, by rw [it0, o1208]⟩
theorem ok1080 : ∃ i j : ℕ, next^[i] 1080 = next^[j] 1 := by
  exact ⟨2, 211, by rw [itstep, itstep, it0, nx1080, nx1091, o1211]⟩
theorem ok1081 : ∃ i j : ℕ, next^[i] 1081 = next^[j] 1 := by
  exact ⟨2, 209, by rw [itstep, itstep, it0, nx1081, nx1089, o1209]⟩
theorem ok1082 : ∃ i j : ℕ, next^[i] 1082 = next^[j] 1 := by
  exact ⟨12, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1082, nx1087, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1083 : ∃ i j : ℕ, next^[i] 1083 = next^[j] 1 := by
  exact ⟨13, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1083, nx1085, nx1087, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1084 : ∃ i j : ℕ, next^[i] 1084 = next^[j] 1 := by
  exact ⟨13, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1084, nx1085, nx1087, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1085 : ∃ i j : ℕ, next^[i] 1085 = next^[j] 1 := by
  exact ⟨12, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1085, nx1087, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1086 : ∃ i j : ℕ, next^[i] 1086 = next^[j] 1 := by
  exact ⟨12, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1086, nx1087, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1087 : ∃ i j : ℕ, next^[i] 1087 = next^[j] 1 := by
  exact ⟨11, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1087, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1088 : ∃ i j : ℕ, next^[i] 1088 = next^[j] 1 := by
  exact ⟨10, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1088, nx1095, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1089 : ∃ i j : ℕ, next^[i] 1089 = next^[j] 1 := by
  exact ⟨1, 209, by rw [itstep, it0, nx1089, o1209]⟩
theorem ok1090 : ∃ i j : ℕ, next^[i] 1090 = next^[j] 1 := by
  exact ⟨2, 211, by rw [itstep, itstep, it0, nx1090, nx1091, o1211]⟩
theorem ok1091 : ∃ i j : ℕ, next^[i] 1091 = next^[j] 1 := by
  exact ⟨1, 211, by rw [itstep, it0, nx1091, o1211]⟩
theorem ok1092 : ∃ i j : ℕ, next^[i] 1092 = next^[j] 1 := by
  exact ⟨2, 211, by rw [itstep, itstep, it0, nx1092, nx1115, o1211]⟩
theorem ok1093 : ∃ i j : ℕ, next^[i] 1093 = next^[j] 1 := by
  exact ⟨0, 209, by rw [it0, o1209]⟩
theorem ok1094 : ∃ i j : ℕ, next^[i] 1094 = next^[j] 1 := by
  exact ⟨8, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1094, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1095 : ∃ i j : ℕ, next^[i] 1095 = next^[j] 1 := by
  exact ⟨9, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1095, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1096 : ∃ i j : ℕ, next^[i] 1096 = next^[j] 1 := by
  exact ⟨10, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1096, nx1107, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1097 : ∃ i j : ℕ, next^[i] 1097 = next^[j] 1 := by
  exact ⟨10, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1097, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1098 : ∃ i j : ℕ, next^[i] 1098 = next^[j] 1 := by
  exact ⟨11, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1098, nx1103, nx1107, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1099 : ∃ i j : ℕ, next^[i] 1099 = next^[j] 1 := by
  exact ⟨11, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1099, nx1101, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1100 : ∃ i j : ℕ, next^[i] 1100 = next^[j] 1 := by
  exact ⟨11, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1100, nx1101, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1101 : ∃ i j : ℕ, next^[i] 1101 = next^[j] 1 := by
  exact ⟨10, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1101, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1102 : ∃ i j : ℕ, next^[i] 1102 = next^[j] 1 := by
  exact ⟨11, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1102, nx1103, nx1107, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1103 : ∃ i j : ℕ, next^[i] 1103 = next^[j] 1 := by
  exact ⟨10, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1103, nx1107, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1104 : ∃ i j : ℕ, next^[i] 1104 = next^[j] 1 := by
  exact ⟨10, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1104, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1105 : ∃ i j : ℕ, next^[i] 1105 = next^[j] 1 := by
  exact ⟨9, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1105, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1106 : ∃ i j : ℕ, next^[i] 1106 = next^[j] 1 := by
  exact ⟨10, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1106, nx1107, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1107 : ∃ i j : ℕ, next^[i] 1107 = next^[j] 1 := by
  exact ⟨9, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1107, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1108 : ∃ i j : ℕ, next^[i] 1108 = next^[j] 1 := by
  exact ⟨1, 210, by rw [itstep, it0, nx1108, o1210]⟩
theorem ok1109 : ∃ i j : ℕ, next^[i] 1109 = next^[j] 1 := by
  exact ⟨8, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1109, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1110 : ∃ i j : ℕ, next^[i] 1110 = next^[j] 1 := by
  exact ⟨8, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1110, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1111 : ∃ i j : ℕ, next^[i] 1111 = next^[j] 1 := by
  exact ⟨7, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1111, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1112 : ∃ i j : ℕ, next^[i] 1112 = next^[j] 1 := by
  exact ⟨8, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1112, nx1119, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1113 : ∃ i j : ℕ, next^[i] 1113 = next^[j] 1 := by
  exact ⟨0, 210, by rw [it0, o1210]⟩
theorem ok1114 : ∃ i j : ℕ, next^[i] 1114 = next^[j] 1 := by
  exact ⟨2, 211, by rw [itstep, itstep, it0, nx1114, nx1115, o1211]⟩
theorem ok1115 : ∃ i j : ℕ, next^[i] 1115 = next^[j] 1 := by
  exact ⟨1, 211, by rw [itstep, it0, nx1115, o1211]⟩
theorem ok1116 : ∃ i j : ℕ, next^[i] 1116 = next^[j] 1 := by
  exact ⟨4, 213, by rw [itstep, itstep, itstep, itstep, it0, nx1116, nx1127, nx1135, nx1137, o1213]⟩
theorem ok1117 : ∃ i j : ℕ, next^[i] 1117 = next^[j] 1 := by
  exact ⟨0, 211, by rw [it0, o1211]⟩
theorem ok1118 : ∃ i j : ℕ, next^[i] 1118 = next^[j] 1 := by
  exact ⟨2, 212, by rw [itstep, itstep, it0, nx1118, nx1123, o1212]⟩
theorem ok1119 : ∃ i j : ℕ, next^[i] 1119 = next^[j] 1 := by
  exact ⟨7, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1119, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1120 : ∃ i j : ℕ, next^[i] 1120 = next^[j] 1 := by
  exact ⟨7, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1120, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1121 : ∃ i j : ℕ, next^[i] 1121 = next^[j] 1 := by
  exact ⟨6, 218, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1121, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1122 : ∃ i j : ℕ, next^[i] 1122 = next^[j] 1 := by
  exact ⟨4, 213, by rw [itstep, itstep, itstep, itstep, it0, nx1122, nx1127, nx1135, nx1137, o1213]⟩
theorem ok1123 : ∃ i j : ℕ, next^[i] 1123 = next^[j] 1 := by
  exact ⟨1, 212, by rw [itstep, it0, nx1123, o1212]⟩
theorem ok1124 : ∃ i j : ℕ, next^[i] 1124 = next^[j] 1 := by
  exact ⟨1, 212, by rw [itstep, it0, nx1124, o1212]⟩
theorem ok1125 : ∃ i j : ℕ, next^[i] 1125 = next^[j] 1 := by
  exact ⟨0, 212, by rw [it0, o1212]⟩
theorem ok1126 : ∃ i j : ℕ, next^[i] 1126 = next^[j] 1 := by
  exact ⟨2, 213, by rw [itstep, itstep, it0, nx1126, nx1137, o1213]⟩
theorem ok1127 : ∃ i j : ℕ, next^[i] 1127 = next^[j] 1 := by
  exact ⟨3, 213, by rw [itstep, itstep, itstep, it0, nx1127, nx1135, nx1137, o1213]⟩
theorem ok1128 : ∃ i j : ℕ, next^[i] 1128 = next^[j] 1 := by
  exact ⟨4, 214, by rw [itstep, itstep, itstep, itstep, it0, nx1128, nx1133, nx1141, nx1151, o1214]⟩
theorem ok1129 : ∃ i j : ℕ, next^[i] 1129 = next^[j] 1 := by
  exact ⟨5, 218, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1129, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1130 : ∃ i j : ℕ, next^[i] 1130 = next^[j] 1 := by
  exact ⟨5, 218, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1130, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1131 : ∃ i j : ℕ, next^[i] 1131 = next^[j] 1 := by
  exact ⟨4, 218, by rw [itstep, itstep, itstep, itstep, it0, nx1131, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1132 : ∃ i j : ℕ, next^[i] 1132 = next^[j] 1 := by
  exact ⟨3, 214, by rw [itstep, itstep, itstep, it0, nx1132, nx1143, nx1147, o1214]⟩
theorem ok1133 : ∃ i j : ℕ, next^[i] 1133 = next^[j] 1 := by
  exact ⟨3, 214, by rw [itstep, itstep, itstep, it0, nx1133, nx1141, nx1151, o1214]⟩
theorem ok1134 : ∃ i j : ℕ, next^[i] 1134 = next^[j] 1 := by
  exact ⟨1, 213, by rw [itstep, it0, nx1134, o1213]⟩
theorem ok1135 : ∃ i j : ℕ, next^[i] 1135 = next^[j] 1 := by
  exact ⟨2, 213, by rw [itstep, itstep, it0, nx1135, nx1137, o1213]⟩
theorem ok1136 : ∃ i j : ℕ, next^[i] 1136 = next^[j] 1 := by
  exact ⟨3, 214, by rw [itstep, itstep, itstep, it0, nx1136, nx1141, nx1151, o1214]⟩
theorem ok1137 : ∃ i j : ℕ, next^[i] 1137 = next^[j] 1 := by
  exact ⟨1, 213, by rw [itstep, it0, nx1137, o1213]⟩
theorem ok1138 : ∃ i j : ℕ, next^[i] 1138 = next^[j] 1 := by
  exact ⟨1, 215, by rw [itstep, it0, nx1138, o1215]⟩
theorem ok1139 : ∃ i j : ℕ, next^[i] 1139 = next^[j] 1 := by
  exact ⟨0, 213, by rw [it0, o1213]⟩
theorem ok1140 : ∃ i j : ℕ, next^[i] 1140 = next^[j] 1 := by
  exact ⟨2, 214, by rw [itstep, itstep, it0, nx1140, nx1153, o1214]⟩
theorem ok1141 : ∃ i j : ℕ, next^[i] 1141 = next^[j] 1 := by
  exact ⟨2, 214, by rw [itstep, itstep, it0, nx1141, nx1151, o1214]⟩
theorem ok1142 : ∃ i j : ℕ, next^[i] 1142 = next^[j] 1 := by
  exact ⟨3, 214, by rw [itstep, itstep, itstep, it0, nx1142, nx1149, nx1151, o1214]⟩
theorem ok1143 : ∃ i j : ℕ, next^[i] 1143 = next^[j] 1 := by
  exact ⟨2, 214, by rw [itstep, itstep, it0, nx1143, nx1147, o1214]⟩
theorem ok1144 : ∃ i j : ℕ, next^[i] 1144 = next^[j] 1 := by
  exact ⟨4, 218, by rw [itstep, itstep, itstep, itstep, it0, nx1144, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1145 : ∃ i j : ℕ, next^[i] 1145 = next^[j] 1 := by
  exact ⟨3, 218, by rw [itstep, itstep, itstep, it0, nx1145, nx1159, nx1173, o1218]⟩
theorem ok1146 : ∃ i j : ℕ, next^[i] 1146 = next^[j] 1 := by
  exact ⟨1, 215, by rw [itstep, it0, nx1146, o1215]⟩
theorem ok1147 : ∃ i j : ℕ, next^[i] 1147 = next^[j] 1 := by
  exact ⟨1, 214, by rw [itstep, it0, nx1147, o1214]⟩
theorem ok1148 : ∃ i j : ℕ, next^[i] 1148 = next^[j] 1 := by
  exact ⟨2, 214, by rw [itstep, itstep, it0, nx1148, nx1153, o1214]⟩
theorem ok1149 : ∃ i j : ℕ, next^[i] 1149 = next^[j] 1 := by
  exact ⟨2, 214, by rw [itstep, itstep, it0, nx1149, nx1151, o1214]⟩
theorem ok1150 : ∃ i j : ℕ, next^[i] 1150 = next^[j] 1 := by
  exact ⟨1, 215, by rw [itstep, it0, nx1150, o1215]⟩
theorem ok1151 : ∃ i j : ℕ, next^[i] 1151 = next^[j] 1 := by
  exact ⟨1, 214, by rw [itstep, it0, nx1151, o1214]⟩
theorem ok1152 : ∃ i j : ℕ, next^[i] 1152 = next^[j] 1 := by
  exact ⟨2, 214, by rw [itstep, itstep, it0, nx1152, nx1153, o1214]⟩
theorem ok1153 : ∃ i j : ℕ, next^[i] 1153 = next^[j] 1 := by
  exact ⟨1, 214, by rw [itstep, it0, nx1153, o1214]⟩
theorem ok1154 : ∃ i j : ℕ, next^[i] 1154 = next^[j] 1 := by
  exact ⟨1, 214, by rw [itstep, it0, nx1154, o1214]⟩
theorem ok1155 : ∃ i j : ℕ, next^[i] 1155 = next^[j] 1 := by
  exact ⟨0, 214, by rw [it0, o1214]⟩
theorem ok1156 : ∃ i j : ℕ, next^[i] 1156 = next^[j] 1 := by
  exact ⟨1, 215, by rw [itstep, it0, nx1156, o1215]⟩
theorem ok1157 : ∃ i j : ℕ, next^[i] 1157 = next^[j] 1 := by
  exact ⟨0, 215, by rw [it0, o1215]⟩
theorem ok1158 : ∃ i j : ℕ, next^[i] 1158 = next^[j] 1 := by
  exact ⟨2, 216, by rw [itstep, itstep, it0, nx1158, nx1175, o1216]⟩
theorem ok1159 : ∃ i j : ℕ, next^[i] 1159 = next^[j] 1 := by
  exact ⟨2, 218, by rw [itstep, itstep, it0, nx1159, nx1173, o1218]⟩
theorem ok1160 : ∃ i j : ℕ, next^[i] 1160 = next^[j] 1 := by
  exact ⟨3, 216, by rw [itstep, itstep, itstep, it0, nx1160, nx1171, nx1175, o1216]⟩
theorem ok1161 : ∃ i j : ℕ, next^[i] 1161 = next^[j] 1 := by
  exact ⟨3, 218, by rw [itstep, itstep, itstep, it0, nx1161, nx1169, nx1173, o1218]⟩
theorem ok1162 : ∃ i j : ℕ, next^[i] 1162 = next^[j] 1 := by
  exact ⟨2, 216, by rw [itstep, itstep, it0, nx1162, nx1167, o1216]⟩
theorem ok1163 : ∃ i j : ℕ, next^[i] 1163 = next^[j] 1 := by
  exact ⟨4, 218, by rw [itstep, itstep, itstep, itstep, it0, nx1163, nx1165, nx1169, nx1173, o1218]⟩
theorem ok1164 : ∃ i j : ℕ, next^[i] 1164 = next^[j] 1 := by
  exact ⟨3, 216, by rw [itstep, itstep, itstep, it0, nx1164, nx1171, nx1175, o1216]⟩
theorem ok1165 : ∃ i j : ℕ, next^[i] 1165 = next^[j] 1 := by
  exact ⟨3, 218, by rw [itstep, itstep, itstep, it0, nx1165, nx1169, nx1173, o1218]⟩
theorem ok1166 : ∃ i j : ℕ, next^[i] 1166 = next^[j] 1 := by
  exact ⟨2, 216, by rw [itstep, itstep, it0, nx1166, nx1167, o1216]⟩
theorem ok1167 : ∃ i j : ℕ, next^[i] 1167 = next^[j] 1 := by
  exact ⟨1, 216, by rw [itstep, it0, nx1167, o1216]⟩
theorem ok1168 : ∃ i j : ℕ, next^[i] 1168 = next^[j] 1 := by
  exact ⟨2, 216, by rw [itstep, itstep, it0, nx1168, nx1175, o1216]⟩
theorem ok1169 : ∃ i j : ℕ, next^[i] 1169 = next^[j] 1 := by
  exact ⟨2, 218, by rw [itstep, itstep, it0, nx1169, nx1173, o1218]⟩
theorem ok1170 : ∃ i j : ℕ, next^[i] 1170 = next^[j] 1 := by
  exact ⟨3, 216, by rw [itstep, itstep, itstep, it0, nx1170, nx1171, nx1175, o1216]⟩
theorem ok1171 : ∃ i j : ℕ, next^[i] 1171 = next^[j] 1 := by
  exact ⟨2, 216, by rw [itstep, itstep, it0, nx1171, nx1175, o1216]⟩
theorem ok1172 : ∃ i j : ℕ, next^[i] 1172 = next^[j] 1 := by
  exact ⟨2, 218, by rw [itstep, itstep, it0, nx1172, nx1173, o1218]⟩
theorem ok1173 : ∃ i j : ℕ, next^[i] 1173 = next^[j] 1 := by
  exact ⟨1, 218, by rw [itstep, it0, nx1173, o1218]⟩
theorem ok1174 : ∃ i j : ℕ, next^[i] 1174 = next^[j] 1 := by
  exact ⟨1, 217, by rw [itstep, it0, nx1174, o1217]⟩
theorem ok1175 : ∃ i j : ℕ, next^[i] 1175 = next^[j] 1 := by
  exact ⟨1, 216, by rw [itstep, it0, nx1175, o1216]⟩
theorem ok1176 : ∃ i j : ℕ, next^[i] 1176 = next^[j] 1 := by
  exact ⟨1, 216, by rw [itstep, it0, nx1176, o1216]⟩
theorem ok1177 : ∃ i j : ℕ, next^[i] 1177 = next^[j] 1 := by
  exact ⟨0, 216, by rw [it0, o1216]⟩
theorem ok1178 : ∃ i j : ℕ, next^[i] 1178 = next^[j] 1 := by
  exact ⟨3, 222, by rw [itstep, itstep, itstep, it0, nx1178, nx1183, nx1191, o1222]⟩
theorem ok1179 : ∃ i j : ℕ, next^[i] 1179 = next^[j] 1 := by
  exact ⟨0, 217, by rw [it0, o1217]⟩
theorem ok1180 : ∃ i j : ℕ, next^[i] 1180 = next^[j] 1 := by
  exact ⟨1, 218, by rw [itstep, it0, nx1180, o1218]⟩
theorem ok1181 : ∃ i j : ℕ, next^[i] 1181 = next^[j] 1 := by
  exact ⟨0, 218, by rw [it0, o1218]⟩
theorem ok1182 : ∃ i j : ℕ, next^[i] 1182 = next^[j] 1 := by
  exact ⟨3, 222, by rw [itstep, itstep, itstep, it0, nx1182, nx1183, nx1191, o1222]⟩
theorem ok1183 : ∃ i j : ℕ, next^[i] 1183 = next^[j] 1 := by
  exact ⟨2, 222, by rw [itstep, itstep, it0, nx1183, nx1191, o1222]⟩
theorem ok1184 : ∃ i j : ℕ, next^[i] 1184 = next^[j] 1 := by
  exact ⟨6, 223, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1184, nx1189, nx1193, nx1195, nx1203, nx1207, o1223]⟩
theorem ok1185 : ∃ i j : ℕ, next^[i] 1185 = next^[j] 1 := by
  exact ⟨0, 219, by rw [it0, o1219]⟩
theorem ok1186 : ∃ i j : ℕ, next^[i] 1186 = next^[j] 1 := by
  exact ⟨1, 220, by rw [itstep, it0, nx1186, o1220]⟩
theorem ok1187 : ∃ i j : ℕ, next^[i] 1187 = next^[j] 1 := by
  exact ⟨0, 220, by rw [it0, o1220]⟩
theorem ok1188 : ∃ i j : ℕ, next^[i] 1188 = next^[j] 1 := by
  exact ⟨4, 223, by rw [itstep, itstep, itstep, itstep, it0, nx1188, nx1195, nx1203, nx1207, o1223]⟩
theorem ok1189 : ∃ i j : ℕ, next^[i] 1189 = next^[j] 1 := by
  exact ⟨5, 223, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1189, nx1193, nx1195, nx1203, nx1207, o1223]⟩
theorem ok1190 : ∃ i j : ℕ, next^[i] 1190 = next^[j] 1 := by
  exact ⟨2, 222, by rw [itstep, itstep, it0, nx1190, nx1191, o1222]⟩
theorem ok1191 : ∃ i j : ℕ, next^[i] 1191 = next^[j] 1 := by
  exact ⟨1, 222, by rw [itstep, it0, nx1191, o1222]⟩
theorem ok1192 : ∃ i j : ℕ, next^[i] 1192 = next^[j] 1 := by
  exact ⟨1, 221, by rw [itstep, it0, nx1192, o1221]⟩
theorem ok1193 : ∃ i j : ℕ, next^[i] 1193 = next^[j] 1 := by
  exact ⟨4, 223, by rw [itstep, itstep, itstep, itstep, it0, nx1193, nx1195, nx1203, nx1207, o1223]⟩
theorem ok1194 : ∃ i j : ℕ, next^[i] 1194 = next^[j] 1 := by
  exact ⟨4, 223, by rw [itstep, itstep, itstep, itstep, it0, nx1194, nx1195, nx1203, nx1207, o1223]⟩
theorem ok1195 : ∃ i j : ℕ, next^[i] 1195 = next^[j] 1 := by
  exact ⟨3, 223, by rw [itstep, itstep, itstep, it0, nx1195, nx1203, nx1207, o1223]⟩
theorem ok1196 : ∃ i j : ℕ, next^[i] 1196 = next^[j] 1 := by
  exact ⟨4, 223, by rw [itstep, itstep, itstep, itstep, it0, nx1196, nx1201, nx1205, nx1207, o1223]⟩
theorem ok1197 : ∃ i j : ℕ, next^[i] 1197 = next^[j] 1 := by
  exact ⟨0, 221, by rw [it0, o1221]⟩
theorem ok1198 : ∃ i j : ℕ, next^[i] 1198 = next^[j] 1 := by
  exact ⟨8, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1198, nx1211, nx1215, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1199 : ∃ i j : ℕ, next^[i] 1199 = next^[j] 1 := by
  exact ⟨0, 222, by rw [it0, o1222]⟩
theorem ok1200 : ∃ i j : ℕ, next^[i] 1200 = next^[j] 1 := by
  exact ⟨2, 223, by rw [itstep, itstep, it0, nx1200, nx1207, o1223]⟩
theorem ok1201 : ∃ i j : ℕ, next^[i] 1201 = next^[j] 1 := by
  exact ⟨3, 223, by rw [itstep, itstep, itstep, it0, nx1201, nx1205, nx1207, o1223]⟩
theorem ok1202 : ∃ i j : ℕ, next^[i] 1202 = next^[j] 1 := by
  exact ⟨3, 223, by rw [itstep, itstep, itstep, it0, nx1202, nx1203, nx1207, o1223]⟩
theorem ok1203 : ∃ i j : ℕ, next^[i] 1203 = next^[j] 1 := by
  exact ⟨2, 223, by rw [itstep, itstep, it0, nx1203, nx1207, o1223]⟩
theorem ok1204 : ∃ i j : ℕ, next^[i] 1204 = next^[j] 1 := by
  exact ⟨3, 223, by rw [itstep, itstep, itstep, it0, nx1204, nx1205, nx1207, o1223]⟩
theorem ok1205 : ∃ i j : ℕ, next^[i] 1205 = next^[j] 1 := by
  exact ⟨2, 223, by rw [itstep, itstep, it0, nx1205, nx1207, o1223]⟩
theorem ok1206 : ∃ i j : ℕ, next^[i] 1206 = next^[j] 1 := by
  exact ⟨8, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1206, nx1211, nx1215, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1207 : ∃ i j : ℕ, next^[i] 1207 = next^[j] 1 := by
  exact ⟨1, 223, by rw [itstep, it0, nx1207, o1223]⟩
theorem ok1208 : ∃ i j : ℕ, next^[i] 1208 = next^[j] 1 := by
  exact ⟨7, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1208, nx1215, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1209 : ∃ i j : ℕ, next^[i] 1209 = next^[j] 1 := by
  exact ⟨0, 223, by rw [it0, o1223]⟩
theorem ok1210 : ∃ i j : ℕ, next^[i] 1210 = next^[j] 1 := by
  exact ⟨8, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1210, nx1211, nx1215, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1211 : ∃ i j : ℕ, next^[i] 1211 = next^[j] 1 := by
  exact ⟨7, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1211, nx1215, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1212 : ∃ i j : ℕ, next^[i] 1212 = next^[j] 1 := by
  exact ⟨1, 224, by rw [itstep, it0, nx1212, o1224]⟩
theorem ok1213 : ∃ i j : ℕ, next^[i] 1213 = next^[j] 1 := by
  exact ⟨0, 224, by rw [it0, o1224]⟩
theorem ok1214 : ∃ i j : ℕ, next^[i] 1214 = next^[j] 1 := by
  exact ⟨7, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1214, nx1215, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1215 : ∃ i j : ℕ, next^[i] 1215 = next^[j] 1 := by
  exact ⟨6, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1215, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1216 : ∃ i j : ℕ, next^[i] 1216 = next^[j] 1 := by
  exact ⟨1, 227, by rw [itstep, it0, nx1216, o1227]⟩
theorem ok1217 : ∃ i j : ℕ, next^[i] 1217 = next^[j] 1 := by
  exact ⟨0, 225, by rw [it0, o1225]⟩
theorem ok1218 : ∃ i j : ℕ, next^[i] 1218 = next^[j] 1 := by
  exact ⟨2, 226, by rw [itstep, itstep, it0, nx1218, nx1223, o1226]⟩
theorem ok1219 : ∃ i j : ℕ, next^[i] 1219 = next^[j] 1 := by
  exact ⟨7, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1219, nx1221, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1220 : ∃ i j : ℕ, next^[i] 1220 = next^[j] 1 := by
  exact ⟨5, 229, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1220, nx1231, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1221 : ∃ i j : ℕ, next^[i] 1221 = next^[j] 1 := by
  exact ⟨6, 229, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1221, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1222 : ∃ i j : ℕ, next^[i] 1222 = next^[j] 1 := by
  exact ⟨1, 227, by rw [itstep, it0, nx1222, o1227]⟩
theorem ok1223 : ∃ i j : ℕ, next^[i] 1223 = next^[j] 1 := by
  exact ⟨1, 226, by rw [itstep, it0, nx1223, o1226]⟩
theorem ok1224 : ∃ i j : ℕ, next^[i] 1224 = next^[j] 1 := by
  exact ⟨1, 226, by rw [itstep, it0, nx1224, o1226]⟩
theorem ok1225 : ∃ i j : ℕ, next^[i] 1225 = next^[j] 1 := by
  exact ⟨0, 226, by rw [it0, o1226]⟩
theorem ok1226 : ∃ i j : ℕ, next^[i] 1226 = next^[j] 1 := by
  exact ⟨3, 229, by rw [itstep, itstep, itstep, it0, nx1226, nx1239, nx1241, o1229]⟩
theorem ok1227 : ∃ i j : ℕ, next^[i] 1227 = next^[j] 1 := by
  exact ⟨0, 227, by rw [it0, o1227]⟩
theorem ok1228 : ∃ i j : ℕ, next^[i] 1228 = next^[j] 1 := by
  exact ⟨4, 229, by rw [itstep, itstep, itstep, itstep, it0, nx1228, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1229 : ∃ i j : ℕ, next^[i] 1229 = next^[j] 1 := by
  exact ⟨5, 229, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1229, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1230 : ∃ i j : ℕ, next^[i] 1230 = next^[j] 1 := by
  exact ⟨5, 229, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1230, nx1231, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1231 : ∃ i j : ℕ, next^[i] 1231 = next^[j] 1 := by
  exact ⟨4, 229, by rw [itstep, itstep, itstep, itstep, it0, nx1231, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1232 : ∃ i j : ℕ, next^[i] 1232 = next^[j] 1 := by
  exact ⟨5, 229, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1232, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1233 : ∃ i j : ℕ, next^[i] 1233 = next^[j] 1 := by
  exact ⟨4, 229, by rw [itstep, itstep, itstep, itstep, it0, nx1233, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1234 : ∃ i j : ℕ, next^[i] 1234 = next^[j] 1 := by
  exact ⟨2, 229, by rw [itstep, itstep, it0, nx1234, nx1241, o1229]⟩
theorem ok1235 : ∃ i j : ℕ, next^[i] 1235 = next^[j] 1 := by
  exact ⟨3, 229, by rw [itstep, itstep, itstep, it0, nx1235, nx1239, nx1241, o1229]⟩
theorem ok1236 : ∃ i j : ℕ, next^[i] 1236 = next^[j] 1 := by
  exact ⟨1, 228, by rw [itstep, it0, nx1236, o1228]⟩
theorem ok1237 : ∃ i j : ℕ, next^[i] 1237 = next^[j] 1 := by
  exact ⟨0, 228, by rw [it0, o1228]⟩
theorem ok1238 : ∃ i j : ℕ, next^[i] 1238 = next^[j] 1 := by
  exact ⟨3, 232, by rw [itstep, itstep, itstep, it0, nx1238, nx1243, nx1247, o1232]⟩
theorem ok1239 : ∃ i j : ℕ, next^[i] 1239 = next^[j] 1 := by
  exact ⟨2, 229, by rw [itstep, itstep, it0, nx1239, nx1241, o1229]⟩
theorem ok1240 : ∃ i j : ℕ, next^[i] 1240 = next^[j] 1 := by
  exact ⟨2, 232, by rw [itstep, itstep, it0, nx1240, nx1247, o1232]⟩
theorem ok1241 : ∃ i j : ℕ, next^[i] 1241 = next^[j] 1 := by
  exact ⟨1, 229, by rw [itstep, it0, nx1241, o1229]⟩
theorem ok1242 : ∃ i j : ℕ, next^[i] 1242 = next^[j] 1 := by
  exact ⟨3, 232, by rw [itstep, itstep, itstep, it0, nx1242, nx1243, nx1247, o1232]⟩
theorem ok1243 : ∃ i j : ℕ, next^[i] 1243 = next^[j] 1 := by
  exact ⟨2, 232, by rw [itstep, itstep, it0, nx1243, nx1247, o1232]⟩
theorem ok1244 : ∃ i j : ℕ, next^[i] 1244 = next^[j] 1 := by
  exact ⟨1, 229, by rw [itstep, it0, nx1244, o1229]⟩
theorem ok1245 : ∃ i j : ℕ, next^[i] 1245 = next^[j] 1 := by
  exact ⟨0, 229, by rw [it0, o1229]⟩
theorem ok1246 : ∃ i j : ℕ, next^[i] 1246 = next^[j] 1 := by
  exact ⟨2, 232, by rw [itstep, itstep, it0, nx1246, nx1247, o1232]⟩
theorem ok1247 : ∃ i j : ℕ, next^[i] 1247 = next^[j] 1 := by
  exact ⟨1, 232, by rw [itstep, it0, nx1247, o1232]⟩
theorem ok1248 : ∃ i j : ℕ, next^[i] 1248 = next^[j] 1 := by
  exact ⟨2, 232, by rw [itstep, itstep, it0, nx1248, nx1265, o1232]⟩
theorem ok1249 : ∃ i j : ℕ, next^[i] 1249 = next^[j] 1 := by
  exact ⟨0, 230, by rw [it0, o1230]⟩
theorem ok1250 : ∃ i j : ℕ, next^[i] 1250 = next^[j] 1 := by
  exact ⟨5, 238, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1250, nx1261, nx1271, nx1279, nx1289, o1238]⟩
theorem ok1251 : ∃ i j : ℕ, next^[i] 1251 = next^[j] 1 := by
  exact ⟨6, 238, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1251, nx1259, nx1261, nx1271, nx1279, nx1289, o1238]⟩
theorem ok1252 : ∃ i j : ℕ, next^[i] 1252 = next^[j] 1 := by
  exact ⟨3, 232, by rw [itstep, itstep, itstep, it0, nx1252, nx1257, nx1265, o1232]⟩
theorem ok1253 : ∃ i j : ℕ, next^[i] 1253 = next^[j] 1 := by
  exact ⟨4, 232, by rw [itstep, itstep, itstep, itstep, it0, nx1253, nx1255, nx1257, nx1265, o1232]⟩
theorem ok1254 : ∃ i j : ℕ, next^[i] 1254 = next^[j] 1 := by
  exact ⟨6, 238, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1254, nx1259, nx1261, nx1271, nx1279, nx1289, o1238]⟩
theorem ok1255 : ∃ i j : ℕ, next^[i] 1255 = next^[j] 1 := by
  exact ⟨3, 232, by rw [itstep, itstep, itstep, it0, nx1255, nx1257, nx1265, o1232]⟩
theorem ok1256 : ∃ i j : ℕ, next^[i] 1256 = next^[j] 1 := by
  exact ⟨3, 232, by rw [itstep, itstep, itstep, it0, nx1256, nx1257, nx1265, o1232]⟩
theorem ok1257 : ∃ i j : ℕ, next^[i] 1257 = next^[j] 1 := by
  exact ⟨2, 232, by rw [itstep, itstep, it0, nx1257, nx1265, o1232]⟩
theorem ok1258 : ∃ i j : ℕ, next^[i] 1258 = next^[j] 1 := by
  exact ⟨1, 231, by rw [itstep, it0, nx1258, o1231]⟩
theorem ok1259 : ∃ i j : ℕ, next^[i] 1259 = next^[j] 1 := by
  exact ⟨5, 238, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1259, nx1261, nx1271, nx1279, nx1289, o1238]⟩
theorem ok1260 : ∃ i j : ℕ, next^[i] 1260 = next^[j] 1 := by
  exact ⟨3, 234, by rw [itstep, itstep, itstep, it0, nx1260, nx1273, nx1275, o1234]⟩
theorem ok1261 : ∃ i j : ℕ, next^[i] 1261 = next^[j] 1 := by
  exact ⟨4, 238, by rw [itstep, itstep, itstep, itstep, it0, nx1261, nx1271, nx1279, nx1289, o1238]⟩
theorem ok1262 : ∃ i j : ℕ, next^[i] 1262 = next^[j] 1 := by
  exact ⟨1, 233, by rw [itstep, it0, nx1262, o1233]⟩
theorem ok1263 : ∃ i j : ℕ, next^[i] 1263 = next^[j] 1 := by
  exact ⟨0, 231, by rw [it0, o1231]⟩
theorem ok1264 : ∃ i j : ℕ, next^[i] 1264 = next^[j] 1 := by
  exact ⟨2, 232, by rw [itstep, itstep, it0, nx1264, nx1265, o1232]⟩
theorem ok1265 : ∃ i j : ℕ, next^[i] 1265 = next^[j] 1 := by
  exact ⟨1, 232, by rw [itstep, it0, nx1265, o1232]⟩
theorem ok1266 : ∃ i j : ℕ, next^[i] 1266 = next^[j] 1 := by
  exact ⟨4, 238, by rw [itstep, itstep, itstep, itstep, it0, nx1266, nx1271, nx1279, nx1289, o1238]⟩
theorem ok1267 : ∃ i j : ℕ, next^[i] 1267 = next^[j] 1 := by
  exact ⟨0, 232, by rw [it0, o1232]⟩
theorem ok1268 : ∃ i j : ℕ, next^[i] 1268 = next^[j] 1 := by
  exact ⟨1, 235, by rw [itstep, it0, nx1268, o1235]⟩
theorem ok1269 : ∃ i j : ℕ, next^[i] 1269 = next^[j] 1 := by
  exact ⟨0, 233, by rw [it0, o1233]⟩
theorem ok1270 : ∃ i j : ℕ, next^[i] 1270 = next^[j] 1 := by
  exact ⟨2, 235, by rw [itstep, itstep, it0, nx1270, nx1281, o1235]⟩
theorem ok1271 : ∃ i j : ℕ, next^[i] 1271 = next^[j] 1 := by
  exact ⟨3, 238, by rw [itstep, itstep, itstep, it0, nx1271, nx1279, nx1289, o1238]⟩
theorem ok1272 : ∃ i j : ℕ, next^[i] 1272 = next^[j] 1 := by
  exact ⟨4, 238, by rw [itstep, itstep, itstep, itstep, it0, nx1272, nx1277, nx1279, nx1289, o1238]⟩
theorem ok1273 : ∃ i j : ℕ, next^[i] 1273 = next^[j] 1 := by
  exact ⟨2, 234, by rw [itstep, itstep, it0, nx1273, nx1275, o1234]⟩
theorem ok1274 : ∃ i j : ℕ, next^[i] 1274 = next^[j] 1 := by
  exact ⟨2, 234, by rw [itstep, itstep, it0, nx1274, nx1275, o1234]⟩
theorem ok1275 : ∃ i j : ℕ, next^[i] 1275 = next^[j] 1 := by
  exact ⟨1, 234, by rw [itstep, it0, nx1275, o1234]⟩
theorem ok1276 : ∃ i j : ℕ, next^[i] 1276 = next^[j] 1 := by
  exact ⟨2, 235, by rw [itstep, itstep, it0, nx1276, nx1281, o1235]⟩
theorem ok1277 : ∃ i j : ℕ, next^[i] 1277 = next^[j] 1 := by
  exact ⟨3, 238, by rw [itstep, itstep, itstep, it0, nx1277, nx1279, nx1289, o1238]⟩
theorem ok1278 : ∃ i j : ℕ, next^[i] 1278 = next^[j] 1 := by
  exact ⟨2, 237, by rw [itstep, itstep, it0, nx1278, nx1291, o1237]⟩
theorem ok1279 : ∃ i j : ℕ, next^[i] 1279 = next^[j] 1 := by
  exact ⟨2, 238, by rw [itstep, itstep, it0, nx1279, nx1289, o1238]⟩
theorem ok1280 : ∃ i j : ℕ, next^[i] 1280 = next^[j] 1 := by
  exact ⟨3, 238, by rw [itstep, itstep, itstep, it0, nx1280, nx1287, nx1289, o1238]⟩
theorem ok1281 : ∃ i j : ℕ, next^[i] 1281 = next^[j] 1 := by
  exact ⟨1, 235, by rw [itstep, it0, nx1281, o1235]⟩
theorem ok1282 : ∃ i j : ℕ, next^[i] 1282 = next^[j] 1 := by
  exact ⟨1, 234, by rw [itstep, it0, nx1282, o1234]⟩
theorem ok1283 : ∃ i j : ℕ, next^[i] 1283 = next^[j] 1 := by
  exact ⟨0, 234, by rw [it0, o1234]⟩
theorem ok1284 : ∃ i j : ℕ, next^[i] 1284 = next^[j] 1 := by
  exact ⟨1, 235, by rw [itstep, it0, nx1284, o1235]⟩
theorem ok1285 : ∃ i j : ℕ, next^[i] 1285 = next^[j] 1 := by
  exact ⟨0, 235, by rw [it0, o1235]⟩
theorem ok1286 : ∃ i j : ℕ, next^[i] 1286 = next^[j] 1 := by
  exact ⟨2, 237, by rw [itstep, itstep, it0, nx1286, nx1291, o1237]⟩
theorem ok1287 : ∃ i j : ℕ, next^[i] 1287 = next^[j] 1 := by
  exact ⟨2, 238, by rw [itstep, itstep, it0, nx1287, nx1289, o1238]⟩
theorem ok1288 : ∃ i j : ℕ, next^[i] 1288 = next^[j] 1 := by
  exact ⟨4, 239, by rw [itstep, itstep, itstep, itstep, it0, nx1288, nx1301, nx1305, nx1307, o1239]⟩
theorem ok1289 : ∃ i j : ℕ, next^[i] 1289 = next^[j] 1 := by
  exact ⟨1, 238, by rw [itstep, it0, nx1289, o1238]⟩
theorem ok1290 : ∃ i j : ℕ, next^[i] 1290 = next^[j] 1 := by
  exact ⟨7, 243, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1290, nx1297, nx1313, nx1317, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1291 : ∃ i j : ℕ, next^[i] 1291 = next^[j] 1 := by
  exact ⟨1, 237, by rw [itstep, it0, nx1291, o1237]⟩
theorem ok1292 : ∃ i j : ℕ, next^[i] 1292 = next^[j] 1 := by
  exact ⟨1, 236, by rw [itstep, it0, nx1292, o1236]⟩
theorem ok1293 : ∃ i j : ℕ, next^[i] 1293 = next^[j] 1 := by
  exact ⟨0, 236, by rw [it0, o1236]⟩
theorem ok1294 : ∃ i j : ℕ, next^[i] 1294 = next^[j] 1 := by
  exact ⟨4, 239, by rw [itstep, itstep, itstep, itstep, it0, nx1294, nx1301, nx1305, nx1307, o1239]⟩
theorem ok1295 : ∃ i j : ℕ, next^[i] 1295 = next^[j] 1 := by
  exact ⟨0, 237, by rw [it0, o1237]⟩
theorem ok1296 : ∃ i j : ℕ, next^[i] 1296 = next^[j] 1 := by
  exact ⟨7, 243, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1296, nx1297, nx1313, nx1317, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1297 : ∃ i j : ℕ, next^[i] 1297 = next^[j] 1 := by
  exact ⟨6, 243, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1297, nx1313, nx1317, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1298 : ∃ i j : ℕ, next^[i] 1298 = next^[j] 1 := by
  exact ⟨1, 240, by rw [itstep, it0, nx1298, o1240]⟩
theorem ok1299 : ∃ i j : ℕ, next^[i] 1299 = next^[j] 1 := by
  exact ⟨0, 238, by rw [it0, o1238]⟩
theorem ok1300 : ∃ i j : ℕ, next^[i] 1300 = next^[j] 1 := by
  exact ⟨2, 239, by rw [itstep, itstep, it0, nx1300, nx1307, o1239]⟩
theorem ok1301 : ∃ i j : ℕ, next^[i] 1301 = next^[j] 1 := by
  exact ⟨3, 239, by rw [itstep, itstep, itstep, it0, nx1301, nx1305, nx1307, o1239]⟩
theorem ok1302 : ∃ i j : ℕ, next^[i] 1302 = next^[j] 1 := by
  exact ⟨4, 239, by rw [itstep, itstep, itstep, itstep, it0, nx1302, nx1303, nx1305, nx1307, o1239]⟩
theorem ok1303 : ∃ i j : ℕ, next^[i] 1303 = next^[j] 1 := by
  exact ⟨3, 239, by rw [itstep, itstep, itstep, it0, nx1303, nx1305, nx1307, o1239]⟩
theorem ok1304 : ∃ i j : ℕ, next^[i] 1304 = next^[j] 1 := by
  exact ⟨1, 239, by rw [itstep, it0, nx1304, o1239]⟩
theorem ok1305 : ∃ i j : ℕ, next^[i] 1305 = next^[j] 1 := by
  exact ⟨2, 239, by rw [itstep, itstep, it0, nx1305, nx1307, o1239]⟩
theorem ok1306 : ∃ i j : ℕ, next^[i] 1306 = next^[j] 1 := by
  exact ⟨2, 239, by rw [itstep, itstep, it0, nx1306, nx1307, o1239]⟩
theorem ok1307 : ∃ i j : ℕ, next^[i] 1307 = next^[j] 1 := by
  exact ⟨1, 239, by rw [itstep, it0, nx1307, o1239]⟩
theorem ok1308 : ∃ i j : ℕ, next^[i] 1308 = next^[j] 1 := by
  exact ⟨6, 243, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1308, nx1313, nx1317, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1309 : ∃ i j : ℕ, next^[i] 1309 = next^[j] 1 := by
  exact ⟨0, 239, by rw [it0, o1239]⟩
theorem ok1310 : ∃ i j : ℕ, next^[i] 1310 = next^[j] 1 := by
  exact ⟨1, 240, by rw [itstep, it0, nx1310, o1240]⟩
theorem ok1311 : ∃ i j : ℕ, next^[i] 1311 = next^[j] 1 := by
  exact ⟨0, 240, by rw [it0, o1240]⟩
theorem ok1312 : ∃ i j : ℕ, next^[i] 1312 = next^[j] 1 := by
  exact ⟨4, 243, by rw [itstep, itstep, itstep, itstep, it0, nx1312, nx1319, nx1329, nx1331, o1243]⟩
theorem ok1313 : ∃ i j : ℕ, next^[i] 1313 = next^[j] 1 := by
  exact ⟨5, 243, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1313, nx1317, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1314 : ∃ i j : ℕ, next^[i] 1314 = next^[j] 1 := by
  exact ⟨6, 243, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1314, nx1315, nx1317, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1315 : ∃ i j : ℕ, next^[i] 1315 = next^[j] 1 := by
  exact ⟨5, 243, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1315, nx1317, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1316 : ∃ i j : ℕ, next^[i] 1316 = next^[j] 1 := by
  exact ⟨3, 243, by rw [itstep, itstep, itstep, it0, nx1316, nx1335, nx1337, o1243]⟩
theorem ok1317 : ∃ i j : ℕ, next^[i] 1317 = next^[j] 1 := by
  exact ⟨4, 243, by rw [itstep, itstep, itstep, itstep, it0, nx1317, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1318 : ∃ i j : ℕ, next^[i] 1318 = next^[j] 1 := by
  exact ⟨2, 243, by rw [itstep, itstep, it0, nx1318, nx1331, o1243]⟩
theorem ok1319 : ∃ i j : ℕ, next^[i] 1319 = next^[j] 1 := by
  exact ⟨3, 243, by rw [itstep, itstep, itstep, it0, nx1319, nx1329, nx1331, o1243]⟩
theorem ok1320 : ∃ i j : ℕ, next^[i] 1320 = next^[j] 1 := by
  exact ⟨4, 243, by rw [itstep, itstep, itstep, itstep, it0, nx1320, nx1327, nx1335, nx1337, o1243]⟩
theorem ok1321 : ∃ i j : ℕ, next^[i] 1321 = next^[j] 1 := by
  exact ⟨0, 241, by rw [it0, o1241]⟩
theorem ok1322 : ∃ i j : ℕ, next^[i] 1322 = next^[j] 1 := by
  exact ⟨5, 248, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1322, nx1323, nx1343, nx1363, nx1365, o1248]⟩
theorem ok1323 : ∃ i j : ℕ, next^[i] 1323 = next^[j] 1 := by
  exact ⟨4, 248, by rw [itstep, itstep, itstep, itstep, it0, nx1323, nx1343, nx1363, nx1365, o1248]⟩
theorem ok1324 : ∃ i j : ℕ, next^[i] 1324 = next^[j] 1 := by
  exact ⟨1, 244, by rw [itstep, it0, nx1324, o1244]⟩
theorem ok1325 : ∃ i j : ℕ, next^[i] 1325 = next^[j] 1 := by
  exact ⟨0, 242, by rw [it0, o1242]⟩
theorem ok1326 : ∃ i j : ℕ, next^[i] 1326 = next^[j] 1 := by
  exact ⟨2, 243, by rw [itstep, itstep, it0, nx1326, nx1337, o1243]⟩
theorem ok1327 : ∃ i j : ℕ, next^[i] 1327 = next^[j] 1 := by
  exact ⟨3, 243, by rw [itstep, itstep, itstep, it0, nx1327, nx1335, nx1337, o1243]⟩
theorem ok1328 : ∃ i j : ℕ, next^[i] 1328 = next^[j] 1 := by
  exact ⟨4, 243, by rw [itstep, itstep, itstep, itstep, it0, nx1328, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1329 : ∃ i j : ℕ, next^[i] 1329 = next^[j] 1 := by
  exact ⟨2, 243, by rw [itstep, itstep, it0, nx1329, nx1331, o1243]⟩
theorem ok1330 : ∃ i j : ℕ, next^[i] 1330 = next^[j] 1 := by
  exact ⟨1, 244, by rw [itstep, it0, nx1330, o1244]⟩
theorem ok1331 : ∃ i j : ℕ, next^[i] 1331 = next^[j] 1 := by
  exact ⟨1, 243, by rw [itstep, it0, nx1331, o1243]⟩
theorem ok1332 : ∃ i j : ℕ, next^[i] 1332 = next^[j] 1 := by
  exact ⟨2, 243, by rw [itstep, itstep, it0, nx1332, nx1337, o1243]⟩
theorem ok1333 : ∃ i j : ℕ, next^[i] 1333 = next^[j] 1 := by
  exact ⟨3, 243, by rw [itstep, itstep, itstep, it0, nx1333, nx1335, nx1337, o1243]⟩
theorem ok1334 : ∃ i j : ℕ, next^[i] 1334 = next^[j] 1 := by
  exact ⟨3, 243, by rw [itstep, itstep, itstep, it0, nx1334, nx1335, nx1337, o1243]⟩
theorem ok1335 : ∃ i j : ℕ, next^[i] 1335 = next^[j] 1 := by
  exact ⟨2, 243, by rw [itstep, itstep, it0, nx1335, nx1337, o1243]⟩
theorem ok1336 : ∃ i j : ℕ, next^[i] 1336 = next^[j] 1 := by
  exact ⟨1, 244, by rw [itstep, it0, nx1336, o1244]⟩
theorem ok1337 : ∃ i j : ℕ, next^[i] 1337 = next^[j] 1 := by
  exact ⟨1, 243, by rw [itstep, it0, nx1337, o1243]⟩
theorem ok1338 : ∃ i j : ℕ, next^[i] 1338 = next^[j] 1 := by
  exact ⟨4, 248, by rw [itstep, itstep, itstep, itstep, it0, nx1338, nx1343, nx1363, nx1365, o1248]⟩
theorem ok1339 : ∃ i j : ℕ, next^[i] 1339 = next^[j] 1 := by
  exact ⟨0, 243, by rw [it0, o1243]⟩
theorem ok1340 : ∃ i j : ℕ, next^[i] 1340 = next^[j] 1 := by
  exact ⟨1, 244, by rw [itstep, it0, nx1340, o1244]⟩
theorem ok1341 : ∃ i j : ℕ, next^[i] 1341 = next^[j] 1 := by
  exact ⟨0, 244, by rw [it0, o1244]⟩
theorem ok1342 : ∃ i j : ℕ, next^[i] 1342 = next^[j] 1 := by
  exact ⟨4, 248, by rw [itstep, itstep, itstep, itstep, it0, nx1342, nx1343, nx1363, nx1365, o1248]⟩
theorem ok1343 : ∃ i j : ℕ, next^[i] 1343 = next^[j] 1 := by
  exact ⟨3, 248, by rw [itstep, itstep, itstep, it0, nx1343, nx1363, nx1365, o1248]⟩
theorem ok1344 : ∃ i j : ℕ, next^[i] 1344 = next^[j] 1 := by
  exact ⟨1, 247, by rw [itstep, it0, nx1344, o1247]⟩
theorem ok1345 : ∃ i j : ℕ, next^[i] 1345 = next^[j] 1 := by
  exact ⟨0, 245, by rw [it0, o1245]⟩
theorem ok1346 : ∃ i j : ℕ, next^[i] 1346 = next^[j] 1 := by
  exact ⟨2, 246, by rw [itstep, itstep, it0, nx1346, nx1357, o1246]⟩
theorem ok1347 : ∃ i j : ℕ, next^[i] 1347 = next^[j] 1 := by
  exact ⟨4, 248, by rw [itstep, itstep, itstep, itstep, it0, nx1347, nx1355, nx1363, nx1365, o1248]⟩
theorem ok1348 : ∃ i j : ℕ, next^[i] 1348 = next^[j] 1 := by
  exact ⟨5, 250, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1348, nx1353, nx1367, nx1377, nx1379, o1250]⟩
theorem ok1349 : ∃ i j : ℕ, next^[i] 1349 = next^[j] 1 := by
  exact ⟨5, 248, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1349, nx1351, nx1355, nx1363, nx1365, o1248]⟩
theorem ok1350 : ∃ i j : ℕ, next^[i] 1350 = next^[j] 1 := by
  exact ⟨5, 248, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1350, nx1351, nx1355, nx1363, nx1365, o1248]⟩
theorem ok1351 : ∃ i j : ℕ, next^[i] 1351 = next^[j] 1 := by
  exact ⟨4, 248, by rw [itstep, itstep, itstep, itstep, it0, nx1351, nx1355, nx1363, nx1365, o1248]⟩
theorem ok1352 : ∃ i j : ℕ, next^[i] 1352 = next^[j] 1 := by
  exact ⟨5, 250, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1352, nx1353, nx1367, nx1377, nx1379, o1250]⟩
theorem ok1353 : ∃ i j : ℕ, next^[i] 1353 = next^[j] 1 := by
  exact ⟨4, 250, by rw [itstep, itstep, itstep, itstep, it0, nx1353, nx1367, nx1377, nx1379, o1250]⟩
theorem ok1354 : ∃ i j : ℕ, next^[i] 1354 = next^[j] 1 := by
  exact ⟨2, 248, by rw [itstep, itstep, it0, nx1354, nx1365, o1248]⟩
theorem ok1355 : ∃ i j : ℕ, next^[i] 1355 = next^[j] 1 := by
  exact ⟨3, 248, by rw [itstep, itstep, itstep, it0, nx1355, nx1363, nx1365, o1248]⟩
theorem ok1356 : ∃ i j : ℕ, next^[i] 1356 = next^[j] 1 := by
  exact ⟨1, 247, by rw [itstep, it0, nx1356, o1247]⟩
theorem ok1357 : ∃ i j : ℕ, next^[i] 1357 = next^[j] 1 := by
  exact ⟨1, 246, by rw [itstep, it0, nx1357, o1246]⟩
theorem ok1358 : ∃ i j : ℕ, next^[i] 1358 = next^[j] 1 := by
  exact ⟨3, 248, by rw [itstep, itstep, itstep, it0, nx1358, nx1363, nx1365, o1248]⟩
theorem ok1359 : ∃ i j : ℕ, next^[i] 1359 = next^[j] 1 := by
  exact ⟨0, 246, by rw [it0, o1246]⟩
theorem ok1360 : ∃ i j : ℕ, next^[i] 1360 = next^[j] 1 := by
  exact ⟨21, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1360, nx1371, nx1385, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1361 : ∃ i j : ℕ, next^[i] 1361 = next^[j] 1 := by
  exact ⟨0, 247, by rw [it0, o1247]⟩
theorem ok1362 : ∃ i j : ℕ, next^[i] 1362 = next^[j] 1 := by
  exact ⟨4, 250, by rw [itstep, itstep, itstep, itstep, it0, nx1362, nx1367, nx1377, nx1379, o1250]⟩
theorem ok1363 : ∃ i j : ℕ, next^[i] 1363 = next^[j] 1 := by
  exact ⟨2, 248, by rw [itstep, itstep, it0, nx1363, nx1365, o1248]⟩
theorem ok1364 : ∃ i j : ℕ, next^[i] 1364 = next^[j] 1 := by
  exact ⟨2, 248, by rw [itstep, itstep, it0, nx1364, nx1365, o1248]⟩
theorem ok1365 : ∃ i j : ℕ, next^[i] 1365 = next^[j] 1 := by
  exact ⟨1, 248, by rw [itstep, it0, nx1365, o1248]⟩
theorem ok1366 : ∃ i j : ℕ, next^[i] 1366 = next^[j] 1 := by
  exact ⟨4, 250, by rw [itstep, itstep, itstep, itstep, it0, nx1366, nx1367, nx1377, nx1379, o1250]⟩
theorem ok1367 : ∃ i j : ℕ, next^[i] 1367 = next^[j] 1 := by
  exact ⟨3, 250, by rw [itstep, itstep, itstep, it0, nx1367, nx1377, nx1379, o1250]⟩
theorem ok1368 : ∃ i j : ℕ, next^[i] 1368 = next^[j] 1 := by
  exact ⟨4, 250, by rw [itstep, itstep, itstep, itstep, it0, nx1368, nx1375, nx1377, nx1379, o1250]⟩
theorem ok1369 : ∃ i j : ℕ, next^[i] 1369 = next^[j] 1 := by
  exact ⟨0, 248, by rw [it0, o1248]⟩
theorem ok1370 : ∃ i j : ℕ, next^[i] 1370 = next^[j] 1 := by
  exact ⟨21, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1370, nx1371, nx1385, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1371 : ∃ i j : ℕ, next^[i] 1371 = next^[j] 1 := by
  exact ⟨20, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1371, nx1385, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1372 : ∃ i j : ℕ, next^[i] 1372 = next^[j] 1 := by
  exact ⟨20, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1372, nx1383, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1373 : ∃ i j : ℕ, next^[i] 1373 = next^[j] 1 := by
  exact ⟨0, 249, by rw [it0, o1249]⟩
theorem ok1374 : ∃ i j : ℕ, next^[i] 1374 = next^[j] 1 := by
  exact ⟨2, 250, by rw [itstep, itstep, it0, nx1374, nx1379, o1250]⟩
theorem ok1375 : ∃ i j : ℕ, next^[i] 1375 = next^[j] 1 := by
  exact ⟨3, 250, by rw [itstep, itstep, itstep, it0, nx1375, nx1377, nx1379, o1250]⟩
theorem ok1376 : ∃ i j : ℕ, next^[i] 1376 = next^[j] 1 := by
  exact ⟨3, 250, by rw [itstep, itstep, itstep, it0, nx1376, nx1377, nx1379, o1250]⟩
theorem ok1377 : ∃ i j : ℕ, next^[i] 1377 = next^[j] 1 := by
  exact ⟨2, 250, by rw [itstep, itstep, it0, nx1377, nx1379, o1250]⟩
theorem ok1378 : ∃ i j : ℕ, next^[i] 1378 = next^[j] 1 := by
  exact ⟨20, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1378, nx1383, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1379 : ∃ i j : ℕ, next^[i] 1379 = next^[j] 1 := by
  exact ⟨1, 250, by rw [itstep, it0, nx1379, o1250]⟩
theorem ok1380 : ∃ i j : ℕ, next^[i] 1380 = next^[j] 1 := by
  exact ⟨16, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1380, nx1393, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1381 : ∃ i j : ℕ, next^[i] 1381 = next^[j] 1 := by
  exact ⟨0, 250, by rw [it0, o1250]⟩
theorem ok1382 : ∃ i j : ℕ, next^[i] 1382 = next^[j] 1 := by
  exact ⟨20, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1382, nx1389, nx1399, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1383 : ∃ i j : ℕ, next^[i] 1383 = next^[j] 1 := by
  exact ⟨19, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1383, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1384 : ∃ i j : ℕ, next^[i] 1384 = next^[j] 1 := by
  exact ⟨20, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1384, nx1385, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1385 : ∃ i j : ℕ, next^[i] 1385 = next^[j] 1 := by
  exact ⟨19, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1385, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1386 : ∃ i j : ℕ, next^[i] 1386 = next^[j] 1 := by
  exact ⟨19, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1386, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1387 : ∃ i j : ℕ, next^[i] 1387 = next^[j] 1 := by
  exact ⟨18, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1387, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1388 : ∃ i j : ℕ, next^[i] 1388 = next^[j] 1 := by
  exact ⟨3, 253, by rw [itstep, itstep, itstep, it0, nx1388, nx1401, nx1409, o1253]⟩
theorem ok1389 : ∃ i j : ℕ, next^[i] 1389 = next^[j] 1 := by
  exact ⟨19, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1389, nx1399, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1390 : ∃ i j : ℕ, next^[i] 1390 = next^[j] 1 := by
  exact ⟨17, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1390, nx1397, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1391 : ∃ i j : ℕ, next^[i] 1391 = next^[j] 1 := by
  exact ⟨0, 251, by rw [it0, o1251]⟩
theorem ok1392 : ∃ i j : ℕ, next^[i] 1392 = next^[j] 1 := by
  exact ⟨16, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1392, nx1393, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1393 : ∃ i j : ℕ, next^[i] 1393 = next^[j] 1 := by
  exact ⟨15, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1393, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1394 : ∃ i j : ℕ, next^[i] 1394 = next^[j] 1 := by
  exact ⟨16, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1394, nx1413, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1395 : ∃ i j : ℕ, next^[i] 1395 = next^[j] 1 := by
  exact ⟨0, 252, by rw [it0, o1252]⟩
theorem ok1396 : ∃ i j : ℕ, next^[i] 1396 = next^[j] 1 := by
  exact ⟨2, 253, by rw [itstep, itstep, it0, nx1396, nx1409, o1253]⟩
theorem ok1397 : ∃ i j : ℕ, next^[i] 1397 = next^[j] 1 := by
  exact ⟨16, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1397, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1398 : ∃ i j : ℕ, next^[i] 1398 = next^[j] 1 := by
  exact ⟨17, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1398, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1399 : ∃ i j : ℕ, next^[i] 1399 = next^[j] 1 := by
  exact ⟨18, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1399, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1400 : ∃ i j : ℕ, next^[i] 1400 = next^[j] 1 := by
  exact ⟨3, 253, by rw [itstep, itstep, itstep, it0, nx1400, nx1401, nx1409, o1253]⟩
theorem ok1401 : ∃ i j : ℕ, next^[i] 1401 = next^[j] 1 := by
  exact ⟨2, 253, by rw [itstep, itstep, it0, nx1401, nx1409, o1253]⟩
theorem ok1402 : ∃ i j : ℕ, next^[i] 1402 = next^[j] 1 := by
  exact ⟨16, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1402, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1403 : ∃ i j : ℕ, next^[i] 1403 = next^[j] 1 := by
  exact ⟨17, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1403, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1404 : ∃ i j : ℕ, next^[i] 1404 = next^[j] 1 := by
  exact ⟨2, 253, by rw [itstep, itstep, it0, nx1404, nx1409, o1253]⟩
theorem ok1405 : ∃ i j : ℕ, next^[i] 1405 = next^[j] 1 := by
  exact ⟨16, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1405, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1406 : ∃ i j : ℕ, next^[i] 1406 = next^[j] 1 := by
  exact ⟨16, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1406, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1407 : ∃ i j : ℕ, next^[i] 1407 = next^[j] 1 := by
  exact ⟨15, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1407, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1408 : ∃ i j : ℕ, next^[i] 1408 = next^[j] 1 := by
  exact ⟨16, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1408, nx1413, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1409 : ∃ i j : ℕ, next^[i] 1409 = next^[j] 1 := by
  exact ⟨1, 253, by rw [itstep, it0, nx1409, o1253]⟩
theorem ok1410 : ∃ i j : ℕ, next^[i] 1410 = next^[j] 1 := by
  exact ⟨1, 253, by rw [itstep, it0, nx1410, o1253]⟩
theorem ok1411 : ∃ i j : ℕ, next^[i] 1411 = next^[j] 1 := by
  exact ⟨0, 253, by rw [it0, o1253]⟩
theorem ok1412 : ∃ i j : ℕ, next^[i] 1412 = next^[j] 1 := by
  exact ⟨2, 254, by rw [itstep, itstep, it0, nx1412, nx1417, o1254]⟩
theorem ok1413 : ∃ i j : ℕ, next^[i] 1413 = next^[j] 1 := by
  exact ⟨15, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1413, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1414 : ∃ i j : ℕ, next^[i] 1414 = next^[j] 1 := by
  exact ⟨15, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1414, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1415 : ∃ i j : ℕ, next^[i] 1415 = next^[j] 1 := by
  exact ⟨14, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1415, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1416 : ∃ i j : ℕ, next^[i] 1416 = next^[j] 1 := by
  exact ⟨1, 255, by rw [itstep, it0, nx1416, o1255]⟩
theorem ok1417 : ∃ i j : ℕ, next^[i] 1417 = next^[j] 1 := by
  exact ⟨1, 254, by rw [itstep, it0, nx1417, o1254]⟩
theorem ok1418 : ∃ i j : ℕ, next^[i] 1418 = next^[j] 1 := by
  exact ⟨14, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1418, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1419 : ∃ i j : ℕ, next^[i] 1419 = next^[j] 1 := by
  exact ⟨0, 254, by rw [it0, o1254]⟩
theorem ok1420 : ∃ i j : ℕ, next^[i] 1420 = next^[j] 1 := by
  exact ⟨1, 255, by rw [itstep, it0, nx1420, o1255]⟩
theorem ok1421 : ∃ i j : ℕ, next^[i] 1421 = next^[j] 1 := by
  exact ⟨0, 255, by rw [it0, o1255]⟩
theorem ok1422 : ∃ i j : ℕ, next^[i] 1422 = next^[j] 1 := by
  exact ⟨2, 256, by rw [itstep, itstep, it0, nx1422, nx1427, o1256]⟩
theorem ok1423 : ∃ i j : ℕ, next^[i] 1423 = next^[j] 1 := by
  exact ⟨13, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1423, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1424 : ∃ i j : ℕ, next^[i] 1424 = next^[j] 1 := by
  exact ⟨13, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1424, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1425 : ∃ i j : ℕ, next^[i] 1425 = next^[j] 1 := by
  exact ⟨12, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1425, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1426 : ∃ i j : ℕ, next^[i] 1426 = next^[j] 1 := by
  exact ⟨1, 257, by rw [itstep, it0, nx1426, o1257]⟩
theorem ok1427 : ∃ i j : ℕ, next^[i] 1427 = next^[j] 1 := by
  exact ⟨1, 256, by rw [itstep, it0, nx1427, o1256]⟩
theorem ok1428 : ∃ i j : ℕ, next^[i] 1428 = next^[j] 1 := by
  exact ⟨12, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1428, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1429 : ∃ i j : ℕ, next^[i] 1429 = next^[j] 1 := by
  exact ⟨0, 256, by rw [it0, o1256]⟩
theorem ok1430 : ∃ i j : ℕ, next^[i] 1430 = next^[j] 1 := by
  exact ⟨3, 259, by rw [itstep, itstep, itstep, it0, nx1430, nx1437, nx1453, o1259]⟩
theorem ok1431 : ∃ i j : ℕ, next^[i] 1431 = next^[j] 1 := by
  exact ⟨0, 257, by rw [it0, o1257]⟩
theorem ok1432 : ∃ i j : ℕ, next^[i] 1432 = next^[j] 1 := by
  exact ⟨12, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1432, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1433 : ∃ i j : ℕ, next^[i] 1433 = next^[j] 1 := by
  exact ⟨11, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1433, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1434 : ∃ i j : ℕ, next^[i] 1434 = next^[j] 1 := by
  exact ⟨1, 260, by rw [itstep, it0, nx1434, o1260]⟩
theorem ok1435 : ∃ i j : ℕ, next^[i] 1435 = next^[j] 1 := by
  exact ⟨0, 258, by rw [it0, o1258]⟩
theorem ok1436 : ∃ i j : ℕ, next^[i] 1436 = next^[j] 1 := by
  exact ⟨5, 262, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1436, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1437 : ∃ i j : ℕ, next^[i] 1437 = next^[j] 1 := by
  exact ⟨2, 259, by rw [itstep, itstep, it0, nx1437, nx1453, o1259]⟩
theorem ok1438 : ∃ i j : ℕ, next^[i] 1438 = next^[j] 1 := by
  exact ⟨6, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1438, nx1451, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1439 : ∃ i j : ℕ, next^[i] 1439 = next^[j] 1 := by
  exact ⟨7, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1439, nx1449, nx1451, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1440 : ∃ i j : ℕ, next^[i] 1440 = next^[j] 1 := by
  exact ⟨6, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1440, nx1447, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1441 : ∃ i j : ℕ, next^[i] 1441 = next^[j] 1 := by
  exact ⟨7, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1441, nx1445, nx1447, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1442 : ∃ i j : ℕ, next^[i] 1442 = next^[j] 1 := by
  exact ⟨7, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1442, nx1443, nx1451, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1443 : ∃ i j : ℕ, next^[i] 1443 = next^[j] 1 := by
  exact ⟨6, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1443, nx1451, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1444 : ∃ i j : ℕ, next^[i] 1444 = next^[j] 1 := by
  exact ⟨7, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1444, nx1449, nx1451, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1445 : ∃ i j : ℕ, next^[i] 1445 = next^[j] 1 := by
  exact ⟨6, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1445, nx1447, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1446 : ∃ i j : ℕ, next^[i] 1446 = next^[j] 1 := by
  exact ⟨6, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1446, nx1447, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1447 : ∃ i j : ℕ, next^[i] 1447 = next^[j] 1 := by
  exact ⟨5, 262, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1447, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1448 : ∃ i j : ℕ, next^[i] 1448 = next^[j] 1 := by
  exact ⟨2, 259, by rw [itstep, itstep, it0, nx1448, nx1453, o1259]⟩
theorem ok1449 : ∃ i j : ℕ, next^[i] 1449 = next^[j] 1 := by
  exact ⟨6, 262, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1449, nx1451, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1450 : ∃ i j : ℕ, next^[i] 1450 = next^[j] 1 := by
  exact ⟨1, 259, by rw [itstep, it0, nx1450, o1259]⟩
theorem ok1451 : ∃ i j : ℕ, next^[i] 1451 = next^[j] 1 := by
  exact ⟨5, 262, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1451, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1452 : ∃ i j : ℕ, next^[i] 1452 = next^[j] 1 := by
  exact ⟨2, 259, by rw [itstep, itstep, it0, nx1452, nx1453, o1259]⟩
theorem ok1453 : ∃ i j : ℕ, next^[i] 1453 = next^[j] 1 := by
  exact ⟨1, 259, by rw [itstep, it0, nx1453, o1259]⟩
theorem ok1454 : ∃ i j : ℕ, next^[i] 1454 = next^[j] 1 := by
  exact ⟨5, 262, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1454, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1455 : ∃ i j : ℕ, next^[i] 1455 = next^[j] 1 := by
  exact ⟨4, 262, by rw [itstep, itstep, itstep, itstep, it0, nx1455, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1456 : ∃ i j : ℕ, next^[i] 1456 = next^[j] 1 := by
  exact ⟨11, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1456, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1457 : ∃ i j : ℕ, next^[i] 1457 = next^[j] 1 := by
  exact ⟨0, 259, by rw [it0, o1259]⟩
theorem ok1458 : ∃ i j : ℕ, next^[i] 1458 = next^[j] 1 := by
  exact ⟨1, 262, by rw [itstep, it0, nx1458, o1262]⟩
theorem ok1459 : ∃ i j : ℕ, next^[i] 1459 = next^[j] 1 := by
  exact ⟨0, 260, by rw [it0, o1260]⟩
theorem ok1460 : ∃ i j : ℕ, next^[i] 1460 = next^[j] 1 := by
  exact ⟨9, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1460, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1461 : ∃ i j : ℕ, next^[i] 1461 = next^[j] 1 := by
  exact ⟨10, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1461, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1462 : ∃ i j : ℕ, next^[i] 1462 = next^[j] 1 := by
  exact ⟨2, 262, by rw [itstep, itstep, it0, nx1462, nx1467, o1262]⟩
theorem ok1463 : ∃ i j : ℕ, next^[i] 1463 = next^[j] 1 := by
  exact ⟨3, 262, by rw [itstep, itstep, itstep, it0, nx1463, nx1465, nx1467, o1262]⟩
theorem ok1464 : ∃ i j : ℕ, next^[i] 1464 = next^[j] 1 := by
  exact ⟨10, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1464, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1465 : ∃ i j : ℕ, next^[i] 1465 = next^[j] 1 := by
  exact ⟨2, 262, by rw [itstep, itstep, it0, nx1465, nx1467, o1262]⟩
theorem ok1466 : ∃ i j : ℕ, next^[i] 1466 = next^[j] 1 := by
  exact ⟨6, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1466, nx1477, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1467 : ∃ i j : ℕ, next^[i] 1467 = next^[j] 1 := by
  exact ⟨1, 262, by rw [itstep, it0, nx1467, o1262]⟩
theorem ok1468 : ∃ i j : ℕ, next^[i] 1468 = next^[j] 1 := by
  exact ⟨1, 261, by rw [itstep, it0, nx1468, o1261]⟩
theorem ok1469 : ∃ i j : ℕ, next^[i] 1469 = next^[j] 1 := by
  exact ⟨9, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1469, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1470 : ∃ i j : ℕ, next^[i] 1470 = next^[j] 1 := by
  exact ⟨7, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1470, nx1481, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1471 : ∃ i j : ℕ, next^[i] 1471 = next^[j] 1 := by
  exact ⟨8, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1471, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1472 : ∃ i j : ℕ, next^[i] 1472 = next^[j] 1 := by
  exact ⟨6, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1472, nx1477, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1473 : ∃ i j : ℕ, next^[i] 1473 = next^[j] 1 := by
  exact ⟨0, 261, by rw [it0, o1261]⟩
theorem ok1474 : ∃ i j : ℕ, next^[i] 1474 = next^[j] 1 := by
  exact ⟨1, 262, by rw [itstep, it0, nx1474, o1262]⟩
theorem ok1475 : ∃ i j : ℕ, next^[i] 1475 = next^[j] 1 := by
  exact ⟨0, 262, by rw [it0, o1262]⟩
theorem ok1476 : ∃ i j : ℕ, next^[i] 1476 = next^[j] 1 := by
  exact ⟨4, 265, by rw [itstep, itstep, itstep, itstep, it0, nx1476, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1477 : ∃ i j : ℕ, next^[i] 1477 = next^[j] 1 := by
  exact ⟨5, 265, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1477, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1478 : ∃ i j : ℕ, next^[i] 1478 = next^[j] 1 := by
  exact ⟨6, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1478, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1479 : ∃ i j : ℕ, next^[i] 1479 = next^[j] 1 := by
  exact ⟨7, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1479, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1480 : ∃ i j : ℕ, next^[i] 1480 = next^[j] 1 := by
  exact ⟨7, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1480, nx1481, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1481 : ∃ i j : ℕ, next^[i] 1481 = next^[j] 1 := by
  exact ⟨6, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1481, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1482 : ∃ i j : ℕ, next^[i] 1482 = next^[j] 1 := by
  exact ⟨7, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1482, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1483 : ∃ i j : ℕ, next^[i] 1483 = next^[j] 1 := by
  exact ⟨6, 265, by rw [itstep, itstep, itstep, itstep, itstep, itstep, it0, nx1483, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1484 : ∃ i j : ℕ, next^[i] 1484 = next^[j] 1 := by
  exact ⟨4, 265, by rw [itstep, itstep, itstep, itstep, it0, nx1484, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1485 : ∃ i j : ℕ, next^[i] 1485 = next^[j] 1 := by
  exact ⟨5, 265, by rw [itstep, itstep, itstep, itstep, itstep, it0, nx1485, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1486 : ∃ i j : ℕ, next^[i] 1486 = next^[j] 1 := by
  exact ⟨1, 263, by rw [itstep, it0, nx1486, o1263]⟩
theorem ok1487 : ∃ i j : ℕ, next^[i] 1487 = next^[j] 1 := by
  exact ⟨4, 265, by rw [itstep, itstep, itstep, itstep, it0, nx1487, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1488 : ∃ i j : ℕ, next^[i] 1488 = next^[j] 1 := by
  exact ⟨3, 265, by rw [itstep, itstep, itstep, it0, nx1488, nx1505, nx1507, o1265]⟩
theorem ok1489 : ∃ i j : ℕ, next^[i] 1489 = next^[j] 1 := by
  exact ⟨3, 265, by rw [itstep, itstep, itstep, it0, nx1489, nx1503, nx1507, o1265]⟩
theorem ok1490 : ∃ i j : ℕ, next^[i] 1490 = next^[j] 1 := by
  exact ⟨4, 265, by rw [itstep, itstep, itstep, itstep, it0, nx1490, nx1501, nx1505, nx1507, o1265]⟩
theorem ok1491 : ∃ i j : ℕ, next^[i] 1491 = next^[j] 1 := by
  exact ⟨0, 263, by rw [it0, o1263]⟩
theorem ok1492 : ∃ i j : ℕ, next^[i] 1492 = next^[j] 1 := by
  exact ⟨2, 264, by rw [itstep, itstep, it0, nx1492, nx1497, o1264]⟩
theorem ok1493 : ∃ i j : ℕ, next^[i] 1493 = next^[j] 1 := by
  exact ⟨4, 265, by rw [itstep, itstep, itstep, itstep, it0, nx1493, nx1495, nx1503, nx1507, o1265]⟩
theorem ok1494 : ∃ i j : ℕ, next^[i] 1494 = next^[j] 1 := by
  exact ⟨4, 265, by rw [itstep, itstep, itstep, itstep, it0, nx1494, nx1495, nx1503, nx1507, o1265]⟩
theorem ok1495 : ∃ i j : ℕ, next^[i] 1495 = next^[j] 1 := by
  exact ⟨3, 265, by rw [itstep, itstep, itstep, it0, nx1495, nx1503, nx1507, o1265]⟩
theorem ok1496 : ∃ i j : ℕ, next^[i] 1496 = next^[j] 1 := by
  exact ⟨4, 265, by rw [itstep, itstep, itstep, itstep, it0, nx1496, nx1501, nx1505, nx1507, o1265]⟩
theorem ok1497 : ∃ i j : ℕ, next^[i] 1497 = next^[j] 1 := by
  exact ⟨1, 264, by rw [itstep, it0, nx1497, o1264]⟩
theorem ok1498 : ∃ i j : ℕ, next^[i] 1498 = next^[j] 1 := by
  exact ⟨3, 267, by rw [itstep, itstep, itstep, it0, nx1498, nx1511, nx1525, o1267]⟩
theorem ok1499 : ∃ i j : ℕ, next^[i] 1499 = next^[j] 1 := by
  exact ⟨0, 264, by rw [it0, o1264]⟩
theorem ok1500 : ∃ i j : ℕ, next^[i] 1500 = next^[j] 1 := by
  exact ⟨2, 265, by rw [itstep, itstep, it0, nx1500, nx1507, o1265]⟩

def H1 : Prop := ∀ s : ℕ, 1500 < s → Odd s → ∃ i j : ℕ, next^[i] s = next^[j] 1

def H2 : Prop := ∀ s : ℕ, 1500 < s → Even s → ∃ i j : ℕ, next^[i] s = next^[j] 1

theorem finite : ∀ s : ℕ, 1 ≤ s → s ≤ 1500 → ∃ i j : ℕ, next^[i] s = next^[j] 1 := by
  intro s h1 h2
  interval_cases s
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
  · exact ok39
  · exact ok40
  · exact ok41
  · exact ok42
  · exact ok43
  · exact ok44
  · exact ok45
  · exact ok46
  · exact ok47
  · exact ok48
  · exact ok49
  · exact ok50
  · exact ok51
  · exact ok52
  · exact ok53
  · exact ok54
  · exact ok55
  · exact ok56
  · exact ok57
  · exact ok58
  · exact ok59
  · exact ok60
  · exact ok61
  · exact ok62
  · exact ok63
  · exact ok64
  · exact ok65
  · exact ok66
  · exact ok67
  · exact ok68
  · exact ok69
  · exact ok70
  · exact ok71
  · exact ok72
  · exact ok73
  · exact ok74
  · exact ok75
  · exact ok76
  · exact ok77
  · exact ok78
  · exact ok79
  · exact ok80
  · exact ok81
  · exact ok82
  · exact ok83
  · exact ok84
  · exact ok85
  · exact ok86
  · exact ok87
  · exact ok88
  · exact ok89
  · exact ok90
  · exact ok91
  · exact ok92
  · exact ok93
  · exact ok94
  · exact ok95
  · exact ok96
  · exact ok97
  · exact ok98
  · exact ok99
  · exact ok100
  · exact ok101
  · exact ok102
  · exact ok103
  · exact ok104
  · exact ok105
  · exact ok106
  · exact ok107
  · exact ok108
  · exact ok109
  · exact ok110
  · exact ok111
  · exact ok112
  · exact ok113
  · exact ok114
  · exact ok115
  · exact ok116
  · exact ok117
  · exact ok118
  · exact ok119
  · exact ok120
  · exact ok121
  · exact ok122
  · exact ok123
  · exact ok124
  · exact ok125
  · exact ok126
  · exact ok127
  · exact ok128
  · exact ok129
  · exact ok130
  · exact ok131
  · exact ok132
  · exact ok133
  · exact ok134
  · exact ok135
  · exact ok136
  · exact ok137
  · exact ok138
  · exact ok139
  · exact ok140
  · exact ok141
  · exact ok142
  · exact ok143
  · exact ok144
  · exact ok145
  · exact ok146
  · exact ok147
  · exact ok148
  · exact ok149
  · exact ok150
  · exact ok151
  · exact ok152
  · exact ok153
  · exact ok154
  · exact ok155
  · exact ok156
  · exact ok157
  · exact ok158
  · exact ok159
  · exact ok160
  · exact ok161
  · exact ok162
  · exact ok163
  · exact ok164
  · exact ok165
  · exact ok166
  · exact ok167
  · exact ok168
  · exact ok169
  · exact ok170
  · exact ok171
  · exact ok172
  · exact ok173
  · exact ok174
  · exact ok175
  · exact ok176
  · exact ok177
  · exact ok178
  · exact ok179
  · exact ok180
  · exact ok181
  · exact ok182
  · exact ok183
  · exact ok184
  · exact ok185
  · exact ok186
  · exact ok187
  · exact ok188
  · exact ok189
  · exact ok190
  · exact ok191
  · exact ok192
  · exact ok193
  · exact ok194
  · exact ok195
  · exact ok196
  · exact ok197
  · exact ok198
  · exact ok199
  · exact ok200
  · exact ok201
  · exact ok202
  · exact ok203
  · exact ok204
  · exact ok205
  · exact ok206
  · exact ok207
  · exact ok208
  · exact ok209
  · exact ok210
  · exact ok211
  · exact ok212
  · exact ok213
  · exact ok214
  · exact ok215
  · exact ok216
  · exact ok217
  · exact ok218
  · exact ok219
  · exact ok220
  · exact ok221
  · exact ok222
  · exact ok223
  · exact ok224
  · exact ok225
  · exact ok226
  · exact ok227
  · exact ok228
  · exact ok229
  · exact ok230
  · exact ok231
  · exact ok232
  · exact ok233
  · exact ok234
  · exact ok235
  · exact ok236
  · exact ok237
  · exact ok238
  · exact ok239
  · exact ok240
  · exact ok241
  · exact ok242
  · exact ok243
  · exact ok244
  · exact ok245
  · exact ok246
  · exact ok247
  · exact ok248
  · exact ok249
  · exact ok250
  · exact ok251
  · exact ok252
  · exact ok253
  · exact ok254
  · exact ok255
  · exact ok256
  · exact ok257
  · exact ok258
  · exact ok259
  · exact ok260
  · exact ok261
  · exact ok262
  · exact ok263
  · exact ok264
  · exact ok265
  · exact ok266
  · exact ok267
  · exact ok268
  · exact ok269
  · exact ok270
  · exact ok271
  · exact ok272
  · exact ok273
  · exact ok274
  · exact ok275
  · exact ok276
  · exact ok277
  · exact ok278
  · exact ok279
  · exact ok280
  · exact ok281
  · exact ok282
  · exact ok283
  · exact ok284
  · exact ok285
  · exact ok286
  · exact ok287
  · exact ok288
  · exact ok289
  · exact ok290
  · exact ok291
  · exact ok292
  · exact ok293
  · exact ok294
  · exact ok295
  · exact ok296
  · exact ok297
  · exact ok298
  · exact ok299
  · exact ok300
  · exact ok301
  · exact ok302
  · exact ok303
  · exact ok304
  · exact ok305
  · exact ok306
  · exact ok307
  · exact ok308
  · exact ok309
  · exact ok310
  · exact ok311
  · exact ok312
  · exact ok313
  · exact ok314
  · exact ok315
  · exact ok316
  · exact ok317
  · exact ok318
  · exact ok319
  · exact ok320
  · exact ok321
  · exact ok322
  · exact ok323
  · exact ok324
  · exact ok325
  · exact ok326
  · exact ok327
  · exact ok328
  · exact ok329
  · exact ok330
  · exact ok331
  · exact ok332
  · exact ok333
  · exact ok334
  · exact ok335
  · exact ok336
  · exact ok337
  · exact ok338
  · exact ok339
  · exact ok340
  · exact ok341
  · exact ok342
  · exact ok343
  · exact ok344
  · exact ok345
  · exact ok346
  · exact ok347
  · exact ok348
  · exact ok349
  · exact ok350
  · exact ok351
  · exact ok352
  · exact ok353
  · exact ok354
  · exact ok355
  · exact ok356
  · exact ok357
  · exact ok358
  · exact ok359
  · exact ok360
  · exact ok361
  · exact ok362
  · exact ok363
  · exact ok364
  · exact ok365
  · exact ok366
  · exact ok367
  · exact ok368
  · exact ok369
  · exact ok370
  · exact ok371
  · exact ok372
  · exact ok373
  · exact ok374
  · exact ok375
  · exact ok376
  · exact ok377
  · exact ok378
  · exact ok379
  · exact ok380
  · exact ok381
  · exact ok382
  · exact ok383
  · exact ok384
  · exact ok385
  · exact ok386
  · exact ok387
  · exact ok388
  · exact ok389
  · exact ok390
  · exact ok391
  · exact ok392
  · exact ok393
  · exact ok394
  · exact ok395
  · exact ok396
  · exact ok397
  · exact ok398
  · exact ok399
  · exact ok400
  · exact ok401
  · exact ok402
  · exact ok403
  · exact ok404
  · exact ok405
  · exact ok406
  · exact ok407
  · exact ok408
  · exact ok409
  · exact ok410
  · exact ok411
  · exact ok412
  · exact ok413
  · exact ok414
  · exact ok415
  · exact ok416
  · exact ok417
  · exact ok418
  · exact ok419
  · exact ok420
  · exact ok421
  · exact ok422
  · exact ok423
  · exact ok424
  · exact ok425
  · exact ok426
  · exact ok427
  · exact ok428
  · exact ok429
  · exact ok430
  · exact ok431
  · exact ok432
  · exact ok433
  · exact ok434
  · exact ok435
  · exact ok436
  · exact ok437
  · exact ok438
  · exact ok439
  · exact ok440
  · exact ok441
  · exact ok442
  · exact ok443
  · exact ok444
  · exact ok445
  · exact ok446
  · exact ok447
  · exact ok448
  · exact ok449
  · exact ok450
  · exact ok451
  · exact ok452
  · exact ok453
  · exact ok454
  · exact ok455
  · exact ok456
  · exact ok457
  · exact ok458
  · exact ok459
  · exact ok460
  · exact ok461
  · exact ok462
  · exact ok463
  · exact ok464
  · exact ok465
  · exact ok466
  · exact ok467
  · exact ok468
  · exact ok469
  · exact ok470
  · exact ok471
  · exact ok472
  · exact ok473
  · exact ok474
  · exact ok475
  · exact ok476
  · exact ok477
  · exact ok478
  · exact ok479
  · exact ok480
  · exact ok481
  · exact ok482
  · exact ok483
  · exact ok484
  · exact ok485
  · exact ok486
  · exact ok487
  · exact ok488
  · exact ok489
  · exact ok490
  · exact ok491
  · exact ok492
  · exact ok493
  · exact ok494
  · exact ok495
  · exact ok496
  · exact ok497
  · exact ok498
  · exact ok499
  · exact ok500
  · exact ok501
  · exact ok502
  · exact ok503
  · exact ok504
  · exact ok505
  · exact ok506
  · exact ok507
  · exact ok508
  · exact ok509
  · exact ok510
  · exact ok511
  · exact ok512
  · exact ok513
  · exact ok514
  · exact ok515
  · exact ok516
  · exact ok517
  · exact ok518
  · exact ok519
  · exact ok520
  · exact ok521
  · exact ok522
  · exact ok523
  · exact ok524
  · exact ok525
  · exact ok526
  · exact ok527
  · exact ok528
  · exact ok529
  · exact ok530
  · exact ok531
  · exact ok532
  · exact ok533
  · exact ok534
  · exact ok535
  · exact ok536
  · exact ok537
  · exact ok538
  · exact ok539
  · exact ok540
  · exact ok541
  · exact ok542
  · exact ok543
  · exact ok544
  · exact ok545
  · exact ok546
  · exact ok547
  · exact ok548
  · exact ok549
  · exact ok550
  · exact ok551
  · exact ok552
  · exact ok553
  · exact ok554
  · exact ok555
  · exact ok556
  · exact ok557
  · exact ok558
  · exact ok559
  · exact ok560
  · exact ok561
  · exact ok562
  · exact ok563
  · exact ok564
  · exact ok565
  · exact ok566
  · exact ok567
  · exact ok568
  · exact ok569
  · exact ok570
  · exact ok571
  · exact ok572
  · exact ok573
  · exact ok574
  · exact ok575
  · exact ok576
  · exact ok577
  · exact ok578
  · exact ok579
  · exact ok580
  · exact ok581
  · exact ok582
  · exact ok583
  · exact ok584
  · exact ok585
  · exact ok586
  · exact ok587
  · exact ok588
  · exact ok589
  · exact ok590
  · exact ok591
  · exact ok592
  · exact ok593
  · exact ok594
  · exact ok595
  · exact ok596
  · exact ok597
  · exact ok598
  · exact ok599
  · exact ok600
  · exact ok601
  · exact ok602
  · exact ok603
  · exact ok604
  · exact ok605
  · exact ok606
  · exact ok607
  · exact ok608
  · exact ok609
  · exact ok610
  · exact ok611
  · exact ok612
  · exact ok613
  · exact ok614
  · exact ok615
  · exact ok616
  · exact ok617
  · exact ok618
  · exact ok619
  · exact ok620
  · exact ok621
  · exact ok622
  · exact ok623
  · exact ok624
  · exact ok625
  · exact ok626
  · exact ok627
  · exact ok628
  · exact ok629
  · exact ok630
  · exact ok631
  · exact ok632
  · exact ok633
  · exact ok634
  · exact ok635
  · exact ok636
  · exact ok637
  · exact ok638
  · exact ok639
  · exact ok640
  · exact ok641
  · exact ok642
  · exact ok643
  · exact ok644
  · exact ok645
  · exact ok646
  · exact ok647
  · exact ok648
  · exact ok649
  · exact ok650
  · exact ok651
  · exact ok652
  · exact ok653
  · exact ok654
  · exact ok655
  · exact ok656
  · exact ok657
  · exact ok658
  · exact ok659
  · exact ok660
  · exact ok661
  · exact ok662
  · exact ok663
  · exact ok664
  · exact ok665
  · exact ok666
  · exact ok667
  · exact ok668
  · exact ok669
  · exact ok670
  · exact ok671
  · exact ok672
  · exact ok673
  · exact ok674
  · exact ok675
  · exact ok676
  · exact ok677
  · exact ok678
  · exact ok679
  · exact ok680
  · exact ok681
  · exact ok682
  · exact ok683
  · exact ok684
  · exact ok685
  · exact ok686
  · exact ok687
  · exact ok688
  · exact ok689
  · exact ok690
  · exact ok691
  · exact ok692
  · exact ok693
  · exact ok694
  · exact ok695
  · exact ok696
  · exact ok697
  · exact ok698
  · exact ok699
  · exact ok700
  · exact ok701
  · exact ok702
  · exact ok703
  · exact ok704
  · exact ok705
  · exact ok706
  · exact ok707
  · exact ok708
  · exact ok709
  · exact ok710
  · exact ok711
  · exact ok712
  · exact ok713
  · exact ok714
  · exact ok715
  · exact ok716
  · exact ok717
  · exact ok718
  · exact ok719
  · exact ok720
  · exact ok721
  · exact ok722
  · exact ok723
  · exact ok724
  · exact ok725
  · exact ok726
  · exact ok727
  · exact ok728
  · exact ok729
  · exact ok730
  · exact ok731
  · exact ok732
  · exact ok733
  · exact ok734
  · exact ok735
  · exact ok736
  · exact ok737
  · exact ok738
  · exact ok739
  · exact ok740
  · exact ok741
  · exact ok742
  · exact ok743
  · exact ok744
  · exact ok745
  · exact ok746
  · exact ok747
  · exact ok748
  · exact ok749
  · exact ok750
  · exact ok751
  · exact ok752
  · exact ok753
  · exact ok754
  · exact ok755
  · exact ok756
  · exact ok757
  · exact ok758
  · exact ok759
  · exact ok760
  · exact ok761
  · exact ok762
  · exact ok763
  · exact ok764
  · exact ok765
  · exact ok766
  · exact ok767
  · exact ok768
  · exact ok769
  · exact ok770
  · exact ok771
  · exact ok772
  · exact ok773
  · exact ok774
  · exact ok775
  · exact ok776
  · exact ok777
  · exact ok778
  · exact ok779
  · exact ok780
  · exact ok781
  · exact ok782
  · exact ok783
  · exact ok784
  · exact ok785
  · exact ok786
  · exact ok787
  · exact ok788
  · exact ok789
  · exact ok790
  · exact ok791
  · exact ok792
  · exact ok793
  · exact ok794
  · exact ok795
  · exact ok796
  · exact ok797
  · exact ok798
  · exact ok799
  · exact ok800
  · exact ok801
  · exact ok802
  · exact ok803
  · exact ok804
  · exact ok805
  · exact ok806
  · exact ok807
  · exact ok808
  · exact ok809
  · exact ok810
  · exact ok811
  · exact ok812
  · exact ok813
  · exact ok814
  · exact ok815
  · exact ok816
  · exact ok817
  · exact ok818
  · exact ok819
  · exact ok820
  · exact ok821
  · exact ok822
  · exact ok823
  · exact ok824
  · exact ok825
  · exact ok826
  · exact ok827
  · exact ok828
  · exact ok829
  · exact ok830
  · exact ok831
  · exact ok832
  · exact ok833
  · exact ok834
  · exact ok835
  · exact ok836
  · exact ok837
  · exact ok838
  · exact ok839
  · exact ok840
  · exact ok841
  · exact ok842
  · exact ok843
  · exact ok844
  · exact ok845
  · exact ok846
  · exact ok847
  · exact ok848
  · exact ok849
  · exact ok850
  · exact ok851
  · exact ok852
  · exact ok853
  · exact ok854
  · exact ok855
  · exact ok856
  · exact ok857
  · exact ok858
  · exact ok859
  · exact ok860
  · exact ok861
  · exact ok862
  · exact ok863
  · exact ok864
  · exact ok865
  · exact ok866
  · exact ok867
  · exact ok868
  · exact ok869
  · exact ok870
  · exact ok871
  · exact ok872
  · exact ok873
  · exact ok874
  · exact ok875
  · exact ok876
  · exact ok877
  · exact ok878
  · exact ok879
  · exact ok880
  · exact ok881
  · exact ok882
  · exact ok883
  · exact ok884
  · exact ok885
  · exact ok886
  · exact ok887
  · exact ok888
  · exact ok889
  · exact ok890
  · exact ok891
  · exact ok892
  · exact ok893
  · exact ok894
  · exact ok895
  · exact ok896
  · exact ok897
  · exact ok898
  · exact ok899
  · exact ok900
  · exact ok901
  · exact ok902
  · exact ok903
  · exact ok904
  · exact ok905
  · exact ok906
  · exact ok907
  · exact ok908
  · exact ok909
  · exact ok910
  · exact ok911
  · exact ok912
  · exact ok913
  · exact ok914
  · exact ok915
  · exact ok916
  · exact ok917
  · exact ok918
  · exact ok919
  · exact ok920
  · exact ok921
  · exact ok922
  · exact ok923
  · exact ok924
  · exact ok925
  · exact ok926
  · exact ok927
  · exact ok928
  · exact ok929
  · exact ok930
  · exact ok931
  · exact ok932
  · exact ok933
  · exact ok934
  · exact ok935
  · exact ok936
  · exact ok937
  · exact ok938
  · exact ok939
  · exact ok940
  · exact ok941
  · exact ok942
  · exact ok943
  · exact ok944
  · exact ok945
  · exact ok946
  · exact ok947
  · exact ok948
  · exact ok949
  · exact ok950
  · exact ok951
  · exact ok952
  · exact ok953
  · exact ok954
  · exact ok955
  · exact ok956
  · exact ok957
  · exact ok958
  · exact ok959
  · exact ok960
  · exact ok961
  · exact ok962
  · exact ok963
  · exact ok964
  · exact ok965
  · exact ok966
  · exact ok967
  · exact ok968
  · exact ok969
  · exact ok970
  · exact ok971
  · exact ok972
  · exact ok973
  · exact ok974
  · exact ok975
  · exact ok976
  · exact ok977
  · exact ok978
  · exact ok979
  · exact ok980
  · exact ok981
  · exact ok982
  · exact ok983
  · exact ok984
  · exact ok985
  · exact ok986
  · exact ok987
  · exact ok988
  · exact ok989
  · exact ok990
  · exact ok991
  · exact ok992
  · exact ok993
  · exact ok994
  · exact ok995
  · exact ok996
  · exact ok997
  · exact ok998
  · exact ok999
  · exact ok1000
  · exact ok1001
  · exact ok1002
  · exact ok1003
  · exact ok1004
  · exact ok1005
  · exact ok1006
  · exact ok1007
  · exact ok1008
  · exact ok1009
  · exact ok1010
  · exact ok1011
  · exact ok1012
  · exact ok1013
  · exact ok1014
  · exact ok1015
  · exact ok1016
  · exact ok1017
  · exact ok1018
  · exact ok1019
  · exact ok1020
  · exact ok1021
  · exact ok1022
  · exact ok1023
  · exact ok1024
  · exact ok1025
  · exact ok1026
  · exact ok1027
  · exact ok1028
  · exact ok1029
  · exact ok1030
  · exact ok1031
  · exact ok1032
  · exact ok1033
  · exact ok1034
  · exact ok1035
  · exact ok1036
  · exact ok1037
  · exact ok1038
  · exact ok1039
  · exact ok1040
  · exact ok1041
  · exact ok1042
  · exact ok1043
  · exact ok1044
  · exact ok1045
  · exact ok1046
  · exact ok1047
  · exact ok1048
  · exact ok1049
  · exact ok1050
  · exact ok1051
  · exact ok1052
  · exact ok1053
  · exact ok1054
  · exact ok1055
  · exact ok1056
  · exact ok1057
  · exact ok1058
  · exact ok1059
  · exact ok1060
  · exact ok1061
  · exact ok1062
  · exact ok1063
  · exact ok1064
  · exact ok1065
  · exact ok1066
  · exact ok1067
  · exact ok1068
  · exact ok1069
  · exact ok1070
  · exact ok1071
  · exact ok1072
  · exact ok1073
  · exact ok1074
  · exact ok1075
  · exact ok1076
  · exact ok1077
  · exact ok1078
  · exact ok1079
  · exact ok1080
  · exact ok1081
  · exact ok1082
  · exact ok1083
  · exact ok1084
  · exact ok1085
  · exact ok1086
  · exact ok1087
  · exact ok1088
  · exact ok1089
  · exact ok1090
  · exact ok1091
  · exact ok1092
  · exact ok1093
  · exact ok1094
  · exact ok1095
  · exact ok1096
  · exact ok1097
  · exact ok1098
  · exact ok1099
  · exact ok1100
  · exact ok1101
  · exact ok1102
  · exact ok1103
  · exact ok1104
  · exact ok1105
  · exact ok1106
  · exact ok1107
  · exact ok1108
  · exact ok1109
  · exact ok1110
  · exact ok1111
  · exact ok1112
  · exact ok1113
  · exact ok1114
  · exact ok1115
  · exact ok1116
  · exact ok1117
  · exact ok1118
  · exact ok1119
  · exact ok1120
  · exact ok1121
  · exact ok1122
  · exact ok1123
  · exact ok1124
  · exact ok1125
  · exact ok1126
  · exact ok1127
  · exact ok1128
  · exact ok1129
  · exact ok1130
  · exact ok1131
  · exact ok1132
  · exact ok1133
  · exact ok1134
  · exact ok1135
  · exact ok1136
  · exact ok1137
  · exact ok1138
  · exact ok1139
  · exact ok1140
  · exact ok1141
  · exact ok1142
  · exact ok1143
  · exact ok1144
  · exact ok1145
  · exact ok1146
  · exact ok1147
  · exact ok1148
  · exact ok1149
  · exact ok1150
  · exact ok1151
  · exact ok1152
  · exact ok1153
  · exact ok1154
  · exact ok1155
  · exact ok1156
  · exact ok1157
  · exact ok1158
  · exact ok1159
  · exact ok1160
  · exact ok1161
  · exact ok1162
  · exact ok1163
  · exact ok1164
  · exact ok1165
  · exact ok1166
  · exact ok1167
  · exact ok1168
  · exact ok1169
  · exact ok1170
  · exact ok1171
  · exact ok1172
  · exact ok1173
  · exact ok1174
  · exact ok1175
  · exact ok1176
  · exact ok1177
  · exact ok1178
  · exact ok1179
  · exact ok1180
  · exact ok1181
  · exact ok1182
  · exact ok1183
  · exact ok1184
  · exact ok1185
  · exact ok1186
  · exact ok1187
  · exact ok1188
  · exact ok1189
  · exact ok1190
  · exact ok1191
  · exact ok1192
  · exact ok1193
  · exact ok1194
  · exact ok1195
  · exact ok1196
  · exact ok1197
  · exact ok1198
  · exact ok1199
  · exact ok1200
  · exact ok1201
  · exact ok1202
  · exact ok1203
  · exact ok1204
  · exact ok1205
  · exact ok1206
  · exact ok1207
  · exact ok1208
  · exact ok1209
  · exact ok1210
  · exact ok1211
  · exact ok1212
  · exact ok1213
  · exact ok1214
  · exact ok1215
  · exact ok1216
  · exact ok1217
  · exact ok1218
  · exact ok1219
  · exact ok1220
  · exact ok1221
  · exact ok1222
  · exact ok1223
  · exact ok1224
  · exact ok1225
  · exact ok1226
  · exact ok1227
  · exact ok1228
  · exact ok1229
  · exact ok1230
  · exact ok1231
  · exact ok1232
  · exact ok1233
  · exact ok1234
  · exact ok1235
  · exact ok1236
  · exact ok1237
  · exact ok1238
  · exact ok1239
  · exact ok1240
  · exact ok1241
  · exact ok1242
  · exact ok1243
  · exact ok1244
  · exact ok1245
  · exact ok1246
  · exact ok1247
  · exact ok1248
  · exact ok1249
  · exact ok1250
  · exact ok1251
  · exact ok1252
  · exact ok1253
  · exact ok1254
  · exact ok1255
  · exact ok1256
  · exact ok1257
  · exact ok1258
  · exact ok1259
  · exact ok1260
  · exact ok1261
  · exact ok1262
  · exact ok1263
  · exact ok1264
  · exact ok1265
  · exact ok1266
  · exact ok1267
  · exact ok1268
  · exact ok1269
  · exact ok1270
  · exact ok1271
  · exact ok1272
  · exact ok1273
  · exact ok1274
  · exact ok1275
  · exact ok1276
  · exact ok1277
  · exact ok1278
  · exact ok1279
  · exact ok1280
  · exact ok1281
  · exact ok1282
  · exact ok1283
  · exact ok1284
  · exact ok1285
  · exact ok1286
  · exact ok1287
  · exact ok1288
  · exact ok1289
  · exact ok1290
  · exact ok1291
  · exact ok1292
  · exact ok1293
  · exact ok1294
  · exact ok1295
  · exact ok1296
  · exact ok1297
  · exact ok1298
  · exact ok1299
  · exact ok1300
  · exact ok1301
  · exact ok1302
  · exact ok1303
  · exact ok1304
  · exact ok1305
  · exact ok1306
  · exact ok1307
  · exact ok1308
  · exact ok1309
  · exact ok1310
  · exact ok1311
  · exact ok1312
  · exact ok1313
  · exact ok1314
  · exact ok1315
  · exact ok1316
  · exact ok1317
  · exact ok1318
  · exact ok1319
  · exact ok1320
  · exact ok1321
  · exact ok1322
  · exact ok1323
  · exact ok1324
  · exact ok1325
  · exact ok1326
  · exact ok1327
  · exact ok1328
  · exact ok1329
  · exact ok1330
  · exact ok1331
  · exact ok1332
  · exact ok1333
  · exact ok1334
  · exact ok1335
  · exact ok1336
  · exact ok1337
  · exact ok1338
  · exact ok1339
  · exact ok1340
  · exact ok1341
  · exact ok1342
  · exact ok1343
  · exact ok1344
  · exact ok1345
  · exact ok1346
  · exact ok1347
  · exact ok1348
  · exact ok1349
  · exact ok1350
  · exact ok1351
  · exact ok1352
  · exact ok1353
  · exact ok1354
  · exact ok1355
  · exact ok1356
  · exact ok1357
  · exact ok1358
  · exact ok1359
  · exact ok1360
  · exact ok1361
  · exact ok1362
  · exact ok1363
  · exact ok1364
  · exact ok1365
  · exact ok1366
  · exact ok1367
  · exact ok1368
  · exact ok1369
  · exact ok1370
  · exact ok1371
  · exact ok1372
  · exact ok1373
  · exact ok1374
  · exact ok1375
  · exact ok1376
  · exact ok1377
  · exact ok1378
  · exact ok1379
  · exact ok1380
  · exact ok1381
  · exact ok1382
  · exact ok1383
  · exact ok1384
  · exact ok1385
  · exact ok1386
  · exact ok1387
  · exact ok1388
  · exact ok1389
  · exact ok1390
  · exact ok1391
  · exact ok1392
  · exact ok1393
  · exact ok1394
  · exact ok1395
  · exact ok1396
  · exact ok1397
  · exact ok1398
  · exact ok1399
  · exact ok1400
  · exact ok1401
  · exact ok1402
  · exact ok1403
  · exact ok1404
  · exact ok1405
  · exact ok1406
  · exact ok1407
  · exact ok1408
  · exact ok1409
  · exact ok1410
  · exact ok1411
  · exact ok1412
  · exact ok1413
  · exact ok1414
  · exact ok1415
  · exact ok1416
  · exact ok1417
  · exact ok1418
  · exact ok1419
  · exact ok1420
  · exact ok1421
  · exact ok1422
  · exact ok1423
  · exact ok1424
  · exact ok1425
  · exact ok1426
  · exact ok1427
  · exact ok1428
  · exact ok1429
  · exact ok1430
  · exact ok1431
  · exact ok1432
  · exact ok1433
  · exact ok1434
  · exact ok1435
  · exact ok1436
  · exact ok1437
  · exact ok1438
  · exact ok1439
  · exact ok1440
  · exact ok1441
  · exact ok1442
  · exact ok1443
  · exact ok1444
  · exact ok1445
  · exact ok1446
  · exact ok1447
  · exact ok1448
  · exact ok1449
  · exact ok1450
  · exact ok1451
  · exact ok1452
  · exact ok1453
  · exact ok1454
  · exact ok1455
  · exact ok1456
  · exact ok1457
  · exact ok1458
  · exact ok1459
  · exact ok1460
  · exact ok1461
  · exact ok1462
  · exact ok1463
  · exact ok1464
  · exact ok1465
  · exact ok1466
  · exact ok1467
  · exact ok1468
  · exact ok1469
  · exact ok1470
  · exact ok1471
  · exact ok1472
  · exact ok1473
  · exact ok1474
  · exact ok1475
  · exact ok1476
  · exact ok1477
  · exact ok1478
  · exact ok1479
  · exact ok1480
  · exact ok1481
  · exact ok1482
  · exact ok1483
  · exact ok1484
  · exact ok1485
  · exact ok1486
  · exact ok1487
  · exact ok1488
  · exact ok1489
  · exact ok1490
  · exact ok1491
  · exact ok1492
  · exact ok1493
  · exact ok1494
  · exact ok1495
  · exact ok1496
  · exact ok1497
  · exact ok1498
  · exact ok1499
  · exact ok1500

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256862.main := by
  intro h1 h2 s hs
  by_cases hN : s ≤ 1500
  · exact finite s hs hN
  · rcases Nat.even_or_odd s with he | ho
    · exact h2 s (by omega) he
    · exact h1 s (by omega) ho

end OMA.R_oeis_a256862_R1
