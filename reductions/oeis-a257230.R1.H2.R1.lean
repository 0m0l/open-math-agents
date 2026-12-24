import OMAReductions.R_oeis_a257230_R1
import Mathlib

/-
  Every k with 11 ≤ k ≤ 160: there are primes p < k(k + 1) < q with q - p < k.
  The leftover is every k > 160.
-/

namespace OMA.R_oeis_a257230_R1_H2_R1

private theorem exists_11 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 11*(11+1) ∧ 11*(11+1) < q ∧ q-p < 11 :=
  ⟨131, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_12 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 12*(12+1) ∧ 12*(12+1) < q ∧ q-p < 12 :=
  ⟨151, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_13 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 13*(13+1) ∧ 13*(13+1) < q ∧ q-p < 13 :=
  ⟨181, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_14 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 14*(14+1) ∧ 14*(14+1) < q ∧ q-p < 14 :=
  ⟨199, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_15 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 15*(15+1) ∧ 15*(15+1) < q ∧ q-p < 15 :=
  ⟨239, 241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 16*(16+1) ∧ 16*(16+1) < q ∧ q-p < 16 :=
  ⟨271, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 17*(17+1) ∧ 17*(17+1) < q ∧ q-p < 17 :=
  ⟨293, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 18*(18+1) ∧ 18*(18+1) < q ∧ q-p < 18 :=
  ⟨337, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 19*(19+1) ∧ 19*(19+1) < q ∧ q-p < 19 :=
  ⟨379, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 20*(20+1) ∧ 20*(20+1) < q ∧ q-p < 20 :=
  ⟨419, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 21*(21+1) ∧ 21*(21+1) < q ∧ q-p < 21 :=
  ⟨461, 463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 22*(22+1) ∧ 22*(22+1) < q ∧ q-p < 22 :=
  ⟨503, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 23*(23+1) ∧ 23*(23+1) < q ∧ q-p < 23 :=
  ⟨547, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 24*(24+1) ∧ 24*(24+1) < q ∧ q-p < 24 :=
  ⟨599, 601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 25*(25+1) ∧ 25*(25+1) < q ∧ q-p < 25 :=
  ⟨647, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 26*(26+1) ∧ 26*(26+1) < q ∧ q-p < 26 :=
  ⟨701, 709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 27*(27+1) ∧ 27*(27+1) < q ∧ q-p < 27 :=
  ⟨751, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 28*(28+1) ∧ 28*(28+1) < q ∧ q-p < 28 :=
  ⟨811, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 29*(29+1) ∧ 29*(29+1) < q ∧ q-p < 29 :=
  ⟨863, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 30*(30+1) ∧ 30*(30+1) < q ∧ q-p < 30 :=
  ⟨929, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 31*(31+1) ∧ 31*(31+1) < q ∧ q-p < 31 :=
  ⟨991, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 32*(32+1) ∧ 32*(32+1) < q ∧ q-p < 32 :=
  ⟨1051, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 33*(33+1) ∧ 33*(33+1) < q ∧ q-p < 33 :=
  ⟨1117, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 34*(34+1) ∧ 34*(34+1) < q ∧ q-p < 34 :=
  ⟨1187, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 35*(35+1) ∧ 35*(35+1) < q ∧ q-p < 35 :=
  ⟨1259, 1277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 36*(36+1) ∧ 36*(36+1) < q ∧ q-p < 36 :=
  ⟨1327, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 37*(37+1) ∧ 37*(37+1) < q ∧ q-p < 37 :=
  ⟨1399, 1409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 38*(38+1) ∧ 38*(38+1) < q ∧ q-p < 38 :=
  ⟨1481, 1483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 39*(39+1) ∧ 39*(39+1) < q ∧ q-p < 39 :=
  ⟨1559, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 40*(40+1) ∧ 40*(40+1) < q ∧ q-p < 40 :=
  ⟨1637, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 41*(41+1) ∧ 41*(41+1) < q ∧ q-p < 41 :=
  ⟨1721, 1723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 42*(42+1) ∧ 42*(42+1) < q ∧ q-p < 42 :=
  ⟨1801, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 43*(43+1) ∧ 43*(43+1) < q ∧ q-p < 43 :=
  ⟨1889, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 44*(44+1) ∧ 44*(44+1) < q ∧ q-p < 44 :=
  ⟨1979, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 45*(45+1) ∧ 45*(45+1) < q ∧ q-p < 45 :=
  ⟨2069, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 46*(46+1) ∧ 46*(46+1) < q ∧ q-p < 46 :=
  ⟨2161, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 47*(47+1) ∧ 47*(47+1) < q ∧ q-p < 47 :=
  ⟨2251, 2267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 48*(48+1) ∧ 48*(48+1) < q ∧ q-p < 48 :=
  ⟨2351, 2357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 49*(49+1) ∧ 49*(49+1) < q ∧ q-p < 49 :=
  ⟨2447, 2459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 50*(50+1) ∧ 50*(50+1) < q ∧ q-p < 50 :=
  ⟨2549, 2551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 51*(51+1) ∧ 51*(51+1) < q ∧ q-p < 51 :=
  ⟨2647, 2657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 52*(52+1) ∧ 52*(52+1) < q ∧ q-p < 52 :=
  ⟨2753, 2767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 53*(53+1) ∧ 53*(53+1) < q ∧ q-p < 53 :=
  ⟨2861, 2879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 54*(54+1) ∧ 54*(54+1) < q ∧ q-p < 54 :=
  ⟨2969, 2971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 55*(55+1) ∧ 55*(55+1) < q ∧ q-p < 55 :=
  ⟨3079, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 56*(56+1) ∧ 56*(56+1) < q ∧ q-p < 56 :=
  ⟨3191, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 57*(57+1) ∧ 57*(57+1) < q ∧ q-p < 57 :=
  ⟨3301, 3307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 58*(58+1) ∧ 58*(58+1) < q ∧ q-p < 58 :=
  ⟨3413, 3433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 59*(59+1) ∧ 59*(59+1) < q ∧ q-p < 59 :=
  ⟨3539, 3541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 60*(60+1) ∧ 60*(60+1) < q ∧ q-p < 60 :=
  ⟨3659, 3671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 61*(61+1) ∧ 61*(61+1) < q ∧ q-p < 61 :=
  ⟨3779, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 62*(62+1) ∧ 62*(62+1) < q ∧ q-p < 62 :=
  ⟨3889, 3907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 63*(63+1) ∧ 63*(63+1) < q ∧ q-p < 63 :=
  ⟨4027, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 64*(64+1) ∧ 64*(64+1) < q ∧ q-p < 64 :=
  ⟨4159, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 65*(65+1) ∧ 65*(65+1) < q ∧ q-p < 65 :=
  ⟨4289, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 66*(66+1) ∧ 66*(66+1) < q ∧ q-p < 66 :=
  ⟨4421, 4423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 67*(67+1) ∧ 67*(67+1) < q ∧ q-p < 67 :=
  ⟨4549, 4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 68*(68+1) ∧ 68*(68+1) < q ∧ q-p < 68 :=
  ⟨4691, 4703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 69*(69+1) ∧ 69*(69+1) < q ∧ q-p < 69 :=
  ⟨4817, 4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 70*(70+1) ∧ 70*(70+1) < q ∧ q-p < 70 :=
  ⟨4969, 4973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 71*(71+1) ∧ 71*(71+1) < q ∧ q-p < 71 :=
  ⟨5107, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 72*(72+1) ∧ 72*(72+1) < q ∧ q-p < 72 :=
  ⟨5237, 5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 73*(73+1) ∧ 73*(73+1) < q ∧ q-p < 73 :=
  ⟨5399, 5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 74*(74+1) ∧ 74*(74+1) < q ∧ q-p < 74 :=
  ⟨5531, 5557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 75*(75+1) ∧ 75*(75+1) < q ∧ q-p < 75 :=
  ⟨5693, 5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 76*(76+1) ∧ 76*(76+1) < q ∧ q-p < 76 :=
  ⟨5851, 5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 77*(77+1) ∧ 77*(77+1) < q ∧ q-p < 77 :=
  ⟨5987, 6007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 78*(78+1) ∧ 78*(78+1) < q ∧ q-p < 78 :=
  ⟨6151, 6163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 79*(79+1) ∧ 79*(79+1) < q ∧ q-p < 79 :=
  ⟨6317, 6323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 80*(80+1) ∧ 80*(80+1) < q ∧ q-p < 80 :=
  ⟨6473, 6481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 81*(81+1) ∧ 81*(81+1) < q ∧ q-p < 81 :=
  ⟨6637, 6653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 82*(82+1) ∧ 82*(82+1) < q ∧ q-p < 82 :=
  ⟨6803, 6823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 83*(83+1) ∧ 83*(83+1) < q ∧ q-p < 83 :=
  ⟨6971, 6977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 84*(84+1) ∧ 84*(84+1) < q ∧ q-p < 84 :=
  ⟨7129, 7151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 85*(85+1) ∧ 85*(85+1) < q ∧ q-p < 85 :=
  ⟨7309, 7321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 86*(86+1) ∧ 86*(86+1) < q ∧ q-p < 86 :=
  ⟨7481, 7487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 87*(87+1) ∧ 87*(87+1) < q ∧ q-p < 87 :=
  ⟨7649, 7669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 88*(88+1) ∧ 88*(88+1) < q ∧ q-p < 88 :=
  ⟨7829, 7841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 89*(89+1) ∧ 89*(89+1) < q ∧ q-p < 89 :=
  ⟨8009, 8011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 90*(90+1) ∧ 90*(90+1) < q ∧ q-p < 90 :=
  ⟨8179, 8191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 91*(91+1) ∧ 91*(91+1) < q ∧ q-p < 91 :=
  ⟨8369, 8377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 92*(92+1) ∧ 92*(92+1) < q ∧ q-p < 92 :=
  ⟨8543, 8563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 93*(93+1) ∧ 93*(93+1) < q ∧ q-p < 93 :=
  ⟨8741, 8747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 94*(94+1) ∧ 94*(94+1) < q ∧ q-p < 94 :=
  ⟨8929, 8933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 95*(95+1) ∧ 95*(95+1) < q ∧ q-p < 95 :=
  ⟨9109, 9127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 96*(96+1) ∧ 96*(96+1) < q ∧ q-p < 96 :=
  ⟨9311, 9319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 97*(97+1) ∧ 97*(97+1) < q ∧ q-p < 97 :=
  ⟨9497, 9511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 98*(98+1) ∧ 98*(98+1) < q ∧ q-p < 98 :=
  ⟨9697, 9719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 99*(99+1) ∧ 99*(99+1) < q ∧ q-p < 99 :=
  ⟨9887, 9901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 100*(100+1) ∧ 100*(100+1) < q ∧ q-p < 100 :=
  ⟨10099, 10103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 101*(101+1) ∧ 101*(101+1) < q ∧ q-p < 101 :=
  ⟨10301, 10303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 102*(102+1) ∧ 102*(102+1) < q ∧ q-p < 102 :=
  ⟨10501, 10513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 103*(103+1) ∧ 103*(103+1) < q ∧ q-p < 103 :=
  ⟨10711, 10723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 104*(104+1) ∧ 104*(104+1) < q ∧ q-p < 104 :=
  ⟨10909, 10937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 105*(105+1) ∧ 105*(105+1) < q ∧ q-p < 105 :=
  ⟨11119, 11131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 106*(106+1) ∧ 106*(106+1) < q ∧ q-p < 106 :=
  ⟨11329, 11351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 107*(107+1) ∧ 107*(107+1) < q ∧ q-p < 107 :=
  ⟨11551, 11579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 108*(108+1) ∧ 108*(108+1) < q ∧ q-p < 108 :=
  ⟨11743, 11777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 109*(109+1) ∧ 109*(109+1) < q ∧ q-p < 109 :=
  ⟨11987, 12007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 110*(110+1) ∧ 110*(110+1) < q ∧ q-p < 110 :=
  ⟨12203, 12211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 111*(111+1) ∧ 111*(111+1) < q ∧ q-p < 111 :=
  ⟨12421, 12433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 112*(112+1) ∧ 112*(112+1) < q ∧ q-p < 112 :=
  ⟨12653, 12659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 113*(113+1) ∧ 113*(113+1) < q ∧ q-p < 113 :=
  ⟨12853, 12889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 114*(114+1) ∧ 114*(114+1) < q ∧ q-p < 114 :=
  ⟨13109, 13121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 115*(115+1) ∧ 115*(115+1) < q ∧ q-p < 115 :=
  ⟨13339, 13367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 116*(116+1) ∧ 116*(116+1) < q ∧ q-p < 116 :=
  ⟨13567, 13577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 117*(117+1) ∧ 117*(117+1) < q ∧ q-p < 117 :=
  ⟨13799, 13807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 118*(118+1) ∧ 118*(118+1) < q ∧ q-p < 118 :=
  ⟨14033, 14051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 119*(119+1) ∧ 119*(119+1) < q ∧ q-p < 119 :=
  ⟨14251, 14281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 120*(120+1) ∧ 120*(120+1) < q ∧ q-p < 120 :=
  ⟨14519, 14533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 121*(121+1) ∧ 121*(121+1) < q ∧ q-p < 121 :=
  ⟨14759, 14767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 122*(122+1) ∧ 122*(122+1) < q ∧ q-p < 122 :=
  ⟨14983, 15013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 123*(123+1) ∧ 123*(123+1) < q ∧ q-p < 123 :=
  ⟨15241, 15259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 124*(124+1) ∧ 124*(124+1) < q ∧ q-p < 124 :=
  ⟨15497, 15511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 125*(125+1) ∧ 125*(125+1) < q ∧ q-p < 125 :=
  ⟨15749, 15761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 126*(126+1) ∧ 126*(126+1) < q ∧ q-p < 126 :=
  ⟨16001, 16007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 127*(127+1) ∧ 127*(127+1) < q ∧ q-p < 127 :=
  ⟨16253, 16267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 128*(128+1) ∧ 128*(128+1) < q ∧ q-p < 128 :=
  ⟨16493, 16519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 129*(129+1) ∧ 129*(129+1) < q ∧ q-p < 129 :=
  ⟨16763, 16787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 130*(130+1) ∧ 130*(130+1) < q ∧ q-p < 130 :=
  ⟨17029, 17033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 131*(131+1) ∧ 131*(131+1) < q ∧ q-p < 131 :=
  ⟨17291, 17293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 132*(132+1) ∧ 132*(132+1) < q ∧ q-p < 132 :=
  ⟨17551, 17569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 133*(133+1) ∧ 133*(133+1) < q ∧ q-p < 133 :=
  ⟨17807, 17827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 134*(134+1) ∧ 134*(134+1) < q ∧ q-p < 134 :=
  ⟨18089, 18097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 135*(135+1) ∧ 135*(135+1) < q ∧ q-p < 135 :=
  ⟨18353, 18367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 136*(136+1) ∧ 136*(136+1) < q ∧ q-p < 136 :=
  ⟨18617, 18637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 137*(137+1) ∧ 137*(137+1) < q ∧ q-p < 137 :=
  ⟨18899, 18911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 138*(138+1) ∧ 138*(138+1) < q ∧ q-p < 138 :=
  ⟨19181, 19183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 139*(139+1) ∧ 139*(139+1) < q ∧ q-p < 139 :=
  ⟨19457, 19463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 140*(140+1) ∧ 140*(140+1) < q ∧ q-p < 140 :=
  ⟨19739, 19751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 141*(141+1) ∧ 141*(141+1) < q ∧ q-p < 141 :=
  ⟨20021, 20023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 142*(142+1) ∧ 142*(142+1) < q ∧ q-p < 142 :=
  ⟨20297, 20323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 143*(143+1) ∧ 143*(143+1) < q ∧ q-p < 143 :=
  ⟨20563, 20593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 144*(144+1) ∧ 144*(144+1) < q ∧ q-p < 144 :=
  ⟨20879, 20887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 145*(145+1) ∧ 145*(145+1) < q ∧ q-p < 145 :=
  ⟨21169, 21179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 146*(146+1) ∧ 146*(146+1) < q ∧ q-p < 146 :=
  ⟨21433, 21467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 147*(147+1) ∧ 147*(147+1) < q ∧ q-p < 147 :=
  ⟨21751, 21757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 148*(148+1) ∧ 148*(148+1) < q ∧ q-p < 148 :=
  ⟨22051, 22063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 149*(149+1) ∧ 149*(149+1) < q ∧ q-p < 149 :=
  ⟨22349, 22367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 150*(150+1) ∧ 150*(150+1) < q ∧ q-p < 150 :=
  ⟨22643, 22651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 151*(151+1) ∧ 151*(151+1) < q ∧ q-p < 151 :=
  ⟨22943, 22961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 152*(152+1) ∧ 152*(152+1) < q ∧ q-p < 152 :=
  ⟨23251, 23269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 153*(153+1) ∧ 153*(153+1) < q ∧ q-p < 153 :=
  ⟨23561, 23563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 154*(154+1) ∧ 154*(154+1) < q ∧ q-p < 154 :=
  ⟨23869, 23873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 155*(155+1) ∧ 155*(155+1) < q ∧ q-p < 155 :=
  ⟨24179, 24181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 156*(156+1) ∧ 156*(156+1) < q ∧ q-p < 156 :=
  ⟨24481, 24499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 157*(157+1) ∧ 157*(157+1) < q ∧ q-p < 157 :=
  ⟨24799, 24809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 158*(158+1) ∧ 158*(158+1) < q ∧ q-p < 158 :=
  ⟨25121, 25127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 159*(159+1) ∧ 159*(159+1) < q ∧ q-p < 159 :=
  ⟨25439, 25447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 160*(160+1) ∧ 160*(160+1) < q ∧ q-p < 160 :=
  ⟨25759, 25763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_11_30 (k : ℕ) (hlo : 11 ≤ k) (hhi : k ≤ 30) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_11
  · exact exists_12
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
private theorem exists_block_31_50 (k : ℕ) (hlo : 31 ≤ k) (hhi : k ≤ 50) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
private theorem exists_block_51_70 (k : ℕ) (hlo : 51 ≤ k) (hhi : k ≤ 70) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
private theorem exists_block_71_90 (k : ℕ) (hlo : 71 ≤ k) (hhi : k ≤ 90) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
private theorem exists_block_91_110 (k : ℕ) (hlo : 91 ≤ k) (hhi : k ≤ 110) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
private theorem exists_block_111_130 (k : ℕ) (hlo : 111 ≤ k) (hhi : k ≤ 130) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
private theorem exists_block_131_150 (k : ℕ) (hlo : 131 ≤ k) (hhi : k ≤ 150) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
private theorem exists_block_151_160 (k : ℕ) (hlo : 151 ≤ k) (hhi : k ≤ 160) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160

private theorem exists_of_range (k : ℕ) (hn : 10 < k) (hN : k ≤ 160) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 31 with h31 | h31
  · exact exists_block_11_30 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h31)
  rcases Nat.lt_or_ge k 51 with h51 | h51
  · exact exists_block_31_50 k h31 (Nat.lt_succ_iff.mp h51)
  rcases Nat.lt_or_ge k 71 with h71 | h71
  · exact exists_block_51_70 k h51 (Nat.lt_succ_iff.mp h71)
  rcases Nat.lt_or_ge k 91 with h91 | h91
  · exact exists_block_71_90 k h71 (Nat.lt_succ_iff.mp h91)
  rcases Nat.lt_or_ge k 111 with h111 | h111
  · exact exists_block_91_110 k h91 (Nat.lt_succ_iff.mp h111)
  rcases Nat.lt_or_ge k 131 with h131 | h131
  · exact exists_block_111_130 k h111 (Nat.lt_succ_iff.mp h131)
  rcases Nat.lt_or_ge k 151 with h151 | h151
  · exact exists_block_131_150 k h131 (Nat.lt_succ_iff.mp h151)
  exact exists_block_151_160 k h151 hN

def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → k ≤ 160 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop :=
  ∀ k : ℕ, 160 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a257230_R1.H2 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 160 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_oeis_a257230_R1_H2_R1
