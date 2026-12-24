import OMAReductions.R_oeis_a399669_R1_H2_R1
import Mathlib

/-
  Every n with 8001 ≤ n ≤ 8150: if n ≢ 1 mod 3 some prime q > 2 with q - 2 not prime has 2n + 2 - q prime.
  The leftover is every n > 8150.
-/

namespace OMA.R_oeis_a399669_R1_H2_R1_H2_R1

private theorem exists_8001 (hm : 8001%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8001+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8002 (hm : 8002%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8002+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8003 (hm : 8003%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8003+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8004 (hm : 8004%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8004+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8005 (hm : 8005%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8005+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8006 (hm : 8006%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8006+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8007 (hm : 8007%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8007+2-q).Prime :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8008 (hm : 8008%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8008+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8009 (hm : 8009%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8009+2-q).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8010 (hm : 8010%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8010+2-q).Prime :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8011 (hm : 8011%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8011+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8012 (hm : 8012%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8012+2-q).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8013 (hm : 8013%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8013+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8014 (hm : 8014%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8014+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8015 (hm : 8015%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8015+2-q).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8016 (hm : 8016%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8016+2-q).Prime :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8017 (hm : 8017%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8017+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8018 (hm : 8018%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8018+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8019 (hm : 8019%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8019+2-q).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8020 (hm : 8020%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8020+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8021 (hm : 8021%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8021+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8022 (hm : 8022%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8022+2-q).Prime :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8023 (hm : 8023%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8023+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8024 (hm : 8024%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8024+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8025 (hm : 8025%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8025+2-q).Prime :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8026 (hm : 8026%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8026+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8027 (hm : 8027%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8027+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8028 (hm : 8028%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8028+2-q).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8029 (hm : 8029%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8029+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8030 (hm : 8030%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8030+2-q).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8031 (hm : 8031%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8031+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8032 (hm : 8032%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8032+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8033 (hm : 8033%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8033+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8034 (hm : 8034%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8034+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8035 (hm : 8035%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8035+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8036 (hm : 8036%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8036+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8037 (hm : 8037%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8037+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8038 (hm : 8038%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8038+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8039 (hm : 8039%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8039+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8040 (hm : 8040%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8040+2-q).Prime :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8041 (hm : 8041%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8041+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8042 (hm : 8042%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8042+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8043 (hm : 8043%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8043+2-q).Prime :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8044 (hm : 8044%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8044+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8045 (hm : 8045%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8045+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8046 (hm : 8046%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8046+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8047 (hm : 8047%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8047+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8048 (hm : 8048%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8048+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8049 (hm : 8049%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8049+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8050 (hm : 8050%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8050+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8051 (hm : 8051%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8051+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8052 (hm : 8052%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8052+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8053 (hm : 8053%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8053+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8054 (hm : 8054%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8054+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8055 (hm : 8055%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8055+2-q).Prime :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8056 (hm : 8056%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8056+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8057 (hm : 8057%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8057+2-q).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8058 (hm : 8058%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8058+2-q).Prime :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8059 (hm : 8059%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8059+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8060 (hm : 8060%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8060+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8061 (hm : 8061%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8061+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8062 (hm : 8062%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8062+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8063 (hm : 8063%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8063+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8064 (hm : 8064%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8064+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8065 (hm : 8065%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8065+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8066 (hm : 8066%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8066+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8067 (hm : 8067%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8067+2-q).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8068 (hm : 8068%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8068+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8069 (hm : 8069%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8069+2-q).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8070 (hm : 8070%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8070+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8071 (hm : 8071%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8071+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8072 (hm : 8072%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8072+2-q).Prime :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8073 (hm : 8073%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8073+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8074 (hm : 8074%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8074+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8075 (hm : 8075%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8075+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8076 (hm : 8076%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8076+2-q).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8077 (hm : 8077%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8077+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8078 (hm : 8078%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8078+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8079 (hm : 8079%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8079+2-q).Prime :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8080 (hm : 8080%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8080+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8081 (hm : 8081%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8081+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8082 (hm : 8082%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8082+2-q).Prime :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8083 (hm : 8083%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8083+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8084 (hm : 8084%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8084+2-q).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8085 (hm : 8085%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8085+2-q).Prime :=
  ⟨439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8086 (hm : 8086%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8086+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8087 (hm : 8087%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8087+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8088 (hm : 8088%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8088+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8089 (hm : 8089%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8089+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8090 (hm : 8090%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8090+2-q).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8091 (hm : 8091%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8091+2-q).Prime :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8092 (hm : 8092%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8092+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8093 (hm : 8093%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8093+2-q).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8094 (hm : 8094%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8094+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8095 (hm : 8095%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8095+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8096 (hm : 8096%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8096+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8097 (hm : 8097%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8097+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8098 (hm : 8098%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8098+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8099 (hm : 8099%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8099+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8100 (hm : 8100%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8100+2-q).Prime :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8101 (hm : 8101%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8101+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8102 (hm : 8102%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8102+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8103 (hm : 8103%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8103+2-q).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8104 (hm : 8104%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8104+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8105 (hm : 8105%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8105+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8106 (hm : 8106%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8106+2-q).Prime :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8107 (hm : 8107%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8107+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8108 (hm : 8108%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8108+2-q).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8109 (hm : 8109%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8109+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8110 (hm : 8110%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8110+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8111 (hm : 8111%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8111+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8112 (hm : 8112%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8112+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8113 (hm : 8113%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8113+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8114 (hm : 8114%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8114+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8115 (hm : 8115%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8115+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8116 (hm : 8116%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8116+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8117 (hm : 8117%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8117+2-q).Prime :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8118 (hm : 8118%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8118+2-q).Prime :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8119 (hm : 8119%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8119+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8120 (hm : 8120%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8120+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8121 (hm : 8121%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8121+2-q).Prime :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8122 (hm : 8122%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8122+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8123 (hm : 8123%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8123+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8124 (hm : 8124%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8124+2-q).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8125 (hm : 8125%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8125+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8126 (hm : 8126%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8126+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8127 (hm : 8127%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8127+2-q).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8128 (hm : 8128%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8128+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8129 (hm : 8129%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8129+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8130 (hm : 8130%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8130+2-q).Prime :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8131 (hm : 8131%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8131+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8132 (hm : 8132%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8132+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8133 (hm : 8133%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8133+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8134 (hm : 8134%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8134+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8135 (hm : 8135%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8135+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8136 (hm : 8136%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8136+2-q).Prime :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8137 (hm : 8137%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8137+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8138 (hm : 8138%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8138+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8139 (hm : 8139%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8139+2-q).Prime :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8140 (hm : 8140%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8140+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8141 (hm : 8141%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8141+2-q).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8142 (hm : 8142%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8142+2-q).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8143 (hm : 8143%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8143+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8144 (hm : 8144%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8144+2-q).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8145 (hm : 8145%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8145+2-q).Prime :=
  ⟨223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8146 (hm : 8146%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8146+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8147 (hm : 8147%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8147+2-q).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8148 (hm : 8148%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8148+2-q).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8149 (hm : 8149%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8149+2-q).Prime :=
  absurd hm (by decide)
private theorem exists_8150 (hm : 8150%3 ≠ 1) : ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*8150+2-q).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_8001_8020 (n : ℕ) (hlo : 8001 ≤ n) (hhi : n ≤ 8020) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  interval_cases n
  · exact exists_8001 hm
  · exact exists_8002 hm
  · exact exists_8003 hm
  · exact exists_8004 hm
  · exact exists_8005 hm
  · exact exists_8006 hm
  · exact exists_8007 hm
  · exact exists_8008 hm
  · exact exists_8009 hm
  · exact exists_8010 hm
  · exact exists_8011 hm
  · exact exists_8012 hm
  · exact exists_8013 hm
  · exact exists_8014 hm
  · exact exists_8015 hm
  · exact exists_8016 hm
  · exact exists_8017 hm
  · exact exists_8018 hm
  · exact exists_8019 hm
  · exact exists_8020 hm
private theorem exists_block_8021_8040 (n : ℕ) (hlo : 8021 ≤ n) (hhi : n ≤ 8040) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  interval_cases n
  · exact exists_8021 hm
  · exact exists_8022 hm
  · exact exists_8023 hm
  · exact exists_8024 hm
  · exact exists_8025 hm
  · exact exists_8026 hm
  · exact exists_8027 hm
  · exact exists_8028 hm
  · exact exists_8029 hm
  · exact exists_8030 hm
  · exact exists_8031 hm
  · exact exists_8032 hm
  · exact exists_8033 hm
  · exact exists_8034 hm
  · exact exists_8035 hm
  · exact exists_8036 hm
  · exact exists_8037 hm
  · exact exists_8038 hm
  · exact exists_8039 hm
  · exact exists_8040 hm
private theorem exists_block_8041_8060 (n : ℕ) (hlo : 8041 ≤ n) (hhi : n ≤ 8060) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  interval_cases n
  · exact exists_8041 hm
  · exact exists_8042 hm
  · exact exists_8043 hm
  · exact exists_8044 hm
  · exact exists_8045 hm
  · exact exists_8046 hm
  · exact exists_8047 hm
  · exact exists_8048 hm
  · exact exists_8049 hm
  · exact exists_8050 hm
  · exact exists_8051 hm
  · exact exists_8052 hm
  · exact exists_8053 hm
  · exact exists_8054 hm
  · exact exists_8055 hm
  · exact exists_8056 hm
  · exact exists_8057 hm
  · exact exists_8058 hm
  · exact exists_8059 hm
  · exact exists_8060 hm
private theorem exists_block_8061_8080 (n : ℕ) (hlo : 8061 ≤ n) (hhi : n ≤ 8080) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  interval_cases n
  · exact exists_8061 hm
  · exact exists_8062 hm
  · exact exists_8063 hm
  · exact exists_8064 hm
  · exact exists_8065 hm
  · exact exists_8066 hm
  · exact exists_8067 hm
  · exact exists_8068 hm
  · exact exists_8069 hm
  · exact exists_8070 hm
  · exact exists_8071 hm
  · exact exists_8072 hm
  · exact exists_8073 hm
  · exact exists_8074 hm
  · exact exists_8075 hm
  · exact exists_8076 hm
  · exact exists_8077 hm
  · exact exists_8078 hm
  · exact exists_8079 hm
  · exact exists_8080 hm
private theorem exists_block_8081_8100 (n : ℕ) (hlo : 8081 ≤ n) (hhi : n ≤ 8100) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  interval_cases n
  · exact exists_8081 hm
  · exact exists_8082 hm
  · exact exists_8083 hm
  · exact exists_8084 hm
  · exact exists_8085 hm
  · exact exists_8086 hm
  · exact exists_8087 hm
  · exact exists_8088 hm
  · exact exists_8089 hm
  · exact exists_8090 hm
  · exact exists_8091 hm
  · exact exists_8092 hm
  · exact exists_8093 hm
  · exact exists_8094 hm
  · exact exists_8095 hm
  · exact exists_8096 hm
  · exact exists_8097 hm
  · exact exists_8098 hm
  · exact exists_8099 hm
  · exact exists_8100 hm
private theorem exists_block_8101_8120 (n : ℕ) (hlo : 8101 ≤ n) (hhi : n ≤ 8120) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  interval_cases n
  · exact exists_8101 hm
  · exact exists_8102 hm
  · exact exists_8103 hm
  · exact exists_8104 hm
  · exact exists_8105 hm
  · exact exists_8106 hm
  · exact exists_8107 hm
  · exact exists_8108 hm
  · exact exists_8109 hm
  · exact exists_8110 hm
  · exact exists_8111 hm
  · exact exists_8112 hm
  · exact exists_8113 hm
  · exact exists_8114 hm
  · exact exists_8115 hm
  · exact exists_8116 hm
  · exact exists_8117 hm
  · exact exists_8118 hm
  · exact exists_8119 hm
  · exact exists_8120 hm
private theorem exists_block_8121_8140 (n : ℕ) (hlo : 8121 ≤ n) (hhi : n ≤ 8140) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  interval_cases n
  · exact exists_8121 hm
  · exact exists_8122 hm
  · exact exists_8123 hm
  · exact exists_8124 hm
  · exact exists_8125 hm
  · exact exists_8126 hm
  · exact exists_8127 hm
  · exact exists_8128 hm
  · exact exists_8129 hm
  · exact exists_8130 hm
  · exact exists_8131 hm
  · exact exists_8132 hm
  · exact exists_8133 hm
  · exact exists_8134 hm
  · exact exists_8135 hm
  · exact exists_8136 hm
  · exact exists_8137 hm
  · exact exists_8138 hm
  · exact exists_8139 hm
  · exact exists_8140 hm
private theorem exists_block_8141_8150 (n : ℕ) (hlo : 8141 ≤ n) (hhi : n ≤ 8150) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  interval_cases n
  · exact exists_8141 hm
  · exact exists_8142 hm
  · exact exists_8143 hm
  · exact exists_8144 hm
  · exact exists_8145 hm
  · exact exists_8146 hm
  · exact exists_8147 hm
  · exact exists_8148 hm
  · exact exists_8149 hm
  · exact exists_8150 hm

private theorem exists_of_range (n : ℕ) (hn : 8000 < n) (hN : n ≤ 8150) (hm : n%3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime := by
  rcases Nat.lt_or_ge n 8021 with h8021 | h8021
  · exact exists_block_8001_8020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h8021) hm
  rcases Nat.lt_or_ge n 8041 with h8041 | h8041
  · exact exists_block_8021_8040 n h8021 (Nat.lt_succ_iff.mp h8041) hm
  rcases Nat.lt_or_ge n 8061 with h8061 | h8061
  · exact exists_block_8041_8060 n h8041 (Nat.lt_succ_iff.mp h8061) hm
  rcases Nat.lt_or_ge n 8081 with h8081 | h8081
  · exact exists_block_8061_8080 n h8061 (Nat.lt_succ_iff.mp h8081) hm
  rcases Nat.lt_or_ge n 8101 with h8101 | h8101
  · exact exists_block_8081_8100 n h8081 (Nat.lt_succ_iff.mp h8101) hm
  rcases Nat.lt_or_ge n 8121 with h8121 | h8121
  · exact exists_block_8101_8120 n h8101 (Nat.lt_succ_iff.mp h8121) hm
  rcases Nat.lt_or_ge n 8141 with h8141 | h8141
  · exact exists_block_8121_8140 n h8121 (Nat.lt_succ_iff.mp h8141) hm
  exact exists_block_8141_8150 n h8141 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 8000 < n → n ≤ 8150 → n%3 ≠ 1 → ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime

def H2 : Prop :=
  ∀ n : ℕ, 8150 < n → n%3 ≠ 1 → ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q-2).Prime ∧ (2*n+2-q).Prime

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a399669_R1_H2_R1.H2 := by
  intro h1 h2 n hl hm
  rcases Nat.lt_or_ge 8150 n with h | h
  · exact h2 n h hm
  · exact h1 n hl h hm

end OMA.R_oeis_a399669_R1_H2_R1_H2_R1
