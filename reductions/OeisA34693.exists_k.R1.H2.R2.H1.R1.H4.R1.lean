import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1
import Mathlib

/-
  Every m with 8000 < m ≤ 8150: if m is odd there is j with 2j < m and 2mj + 1 prime.
  The leftover is every m > 8150.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1

private theorem exists_8001 (hm : 8001 % 2 = 1) : ∃ j : ℕ, 2 * j < 8001 ∧ (2 * 8001 * j + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_8002 (hm : 8002 % 2 = 1) : ∃ j : ℕ, 2 * j < 8002 ∧ (2 * 8002 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8003 (hm : 8003 % 2 = 1) : ∃ j : ℕ, 2 * j < 8003 ∧ (2 * 8003 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8004 (hm : 8004 % 2 = 1) : ∃ j : ℕ, 2 * j < 8004 ∧ (2 * 8004 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8005 (hm : 8005 % 2 = 1) : ∃ j : ℕ, 2 * j < 8005 ∧ (2 * 8005 * j + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_8006 (hm : 8006 % 2 = 1) : ∃ j : ℕ, 2 * j < 8006 ∧ (2 * 8006 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8007 (hm : 8007 % 2 = 1) : ∃ j : ℕ, 2 * j < 8007 ∧ (2 * 8007 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8008 (hm : 8008 % 2 = 1) : ∃ j : ℕ, 2 * j < 8008 ∧ (2 * 8008 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8009 (hm : 8009 % 2 = 1) : ∃ j : ℕ, 2 * j < 8009 ∧ (2 * 8009 * j + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_8010 (hm : 8010 % 2 = 1) : ∃ j : ℕ, 2 * j < 8010 ∧ (2 * 8010 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8011 (hm : 8011 % 2 = 1) : ∃ j : ℕ, 2 * j < 8011 ∧ (2 * 8011 * j + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_8012 (hm : 8012 % 2 = 1) : ∃ j : ℕ, 2 * j < 8012 ∧ (2 * 8012 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8013 (hm : 8013 % 2 = 1) : ∃ j : ℕ, 2 * j < 8013 ∧ (2 * 8013 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8014 (hm : 8014 % 2 = 1) : ∃ j : ℕ, 2 * j < 8014 ∧ (2 * 8014 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8015 (hm : 8015 % 2 = 1) : ∃ j : ℕ, 2 * j < 8015 ∧ (2 * 8015 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8016 (hm : 8016 % 2 = 1) : ∃ j : ℕ, 2 * j < 8016 ∧ (2 * 8016 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8017 (hm : 8017 % 2 = 1) : ∃ j : ℕ, 2 * j < 8017 ∧ (2 * 8017 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8018 (hm : 8018 % 2 = 1) : ∃ j : ℕ, 2 * j < 8018 ∧ (2 * 8018 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8019 (hm : 8019 % 2 = 1) : ∃ j : ℕ, 2 * j < 8019 ∧ (2 * 8019 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8020 (hm : 8020 % 2 = 1) : ∃ j : ℕ, 2 * j < 8020 ∧ (2 * 8020 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8021 (hm : 8021 % 2 = 1) : ∃ j : ℕ, 2 * j < 8021 ∧ (2 * 8021 * j + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_8022 (hm : 8022 % 2 = 1) : ∃ j : ℕ, 2 * j < 8022 ∧ (2 * 8022 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8023 (hm : 8023 % 2 = 1) : ∃ j : ℕ, 2 * j < 8023 ∧ (2 * 8023 * j + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_8024 (hm : 8024 % 2 = 1) : ∃ j : ℕ, 2 * j < 8024 ∧ (2 * 8024 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8025 (hm : 8025 % 2 = 1) : ∃ j : ℕ, 2 * j < 8025 ∧ (2 * 8025 * j + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_8026 (hm : 8026 % 2 = 1) : ∃ j : ℕ, 2 * j < 8026 ∧ (2 * 8026 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8027 (hm : 8027 % 2 = 1) : ∃ j : ℕ, 2 * j < 8027 ∧ (2 * 8027 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8028 (hm : 8028 % 2 = 1) : ∃ j : ℕ, 2 * j < 8028 ∧ (2 * 8028 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8029 (hm : 8029 % 2 = 1) : ∃ j : ℕ, 2 * j < 8029 ∧ (2 * 8029 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8030 (hm : 8030 % 2 = 1) : ∃ j : ℕ, 2 * j < 8030 ∧ (2 * 8030 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8031 (hm : 8031 % 2 = 1) : ∃ j : ℕ, 2 * j < 8031 ∧ (2 * 8031 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8032 (hm : 8032 % 2 = 1) : ∃ j : ℕ, 2 * j < 8032 ∧ (2 * 8032 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8033 (hm : 8033 % 2 = 1) : ∃ j : ℕ, 2 * j < 8033 ∧ (2 * 8033 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8034 (hm : 8034 % 2 = 1) : ∃ j : ℕ, 2 * j < 8034 ∧ (2 * 8034 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8035 (hm : 8035 % 2 = 1) : ∃ j : ℕ, 2 * j < 8035 ∧ (2 * 8035 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8036 (hm : 8036 % 2 = 1) : ∃ j : ℕ, 2 * j < 8036 ∧ (2 * 8036 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8037 (hm : 8037 % 2 = 1) : ∃ j : ℕ, 2 * j < 8037 ∧ (2 * 8037 * j + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_8038 (hm : 8038 % 2 = 1) : ∃ j : ℕ, 2 * j < 8038 ∧ (2 * 8038 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8039 (hm : 8039 % 2 = 1) : ∃ j : ℕ, 2 * j < 8039 ∧ (2 * 8039 * j + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_8040 (hm : 8040 % 2 = 1) : ∃ j : ℕ, 2 * j < 8040 ∧ (2 * 8040 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8041 (hm : 8041 % 2 = 1) : ∃ j : ℕ, 2 * j < 8041 ∧ (2 * 8041 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8042 (hm : 8042 % 2 = 1) : ∃ j : ℕ, 2 * j < 8042 ∧ (2 * 8042 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8043 (hm : 8043 % 2 = 1) : ∃ j : ℕ, 2 * j < 8043 ∧ (2 * 8043 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8044 (hm : 8044 % 2 = 1) : ∃ j : ℕ, 2 * j < 8044 ∧ (2 * 8044 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8045 (hm : 8045 % 2 = 1) : ∃ j : ℕ, 2 * j < 8045 ∧ (2 * 8045 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8046 (hm : 8046 % 2 = 1) : ∃ j : ℕ, 2 * j < 8046 ∧ (2 * 8046 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8047 (hm : 8047 % 2 = 1) : ∃ j : ℕ, 2 * j < 8047 ∧ (2 * 8047 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8048 (hm : 8048 % 2 = 1) : ∃ j : ℕ, 2 * j < 8048 ∧ (2 * 8048 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8049 (hm : 8049 % 2 = 1) : ∃ j : ℕ, 2 * j < 8049 ∧ (2 * 8049 * j + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_8050 (hm : 8050 % 2 = 1) : ∃ j : ℕ, 2 * j < 8050 ∧ (2 * 8050 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8051 (hm : 8051 % 2 = 1) : ∃ j : ℕ, 2 * j < 8051 ∧ (2 * 8051 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8052 (hm : 8052 % 2 = 1) : ∃ j : ℕ, 2 * j < 8052 ∧ (2 * 8052 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8053 (hm : 8053 % 2 = 1) : ∃ j : ℕ, 2 * j < 8053 ∧ (2 * 8053 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8054 (hm : 8054 % 2 = 1) : ∃ j : ℕ, 2 * j < 8054 ∧ (2 * 8054 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8055 (hm : 8055 % 2 = 1) : ∃ j : ℕ, 2 * j < 8055 ∧ (2 * 8055 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8056 (hm : 8056 % 2 = 1) : ∃ j : ℕ, 2 * j < 8056 ∧ (2 * 8056 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8057 (hm : 8057 % 2 = 1) : ∃ j : ℕ, 2 * j < 8057 ∧ (2 * 8057 * j + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_8058 (hm : 8058 % 2 = 1) : ∃ j : ℕ, 2 * j < 8058 ∧ (2 * 8058 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8059 (hm : 8059 % 2 = 1) : ∃ j : ℕ, 2 * j < 8059 ∧ (2 * 8059 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8060 (hm : 8060 % 2 = 1) : ∃ j : ℕ, 2 * j < 8060 ∧ (2 * 8060 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8061 (hm : 8061 % 2 = 1) : ∃ j : ℕ, 2 * j < 8061 ∧ (2 * 8061 * j + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_8062 (hm : 8062 % 2 = 1) : ∃ j : ℕ, 2 * j < 8062 ∧ (2 * 8062 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8063 (hm : 8063 % 2 = 1) : ∃ j : ℕ, 2 * j < 8063 ∧ (2 * 8063 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8064 (hm : 8064 % 2 = 1) : ∃ j : ℕ, 2 * j < 8064 ∧ (2 * 8064 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8065 (hm : 8065 % 2 = 1) : ∃ j : ℕ, 2 * j < 8065 ∧ (2 * 8065 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8066 (hm : 8066 % 2 = 1) : ∃ j : ℕ, 2 * j < 8066 ∧ (2 * 8066 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8067 (hm : 8067 % 2 = 1) : ∃ j : ℕ, 2 * j < 8067 ∧ (2 * 8067 * j + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_8068 (hm : 8068 % 2 = 1) : ∃ j : ℕ, 2 * j < 8068 ∧ (2 * 8068 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8069 (hm : 8069 % 2 = 1) : ∃ j : ℕ, 2 * j < 8069 ∧ (2 * 8069 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8070 (hm : 8070 % 2 = 1) : ∃ j : ℕ, 2 * j < 8070 ∧ (2 * 8070 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8071 (hm : 8071 % 2 = 1) : ∃ j : ℕ, 2 * j < 8071 ∧ (2 * 8071 * j + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_8072 (hm : 8072 % 2 = 1) : ∃ j : ℕ, 2 * j < 8072 ∧ (2 * 8072 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8073 (hm : 8073 % 2 = 1) : ∃ j : ℕ, 2 * j < 8073 ∧ (2 * 8073 * j + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_8074 (hm : 8074 % 2 = 1) : ∃ j : ℕ, 2 * j < 8074 ∧ (2 * 8074 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8075 (hm : 8075 % 2 = 1) : ∃ j : ℕ, 2 * j < 8075 ∧ (2 * 8075 * j + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_8076 (hm : 8076 % 2 = 1) : ∃ j : ℕ, 2 * j < 8076 ∧ (2 * 8076 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8077 (hm : 8077 % 2 = 1) : ∃ j : ℕ, 2 * j < 8077 ∧ (2 * 8077 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8078 (hm : 8078 % 2 = 1) : ∃ j : ℕ, 2 * j < 8078 ∧ (2 * 8078 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8079 (hm : 8079 % 2 = 1) : ∃ j : ℕ, 2 * j < 8079 ∧ (2 * 8079 * j + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_8080 (hm : 8080 % 2 = 1) : ∃ j : ℕ, 2 * j < 8080 ∧ (2 * 8080 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8081 (hm : 8081 % 2 = 1) : ∃ j : ℕ, 2 * j < 8081 ∧ (2 * 8081 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8082 (hm : 8082 % 2 = 1) : ∃ j : ℕ, 2 * j < 8082 ∧ (2 * 8082 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8083 (hm : 8083 % 2 = 1) : ∃ j : ℕ, 2 * j < 8083 ∧ (2 * 8083 * j + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_8084 (hm : 8084 % 2 = 1) : ∃ j : ℕ, 2 * j < 8084 ∧ (2 * 8084 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8085 (hm : 8085 % 2 = 1) : ∃ j : ℕ, 2 * j < 8085 ∧ (2 * 8085 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8086 (hm : 8086 % 2 = 1) : ∃ j : ℕ, 2 * j < 8086 ∧ (2 * 8086 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8087 (hm : 8087 % 2 = 1) : ∃ j : ℕ, 2 * j < 8087 ∧ (2 * 8087 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8088 (hm : 8088 % 2 = 1) : ∃ j : ℕ, 2 * j < 8088 ∧ (2 * 8088 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8089 (hm : 8089 % 2 = 1) : ∃ j : ℕ, 2 * j < 8089 ∧ (2 * 8089 * j + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_8090 (hm : 8090 % 2 = 1) : ∃ j : ℕ, 2 * j < 8090 ∧ (2 * 8090 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8091 (hm : 8091 % 2 = 1) : ∃ j : ℕ, 2 * j < 8091 ∧ (2 * 8091 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8092 (hm : 8092 % 2 = 1) : ∃ j : ℕ, 2 * j < 8092 ∧ (2 * 8092 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8093 (hm : 8093 % 2 = 1) : ∃ j : ℕ, 2 * j < 8093 ∧ (2 * 8093 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8094 (hm : 8094 % 2 = 1) : ∃ j : ℕ, 2 * j < 8094 ∧ (2 * 8094 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8095 (hm : 8095 % 2 = 1) : ∃ j : ℕ, 2 * j < 8095 ∧ (2 * 8095 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8096 (hm : 8096 % 2 = 1) : ∃ j : ℕ, 2 * j < 8096 ∧ (2 * 8096 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8097 (hm : 8097 % 2 = 1) : ∃ j : ℕ, 2 * j < 8097 ∧ (2 * 8097 * j + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_8098 (hm : 8098 % 2 = 1) : ∃ j : ℕ, 2 * j < 8098 ∧ (2 * 8098 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8099 (hm : 8099 % 2 = 1) : ∃ j : ℕ, 2 * j < 8099 ∧ (2 * 8099 * j + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_8100 (hm : 8100 % 2 = 1) : ∃ j : ℕ, 2 * j < 8100 ∧ (2 * 8100 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8101 (hm : 8101 % 2 = 1) : ∃ j : ℕ, 2 * j < 8101 ∧ (2 * 8101 * j + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_8102 (hm : 8102 % 2 = 1) : ∃ j : ℕ, 2 * j < 8102 ∧ (2 * 8102 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8103 (hm : 8103 % 2 = 1) : ∃ j : ℕ, 2 * j < 8103 ∧ (2 * 8103 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8104 (hm : 8104 % 2 = 1) : ∃ j : ℕ, 2 * j < 8104 ∧ (2 * 8104 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8105 (hm : 8105 % 2 = 1) : ∃ j : ℕ, 2 * j < 8105 ∧ (2 * 8105 * j + 1).Prime :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_8106 (hm : 8106 % 2 = 1) : ∃ j : ℕ, 2 * j < 8106 ∧ (2 * 8106 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8107 (hm : 8107 % 2 = 1) : ∃ j : ℕ, 2 * j < 8107 ∧ (2 * 8107 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8108 (hm : 8108 % 2 = 1) : ∃ j : ℕ, 2 * j < 8108 ∧ (2 * 8108 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8109 (hm : 8109 % 2 = 1) : ∃ j : ℕ, 2 * j < 8109 ∧ (2 * 8109 * j + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_8110 (hm : 8110 % 2 = 1) : ∃ j : ℕ, 2 * j < 8110 ∧ (2 * 8110 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8111 (hm : 8111 % 2 = 1) : ∃ j : ℕ, 2 * j < 8111 ∧ (2 * 8111 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8112 (hm : 8112 % 2 = 1) : ∃ j : ℕ, 2 * j < 8112 ∧ (2 * 8112 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8113 (hm : 8113 % 2 = 1) : ∃ j : ℕ, 2 * j < 8113 ∧ (2 * 8113 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8114 (hm : 8114 % 2 = 1) : ∃ j : ℕ, 2 * j < 8114 ∧ (2 * 8114 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8115 (hm : 8115 % 2 = 1) : ∃ j : ℕ, 2 * j < 8115 ∧ (2 * 8115 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8116 (hm : 8116 % 2 = 1) : ∃ j : ℕ, 2 * j < 8116 ∧ (2 * 8116 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8117 (hm : 8117 % 2 = 1) : ∃ j : ℕ, 2 * j < 8117 ∧ (2 * 8117 * j + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_8118 (hm : 8118 % 2 = 1) : ∃ j : ℕ, 2 * j < 8118 ∧ (2 * 8118 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8119 (hm : 8119 % 2 = 1) : ∃ j : ℕ, 2 * j < 8119 ∧ (2 * 8119 * j + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_8120 (hm : 8120 % 2 = 1) : ∃ j : ℕ, 2 * j < 8120 ∧ (2 * 8120 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8121 (hm : 8121 % 2 = 1) : ∃ j : ℕ, 2 * j < 8121 ∧ (2 * 8121 * j + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_8122 (hm : 8122 % 2 = 1) : ∃ j : ℕ, 2 * j < 8122 ∧ (2 * 8122 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8123 (hm : 8123 % 2 = 1) : ∃ j : ℕ, 2 * j < 8123 ∧ (2 * 8123 * j + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_8124 (hm : 8124 % 2 = 1) : ∃ j : ℕ, 2 * j < 8124 ∧ (2 * 8124 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8125 (hm : 8125 % 2 = 1) : ∃ j : ℕ, 2 * j < 8125 ∧ (2 * 8125 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8126 (hm : 8126 % 2 = 1) : ∃ j : ℕ, 2 * j < 8126 ∧ (2 * 8126 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8127 (hm : 8127 % 2 = 1) : ∃ j : ℕ, 2 * j < 8127 ∧ (2 * 8127 * j + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_8128 (hm : 8128 % 2 = 1) : ∃ j : ℕ, 2 * j < 8128 ∧ (2 * 8128 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8129 (hm : 8129 % 2 = 1) : ∃ j : ℕ, 2 * j < 8129 ∧ (2 * 8129 * j + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_8130 (hm : 8130 % 2 = 1) : ∃ j : ℕ, 2 * j < 8130 ∧ (2 * 8130 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8131 (hm : 8131 % 2 = 1) : ∃ j : ℕ, 2 * j < 8131 ∧ (2 * 8131 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8132 (hm : 8132 % 2 = 1) : ∃ j : ℕ, 2 * j < 8132 ∧ (2 * 8132 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8133 (hm : 8133 % 2 = 1) : ∃ j : ℕ, 2 * j < 8133 ∧ (2 * 8133 * j + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_8134 (hm : 8134 % 2 = 1) : ∃ j : ℕ, 2 * j < 8134 ∧ (2 * 8134 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8135 (hm : 8135 % 2 = 1) : ∃ j : ℕ, 2 * j < 8135 ∧ (2 * 8135 * j + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_8136 (hm : 8136 % 2 = 1) : ∃ j : ℕ, 2 * j < 8136 ∧ (2 * 8136 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8137 (hm : 8137 % 2 = 1) : ∃ j : ℕ, 2 * j < 8137 ∧ (2 * 8137 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8138 (hm : 8138 % 2 = 1) : ∃ j : ℕ, 2 * j < 8138 ∧ (2 * 8138 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8139 (hm : 8139 % 2 = 1) : ∃ j : ℕ, 2 * j < 8139 ∧ (2 * 8139 * j + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_8140 (hm : 8140 % 2 = 1) : ∃ j : ℕ, 2 * j < 8140 ∧ (2 * 8140 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8141 (hm : 8141 % 2 = 1) : ∃ j : ℕ, 2 * j < 8141 ∧ (2 * 8141 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8142 (hm : 8142 % 2 = 1) : ∃ j : ℕ, 2 * j < 8142 ∧ (2 * 8142 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8143 (hm : 8143 % 2 = 1) : ∃ j : ℕ, 2 * j < 8143 ∧ (2 * 8143 * j + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_8144 (hm : 8144 % 2 = 1) : ∃ j : ℕ, 2 * j < 8144 ∧ (2 * 8144 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8145 (hm : 8145 % 2 = 1) : ∃ j : ℕ, 2 * j < 8145 ∧ (2 * 8145 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8146 (hm : 8146 % 2 = 1) : ∃ j : ℕ, 2 * j < 8146 ∧ (2 * 8146 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8147 (hm : 8147 % 2 = 1) : ∃ j : ℕ, 2 * j < 8147 ∧ (2 * 8147 * j + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_8148 (hm : 8148 % 2 = 1) : ∃ j : ℕ, 2 * j < 8148 ∧ (2 * 8148 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_8149 (hm : 8149 % 2 = 1) : ∃ j : ℕ, 2 * j < 8149 ∧ (2 * 8149 * j + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_8150 (hm : 8150 % 2 = 1) : ∃ j : ℕ, 2 * j < 8150 ∧ (2 * 8150 * j + 1).Prime :=
  absurd hm (by decide)
private theorem exists_block_8001_8020 (m : ℕ) (hlo : 8001 ≤ m) (hhi : m ≤ 8020) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  interval_cases m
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
private theorem exists_block_8021_8040 (m : ℕ) (hlo : 8021 ≤ m) (hhi : m ≤ 8040) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  interval_cases m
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
private theorem exists_block_8041_8060 (m : ℕ) (hlo : 8041 ≤ m) (hhi : m ≤ 8060) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  interval_cases m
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
private theorem exists_block_8061_8080 (m : ℕ) (hlo : 8061 ≤ m) (hhi : m ≤ 8080) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  interval_cases m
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
private theorem exists_block_8081_8100 (m : ℕ) (hlo : 8081 ≤ m) (hhi : m ≤ 8100) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  interval_cases m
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
private theorem exists_block_8101_8120 (m : ℕ) (hlo : 8101 ≤ m) (hhi : m ≤ 8120) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  interval_cases m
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
private theorem exists_block_8121_8140 (m : ℕ) (hlo : 8121 ≤ m) (hhi : m ≤ 8140) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  interval_cases m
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
private theorem exists_block_8141_8150 (m : ℕ) (hlo : 8141 ≤ m) (hhi : m ≤ 8150) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  interval_cases m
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

private theorem exists_of_range (m : ℕ) (hn : 8000 < m) (hN : m ≤ 8150) (hm : m % 2 = 1) :
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  rcases Nat.lt_or_ge m 8021 with h8021 | h8021
  · exact exists_block_8001_8020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h8021) hm
  rcases Nat.lt_or_ge m 8041 with h8041 | h8041
  · exact exists_block_8021_8040 m h8021 (Nat.lt_succ_iff.mp h8041) hm
  rcases Nat.lt_or_ge m 8061 with h8061 | h8061
  · exact exists_block_8041_8060 m h8041 (Nat.lt_succ_iff.mp h8061) hm
  rcases Nat.lt_or_ge m 8081 with h8081 | h8081
  · exact exists_block_8061_8080 m h8061 (Nat.lt_succ_iff.mp h8081) hm
  rcases Nat.lt_or_ge m 8101 with h8101 | h8101
  · exact exists_block_8081_8100 m h8081 (Nat.lt_succ_iff.mp h8101) hm
  rcases Nat.lt_or_ge m 8121 with h8121 | h8121
  · exact exists_block_8101_8120 m h8101 (Nat.lt_succ_iff.mp h8121) hm
  rcases Nat.lt_or_ge m 8141 with h8141 | h8141
  · exact exists_block_8121_8140 m h8121 (Nat.lt_succ_iff.mp h8141) hm
  exact exists_block_8141_8150 m h8141 hN hm

def H1 : Prop :=
  ∀ m : ℕ, 8000 < m → m ≤ 8150 → m % 2 = 1 → ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 8150 < m → m % 2 = 1 → ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN hm
  exact exists_of_range m hn hN hm

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1.H4 := by
  intro h1 h2 m hl hm
  rcases Nat.lt_or_ge 8150 m with h | h
  · exact h2 m h hm
  · exact h1 m hl h hm

end OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1
