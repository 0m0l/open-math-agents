import OMAReductions.R_OeisA262824_conjecture_3_R1_H2_R1
import Mathlib

/-
  Every n with 8000 < n ≤ 8150 is w^2 + x^3 + 2y^3 + 3z^4.
  The leftover is every n > 8150.
-/

namespace OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1

private theorem exists_8001 : ∃ w x y z : ℕ, 8001 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨1, 20, 0, 0, by norm_num⟩
private theorem exists_8002 : ∃ w x y z : ℕ, 8002 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨0, 20, 1, 0, by norm_num⟩
private theorem exists_8003 : ∃ w x y z : ℕ, 8003 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨1, 20, 1, 0, by norm_num⟩
private theorem exists_8004 : ∃ w x y z : ℕ, 8004 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨2, 20, 0, 0, by norm_num⟩
private theorem exists_8005 : ∃ w x y z : ℕ, 8005 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨0, 20, 1, 1, by norm_num⟩
private theorem exists_8006 : ∃ w x y z : ℕ, 8006 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨2, 20, 1, 0, by norm_num⟩
private theorem exists_8007 : ∃ w x y z : ℕ, 8007 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨51, 14, 11, 0, by norm_num⟩
private theorem exists_8008 : ∃ w x y z : ℕ, 8008 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨85, 9, 3, 0, by norm_num⟩
private theorem exists_8009 : ∃ w x y z : ℕ, 8009 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨3, 20, 0, 0, by norm_num⟩
private theorem exists_8010 : ∃ w x y z : ℕ, 8010 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨51, 14, 11, 1, by norm_num⟩
private theorem exists_8011 : ∃ w x y z : ℕ, 8011 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨3, 20, 1, 0, by norm_num⟩
private theorem exists_8012 : ∃ w x y z : ℕ, 8012 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨34, 18, 8, 0, by norm_num⟩
private theorem exists_8013 : ∃ w x y z : ℕ, 8013 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨14, 15, 13, 2, by norm_num⟩
private theorem exists_8014 : ∃ w x y z : ℕ, 8014 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨88, 6, 3, 0, by norm_num⟩
private theorem exists_8015 : ∃ w x y z : ℕ, 8015 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨34, 19, 0, 0, by norm_num⟩
private theorem exists_8016 : ∃ w x y z : ℕ, 8016 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨4, 20, 0, 0, by norm_num⟩
private theorem exists_8017 : ∃ w x y z : ℕ, 8017 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨34, 19, 1, 0, by norm_num⟩
private theorem exists_8018 : ∃ w x y z : ℕ, 8018 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨4, 20, 1, 0, by norm_num⟩
private theorem exists_8019 : ∃ w x y z : ℕ, 8019 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨81, 0, 9, 0, by norm_num⟩
private theorem exists_8020 : ∃ w x y z : ℕ, 8020 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨2, 20, 2, 0, by norm_num⟩
private theorem exists_8021 : ∃ w x y z : ℕ, 8021 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨88, 3, 5, 0, by norm_num⟩
private theorem exists_8022 : ∃ w x y z : ℕ, 8022 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨81, 0, 9, 1, by norm_num⟩
private theorem exists_8023 : ∃ w x y z : ℕ, 8023 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨79, 12, 3, 0, by norm_num⟩
private theorem exists_8024 : ∃ w x y z : ℕ, 8024 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨65, 7, 12, 0, by norm_num⟩
private theorem exists_8025 : ∃ w x y z : ℕ, 8025 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨5, 20, 0, 0, by norm_num⟩
private theorem exists_8026 : ∃ w x y z : ℕ, 8026 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨79, 12, 3, 1, by norm_num⟩
private theorem exists_8027 : ∃ w x y z : ℕ, 8027 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨5, 20, 1, 0, by norm_num⟩
private theorem exists_8028 : ∃ w x y z : ℕ, 8028 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨87, 3, 6, 0, by norm_num⟩
private theorem exists_8029 : ∃ w x y z : ℕ, 8029 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨22, 19, 7, 0, by norm_num⟩
private theorem exists_8030 : ∃ w x y z : ℕ, 8030 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨63, 15, 7, 0, by norm_num⟩
private theorem exists_8031 : ∃ w x y z : ℕ, 8031 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨34, 19, 2, 0, by norm_num⟩
private theorem exists_8032 : ∃ w x y z : ℕ, 8032 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨4, 20, 2, 0, by norm_num⟩
private theorem exists_8033 : ∃ w x y z : ℕ, 8033 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨63, 15, 7, 1, by norm_num⟩
private theorem exists_8034 : ∃ w x y z : ℕ, 8034 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨34, 19, 2, 1, by norm_num⟩
private theorem exists_8035 : ∃ w x y z : ℕ, 8035 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨87, 6, 5, 0, by norm_num⟩
private theorem exists_8036 : ∃ w x y z : ℕ, 8036 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨6, 20, 0, 0, by norm_num⟩
private theorem exists_8037 : ∃ w x y z : ℕ, 8037 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨76, 13, 2, 2, by norm_num⟩
private theorem exists_8038 : ∃ w x y z : ℕ, 8038 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨6, 20, 1, 0, by norm_num⟩
private theorem exists_8039 : ∃ w x y z : ℕ, 8039 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 4, 3, 0, by norm_num⟩
private theorem exists_8040 : ∃ w x y z : ℕ, 8040 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨87, 7, 4, 0, by norm_num⟩
private theorem exists_8041 : ∃ w x y z : ℕ, 8041 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨47, 18, 0, 0, by norm_num⟩
private theorem exists_8042 : ∃ w x y z : ℕ, 8042 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨79, 7, 9, 0, by norm_num⟩
private theorem exists_8043 : ∃ w x y z : ℕ, 8043 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨47, 18, 1, 0, by norm_num⟩
private theorem exists_8044 : ∃ w x y z : ℕ, 8044 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨86, 6, 6, 0, by norm_num⟩
private theorem exists_8045 : ∃ w x y z : ℕ, 8045 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨79, 7, 9, 1, by norm_num⟩
private theorem exists_8046 : ∃ w x y z : ℕ, 8046 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 5, 0, 0, by norm_num⟩
private theorem exists_8047 : ∃ w x y z : ℕ, 8047 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨36, 1, 15, 0, by norm_num⟩
private theorem exists_8048 : ∃ w x y z : ℕ, 8048 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 5, 1, 0, by norm_num⟩
private theorem exists_8049 : ∃ w x y z : ℕ, 8049 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨56, 17, 0, 0, by norm_num⟩
private theorem exists_8050 : ∃ w x y z : ℕ, 8050 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 1, 4, 0, by norm_num⟩
private theorem exists_8051 : ∃ w x y z : ℕ, 8051 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨56, 17, 1, 0, by norm_num⟩
private theorem exists_8052 : ∃ w x y z : ℕ, 8052 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨6, 20, 2, 0, by norm_num⟩
private theorem exists_8053 : ∃ w x y z : ℕ, 8053 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨68, 15, 3, 0, by norm_num⟩
private theorem exists_8054 : ∃ w x y z : ℕ, 8054 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨0, 20, 3, 0, by norm_num⟩
private theorem exists_8055 : ∃ w x y z : ℕ, 8055 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨82, 11, 0, 0, by norm_num⟩
private theorem exists_8056 : ∃ w x y z : ℕ, 8056 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨84, 10, 0, 0, by norm_num⟩
private theorem exists_8057 : ∃ w x y z : ℕ, 8057 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨82, 11, 1, 0, by norm_num⟩
private theorem exists_8058 : ∃ w x y z : ℕ, 8058 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨84, 10, 1, 0, by norm_num⟩
private theorem exists_8059 : ∃ w x y z : ℕ, 8059 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨22, 17, 11, 0, by norm_num⟩
private theorem exists_8060 : ∃ w x y z : ℕ, 8060 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨82, 11, 1, 1, by norm_num⟩
private theorem exists_8061 : ∃ w x y z : ℕ, 8061 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨84, 10, 1, 1, by norm_num⟩
private theorem exists_8062 : ∃ w x y z : ℕ, 8062 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 5, 2, 0, by norm_num⟩
private theorem exists_8063 : ∃ w x y z : ℕ, 8063 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨3, 20, 3, 0, by norm_num⟩
private theorem exists_8064 : ∃ w x y z : ℕ, 8064 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨8, 20, 0, 0, by norm_num⟩
private theorem exists_8065 : ∃ w x y z : ℕ, 8065 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨63, 16, 0, 0, by norm_num⟩
private theorem exists_8066 : ∃ w x y z : ℕ, 8066 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨8, 20, 1, 0, by norm_num⟩
private theorem exists_8067 : ∃ w x y z : ℕ, 8067 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨63, 16, 1, 0, by norm_num⟩
private theorem exists_8068 : ∃ w x y z : ℕ, 8068 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨62, 16, 4, 0, by norm_num⟩
private theorem exists_8069 : ∃ w x y z : ℕ, 8069 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨34, 19, 3, 0, by norm_num⟩
private theorem exists_8070 : ∃ w x y z : ℕ, 8070 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨4, 20, 3, 0, by norm_num⟩
private theorem exists_8071 : ∃ w x y z : ℕ, 8071 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨82, 11, 2, 0, by norm_num⟩
private theorem exists_8072 : ∃ w x y z : ℕ, 8072 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨84, 10, 2, 0, by norm_num⟩
private theorem exists_8073 : ∃ w x y z : ℕ, 8073 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨73, 14, 0, 0, by norm_num⟩
private theorem exists_8074 : ∃ w x y z : ℕ, 8074 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨23, 19, 7, 0, by norm_num⟩
private theorem exists_8075 : ∃ w x y z : ℕ, 8075 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨73, 14, 1, 0, by norm_num⟩
private theorem exists_8076 : ∃ w x y z : ℕ, 8076 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 3, 4, 0, by norm_num⟩
private theorem exists_8077 : ∃ w x y z : ℕ, 8077 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨23, 19, 7, 1, by norm_num⟩
private theorem exists_8078 : ∃ w x y z : ℕ, 8078 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨73, 14, 1, 1, by norm_num⟩
private theorem exists_8079 : ∃ w x y z : ℕ, 8079 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨5, 20, 3, 0, by norm_num⟩
private theorem exists_8080 : ∃ w x y z : ℕ, 8080 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨8, 20, 2, 0, by norm_num⟩
private theorem exists_8081 : ∃ w x y z : ℕ, 8081 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨87, 8, 0, 0, by norm_num⟩
private theorem exists_8082 : ∃ w x y z : ℕ, 8082 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨85, 9, 4, 0, by norm_num⟩
private theorem exists_8083 : ∃ w x y z : ℕ, 8083 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨87, 8, 1, 0, by norm_num⟩
private theorem exists_8084 : ∃ w x y z : ℕ, 8084 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨35, 19, 0, 0, by norm_num⟩
private theorem exists_8085 : ∃ w x y z : ℕ, 8085 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨84, 7, 7, 0, by norm_num⟩
private theorem exists_8086 : ∃ w x y z : ℕ, 8086 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨35, 19, 1, 0, by norm_num⟩
private theorem exists_8087 : ∃ w x y z : ℕ, 8087 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨88, 7, 0, 0, by norm_num⟩
private theorem exists_8088 : ∃ w x y z : ℕ, 8088 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨88, 6, 4, 0, by norm_num⟩
private theorem exists_8089 : ∃ w x y z : ℕ, 8089 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨88, 7, 1, 0, by norm_num⟩
private theorem exists_8090 : ∃ w x y z : ℕ, 8090 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨6, 20, 3, 0, by norm_num⟩
private theorem exists_8091 : ∃ w x y z : ℕ, 8091 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨82, 7, 8, 0, by norm_num⟩
private theorem exists_8092 : ∃ w x y z : ℕ, 8092 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨78, 2, 10, 0, by norm_num⟩
private theorem exists_8093 : ∃ w x y z : ℕ, 8093 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨18, 15, 13, 0, by norm_num⟩
private theorem exists_8094 : ∃ w x y z : ℕ, 8094 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨82, 7, 8, 1, by norm_num⟩
private theorem exists_8095 : ∃ w x y z : ℕ, 8095 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨47, 18, 3, 0, by norm_num⟩
private theorem exists_8096 : ∃ w x y z : ℕ, 8096 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨18, 15, 13, 1, by norm_num⟩
private theorem exists_8097 : ∃ w x y z : ℕ, 8097 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨87, 8, 2, 0, by norm_num⟩
private theorem exists_8098 : ∃ w x y z : ℕ, 8098 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨52, 10, 13, 0, by norm_num⟩
private theorem exists_8099 : ∃ w x y z : ℕ, 8099 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨50, 17, 7, 0, by norm_num⟩
private theorem exists_8100 : ∃ w x y z : ℕ, 8100 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 0, 0, 0, by norm_num⟩
private theorem exists_8101 : ∃ w x y z : ℕ, 8101 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 1, 0, 0, by norm_num⟩
private theorem exists_8102 : ∃ w x y z : ℕ, 8102 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 0, 1, 0, by norm_num⟩
private theorem exists_8103 : ∃ w x y z : ℕ, 8103 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 1, 1, 0, by norm_num⟩
private theorem exists_8104 : ∃ w x y z : ℕ, 8104 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨23, 17, 11, 0, by norm_num⟩
private theorem exists_8105 : ∃ w x y z : ℕ, 8105 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨74, 13, 6, 0, by norm_num⟩
private theorem exists_8106 : ∃ w x y z : ℕ, 8106 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨5, 11, 15, 0, by norm_num⟩
private theorem exists_8107 : ∃ w x y z : ℕ, 8107 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨45, 18, 5, 0, by norm_num⟩
private theorem exists_8108 : ∃ w x y z : ℕ, 8108 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 2, 0, 0, by norm_num⟩
private theorem exists_8109 : ∃ w x y z : ℕ, 8109 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨82, 11, 3, 0, by norm_num⟩
private theorem exists_8110 : ∃ w x y z : ℕ, 8110 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 2, 1, 0, by norm_num⟩
private theorem exists_8111 : ∃ w x y z : ℕ, 8111 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨78, 3, 10, 0, by norm_num⟩
private theorem exists_8112 : ∃ w x y z : ℕ, 8112 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨39, 13, 13, 0, by norm_num⟩
private theorem exists_8113 : ∃ w x y z : ℕ, 8113 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 4, 4, 0, by norm_num⟩
private theorem exists_8114 : ∃ w x y z : ℕ, 8114 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨67, 15, 5, 0, by norm_num⟩
private theorem exists_8115 : ∃ w x y z : ℕ, 8115 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨61, 0, 13, 0, by norm_num⟩
private theorem exists_8116 : ∃ w x y z : ℕ, 8116 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 0, 2, 0, by norm_num⟩
private theorem exists_8117 : ∃ w x y z : ℕ, 8117 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 1, 2, 0, by norm_num⟩
private theorem exists_8118 : ∃ w x y z : ℕ, 8118 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨8, 20, 3, 0, by norm_num⟩
private theorem exists_8119 : ∃ w x y z : ℕ, 8119 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨63, 16, 3, 0, by norm_num⟩
private theorem exists_8120 : ∃ w x y z : ℕ, 8120 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨61, 15, 8, 0, by norm_num⟩
private theorem exists_8121 : ∃ w x y z : ℕ, 8121 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨11, 20, 0, 0, by norm_num⟩
private theorem exists_8122 : ∃ w x y z : ℕ, 8122 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨34, 6, 15, 0, by norm_num⟩
private theorem exists_8123 : ∃ w x y z : ℕ, 8123 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨11, 20, 1, 0, by norm_num⟩
private theorem exists_8124 : ∃ w x y z : ℕ, 8124 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 2, 2, 0, by norm_num⟩
private theorem exists_8125 : ∃ w x y z : ℕ, 8125 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨86, 9, 0, 0, by norm_num⟩
private theorem exists_8126 : ∃ w x y z : ℕ, 8126 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨77, 13, 0, 0, by norm_num⟩
private theorem exists_8127 : ∃ w x y z : ℕ, 8127 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 3, 0, 0, by norm_num⟩
private theorem exists_8128 : ∃ w x y z : ℕ, 8128 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨80, 12, 0, 0, by norm_num⟩
private theorem exists_8129 : ∃ w x y z : ℕ, 8129 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 3, 1, 0, by norm_num⟩
private theorem exists_8130 : ∃ w x y z : ℕ, 8130 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨80, 12, 1, 0, by norm_num⟩
private theorem exists_8131 : ∃ w x y z : ℕ, 8131 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨76, 11, 8, 0, by norm_num⟩
private theorem exists_8132 : ∃ w x y z : ℕ, 8132 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨2, 20, 4, 0, by norm_num⟩
private theorem exists_8133 : ∃ w x y z : ℕ, 8133 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨32, 19, 5, 0, by norm_num⟩
private theorem exists_8134 : ∃ w x y z : ℕ, 8134 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨76, 11, 8, 1, by norm_num⟩
private theorem exists_8135 : ∃ w x y z : ℕ, 8135 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨87, 8, 3, 0, by norm_num⟩
private theorem exists_8136 : ∃ w x y z : ℕ, 8136 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨69, 15, 0, 0, by norm_num⟩
private theorem exists_8137 : ∃ w x y z : ℕ, 8137 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 6, 0, 0, by norm_num⟩
private theorem exists_8138 : ∃ w x y z : ℕ, 8138 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨69, 15, 1, 0, by norm_num⟩
private theorem exists_8139 : ∃ w x y z : ℕ, 8139 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 6, 1, 0, by norm_num⟩
private theorem exists_8140 : ∃ w x y z : ℕ, 8140 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨89, 6, 0, 1, by norm_num⟩
private theorem exists_8141 : ∃ w x y z : ℕ, 8141 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨86, 9, 2, 0, by norm_num⟩
private theorem exists_8142 : ∃ w x y z : ℕ, 8142 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨77, 13, 2, 0, by norm_num⟩
private theorem exists_8143 : ∃ w x y z : ℕ, 8143 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨90, 3, 2, 0, by norm_num⟩
private theorem exists_8144 : ∃ w x y z : ℕ, 8144 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨12, 20, 0, 0, by norm_num⟩
private theorem exists_8145 : ∃ w x y z : ℕ, 8145 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨55, 16, 8, 0, by norm_num⟩
private theorem exists_8146 : ∃ w x y z : ℕ, 8146 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨12, 20, 1, 0, by norm_num⟩
private theorem exists_8147 : ∃ w x y z : ℕ, 8147 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨45, 12, 13, 0, by norm_num⟩
private theorem exists_8148 : ∃ w x y z : ℕ, 8148 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨78, 4, 10, 0, by norm_num⟩
private theorem exists_8149 : ∃ w x y z : ℕ, 8149 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨12, 20, 1, 1, by norm_num⟩
private theorem exists_8150 : ∃ w x y z : ℕ, 8150 = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 :=
  ⟨20, 10, 15, 0, by norm_num⟩
private theorem exists_block_8001_8020 (n : ℕ) (hlo : 8001 ≤ n) (hhi : n ≤ 8020) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · exact exists_8001
  · exact exists_8002
  · exact exists_8003
  · exact exists_8004
  · exact exists_8005
  · exact exists_8006
  · exact exists_8007
  · exact exists_8008
  · exact exists_8009
  · exact exists_8010
  · exact exists_8011
  · exact exists_8012
  · exact exists_8013
  · exact exists_8014
  · exact exists_8015
  · exact exists_8016
  · exact exists_8017
  · exact exists_8018
  · exact exists_8019
  · exact exists_8020
private theorem exists_block_8021_8040 (n : ℕ) (hlo : 8021 ≤ n) (hhi : n ≤ 8040) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · exact exists_8021
  · exact exists_8022
  · exact exists_8023
  · exact exists_8024
  · exact exists_8025
  · exact exists_8026
  · exact exists_8027
  · exact exists_8028
  · exact exists_8029
  · exact exists_8030
  · exact exists_8031
  · exact exists_8032
  · exact exists_8033
  · exact exists_8034
  · exact exists_8035
  · exact exists_8036
  · exact exists_8037
  · exact exists_8038
  · exact exists_8039
  · exact exists_8040
private theorem exists_block_8041_8060 (n : ℕ) (hlo : 8041 ≤ n) (hhi : n ≤ 8060) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · exact exists_8041
  · exact exists_8042
  · exact exists_8043
  · exact exists_8044
  · exact exists_8045
  · exact exists_8046
  · exact exists_8047
  · exact exists_8048
  · exact exists_8049
  · exact exists_8050
  · exact exists_8051
  · exact exists_8052
  · exact exists_8053
  · exact exists_8054
  · exact exists_8055
  · exact exists_8056
  · exact exists_8057
  · exact exists_8058
  · exact exists_8059
  · exact exists_8060
private theorem exists_block_8061_8080 (n : ℕ) (hlo : 8061 ≤ n) (hhi : n ≤ 8080) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · exact exists_8061
  · exact exists_8062
  · exact exists_8063
  · exact exists_8064
  · exact exists_8065
  · exact exists_8066
  · exact exists_8067
  · exact exists_8068
  · exact exists_8069
  · exact exists_8070
  · exact exists_8071
  · exact exists_8072
  · exact exists_8073
  · exact exists_8074
  · exact exists_8075
  · exact exists_8076
  · exact exists_8077
  · exact exists_8078
  · exact exists_8079
  · exact exists_8080
private theorem exists_block_8081_8100 (n : ℕ) (hlo : 8081 ≤ n) (hhi : n ≤ 8100) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · exact exists_8081
  · exact exists_8082
  · exact exists_8083
  · exact exists_8084
  · exact exists_8085
  · exact exists_8086
  · exact exists_8087
  · exact exists_8088
  · exact exists_8089
  · exact exists_8090
  · exact exists_8091
  · exact exists_8092
  · exact exists_8093
  · exact exists_8094
  · exact exists_8095
  · exact exists_8096
  · exact exists_8097
  · exact exists_8098
  · exact exists_8099
  · exact exists_8100
private theorem exists_block_8101_8120 (n : ℕ) (hlo : 8101 ≤ n) (hhi : n ≤ 8120) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · exact exists_8101
  · exact exists_8102
  · exact exists_8103
  · exact exists_8104
  · exact exists_8105
  · exact exists_8106
  · exact exists_8107
  · exact exists_8108
  · exact exists_8109
  · exact exists_8110
  · exact exists_8111
  · exact exists_8112
  · exact exists_8113
  · exact exists_8114
  · exact exists_8115
  · exact exists_8116
  · exact exists_8117
  · exact exists_8118
  · exact exists_8119
  · exact exists_8120
private theorem exists_block_8121_8140 (n : ℕ) (hlo : 8121 ≤ n) (hhi : n ≤ 8140) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · exact exists_8121
  · exact exists_8122
  · exact exists_8123
  · exact exists_8124
  · exact exists_8125
  · exact exists_8126
  · exact exists_8127
  · exact exists_8128
  · exact exists_8129
  · exact exists_8130
  · exact exists_8131
  · exact exists_8132
  · exact exists_8133
  · exact exists_8134
  · exact exists_8135
  · exact exists_8136
  · exact exists_8137
  · exact exists_8138
  · exact exists_8139
  · exact exists_8140
private theorem exists_block_8141_8150 (n : ℕ) (hlo : 8141 ≤ n) (hhi : n ≤ 8150) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  interval_cases n
  · exact exists_8141
  · exact exists_8142
  · exact exists_8143
  · exact exists_8144
  · exact exists_8145
  · exact exists_8146
  · exact exists_8147
  · exact exists_8148
  · exact exists_8149
  · exact exists_8150

private theorem exists_of_range (n : ℕ) (hn : 8000 < n) (hN : n ≤ 8150) :
    ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4 := by
  rcases Nat.lt_or_ge n 8021 with h8021 | h8021
  · exact exists_block_8001_8020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h8021)
  rcases Nat.lt_or_ge n 8041 with h8041 | h8041
  · exact exists_block_8021_8040 n h8021 (Nat.lt_succ_iff.mp h8041)
  rcases Nat.lt_or_ge n 8061 with h8061 | h8061
  · exact exists_block_8041_8060 n h8041 (Nat.lt_succ_iff.mp h8061)
  rcases Nat.lt_or_ge n 8081 with h8081 | h8081
  · exact exists_block_8061_8080 n h8061 (Nat.lt_succ_iff.mp h8081)
  rcases Nat.lt_or_ge n 8101 with h8101 | h8101
  · exact exists_block_8081_8100 n h8081 (Nat.lt_succ_iff.mp h8101)
  rcases Nat.lt_or_ge n 8121 with h8121 | h8121
  · exact exists_block_8101_8120 n h8101 (Nat.lt_succ_iff.mp h8121)
  rcases Nat.lt_or_ge n 8141 with h8141 | h8141
  · exact exists_block_8121_8140 n h8121 (Nat.lt_succ_iff.mp h8141)
  exact exists_block_8141_8150 n h8141 hN

def H1 : Prop :=
  ∀ n : ℕ, 8000 < n → n ≤ 8150 → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

def H2 : Prop :=
  ∀ n : ℕ, 8150 < n → 4999 < n → ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_3_R1_H2_R1.H2 := by
  intro h1 h2 n c0 hl
  rcases Nat.lt_or_ge 8150 n with h | h
  · exact h2 n h c0
  · exact h1 n hl h

end OMA.R_OeisA262824_conjecture_3_R1_H2_R1_H2_R1
