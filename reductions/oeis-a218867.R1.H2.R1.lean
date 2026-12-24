import OMAReductions.R_oeis_a218867_R1
import Mathlib

/-
  Every n with 50150 < n ≤ 50300 has a prime pair (p, q) counted by A218867.
  The leftover is every n > 50300.
-/

namespace OMA.R_oeis_a218867_R1_H2_R1

open OMA.S_oeis_a218867

private theorem exists_50151 : ∃ p q : ℕ, Counted 50151 p q :=
  ⟨50123, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50152 : ∃ p q : ℕ, Counted 50152 p q :=
  ⟨50231, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50153 : ∃ p q : ℕ, Counted 50153 p q :=
  ⟨48491, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50154 : ∃ p q : ℕ, Counted 50154 p q :=
  ⟨50051, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50155 : ∃ p q : ℕ, Counted 50155 p q :=
  ⟨48677, 739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50156 : ∃ p q : ℕ, Counted 50156 p q :=
  ⟨49667, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50157 : ∃ p q : ℕ, Counted 50157 p q :=
  ⟨48761, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50158 : ∃ p q : ℕ, Counted 50158 p q :=
  ⟨50387, 229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50159 : ∃ p q : ℕ, Counted 50159 p q :=
  ⟨48821, 223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50160 : ∃ p q : ℕ, Counted 50160 p q :=
  ⟨50123, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50161 : ∃ p q : ℕ, Counted 50161 p q :=
  ⟨50123, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50162 : ∃ p q : ℕ, Counted 50162 p q :=
  ⟨50123, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50163 : ∃ p q : ℕ, Counted 50163 p q :=
  ⟨46751, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50164 : ∃ p q : ℕ, Counted 50164 p q :=
  ⟨50231, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50165 : ∃ p q : ℕ, Counted 50165 p q :=
  ⟨50123, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50166 : ∃ p q : ℕ, Counted 50166 p q :=
  ⟨50123, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50167 : ∃ p q : ℕ, Counted 50167 p q :=
  ⟨48821, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50168 : ∃ p q : ℕ, Counted 50168 p q :=
  ⟨49787, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50169 : ∃ p q : ℕ, Counted 50169 p q :=
  ⟨48413, 439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50170 : ∃ p q : ℕ, Counted 50170 p q :=
  ⟨50333, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50171 : ∃ p q : ℕ, Counted 50171 p q :=
  ⟨45557, 769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50172 : ∃ p q : ℕ, Counted 50172 p q :=
  ⟨49943, 229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50173 : ∃ p q : ℕ, Counted 50173 p q :=
  ⟨49787, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50174 : ∃ p q : ℕ, Counted 50174 p q :=
  ⟨49037, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50175 : ∃ p q : ℕ, Counted 50175 p q :=
  ⟨50123, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50176 : ∃ p q : ℕ, Counted 50176 p q :=
  ⟨52883, 2707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50177 : ∃ p q : ℕ, Counted 50177 p q :=
  ⟨44123, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50178 : ∃ p q : ℕ, Counted 50178 p q :=
  ⟨50051, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50179 : ∃ p q : ℕ, Counted 50179 p q :=
  ⟨49481, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50180 : ∃ p q : ℕ, Counted 50180 p q :=
  ⟨50123, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50181 : ∃ p q : ℕ, Counted 50181 p q :=
  ⟨48593, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50182 : ∃ p q : ℕ, Counted 50182 p q :=
  ⟨50291, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50183 : ∃ p q : ℕ, Counted 50183 p q :=
  ⟨48341, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50184 : ∃ p q : ℕ, Counted 50184 p q :=
  ⟨49787, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50185 : ∃ p q : ℕ, Counted 50185 p q :=
  ⟨50051, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50186 : ∃ p q : ℕ, Counted 50186 p q :=
  ⟨47717, 823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50187 : ∃ p q : ℕ, Counted 50187 p q :=
  ⟨46751, 859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50188 : ∃ p q : ℕ, Counted 50188 p q :=
  ⟨50231, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50189 : ∃ p q : ℕ, Counted 50189 p q :=
  ⟨49787, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50190 : ∃ p q : ℕ, Counted 50190 p q :=
  ⟨50123, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50191 : ∃ p q : ℕ, Counted 50191 p q :=
  ⟨49433, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50192 : ∃ p q : ℕ, Counted 50192 p q :=
  ⟨49811, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50193 : ∃ p q : ℕ, Counted 50193 p q :=
  ⟨48677, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50194 : ∃ p q : ℕ, Counted 50194 p q :=
  ⟨50231, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50195 : ∃ p q : ℕ, Counted 50195 p q :=
  ⟨49433, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50196 : ∃ p q : ℕ, Counted 50196 p q :=
  ⟨48413, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50197 : ∃ p q : ℕ, Counted 50197 p q :=
  ⟨50123, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50198 : ∃ p q : ℕ, Counted 50198 p q :=
  ⟨49367, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50199 : ∃ p q : ℕ, Counted 50199 p q :=
  ⟨50123, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50200 : ∃ p q : ℕ, Counted 50200 p q :=
  ⟨50363, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50201 : ∃ p q : ℕ, Counted 50201 p q :=
  ⟨50123, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50202 : ∃ p q : ℕ, Counted 50202 p q :=
  ⟨50123, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50203 : ∃ p q : ℕ, Counted 50203 p q :=
  ⟨44537, 2833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50204 : ∃ p q : ℕ, Counted 50204 p q :=
  ⟨45557, 1549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50205 : ∃ p q : ℕ, Counted 50205 p q :=
  ⟨49433, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50206 : ∃ p q : ℕ, Counted 50206 p q :=
  ⟨50333, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50207 : ∃ p q : ℕ, Counted 50207 p q :=
  ⟨20393, 4969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50208 : ∃ p q : ℕ, Counted 50208 p q :=
  ⟨49811, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50209 : ∃ p q : ℕ, Counted 50209 p q :=
  ⟨50123, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50210 : ∃ p q : ℕ, Counted 50210 p q :=
  ⟨48821, 463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50211 : ∃ p q : ℕ, Counted 50211 p q :=
  ⟨49943, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50212 : ∃ p q : ℕ, Counted 50212 p q :=
  ⟨50231, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50213 : ∃ p q : ℕ, Counted 50213 p q :=
  ⟨49811, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50214 : ∃ p q : ℕ, Counted 50214 p q :=
  ⟨50051, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50215 : ∃ p q : ℕ, Counted 50215 p q :=
  ⟨48677, 769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50216 : ∃ p q : ℕ, Counted 50216 p q :=
  ⟨48197, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50217 : ∃ p q : ℕ, Counted 50217 p q :=
  ⟨48821, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50218 : ∃ p q : ℕ, Counted 50218 p q :=
  ⟨50231, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50219 : ∃ p q : ℕ, Counted 50219 p q :=
  ⟨48341, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50220 : ∃ p q : ℕ, Counted 50220 p q :=
  ⟨50123, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50221 : ∃ p q : ℕ, Counted 50221 p q :=
  ⟨49667, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50222 : ∃ p q : ℕ, Counted 50222 p q :=
  ⟨48761, 487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50223 : ∃ p q : ℕ, Counted 50223 p q :=
  ⟨50051, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50224 : ∃ p q : ℕ, Counted 50224 p q :=
  ⟨50231, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50225 : ∃ p q : ℕ, Counted 50225 p q :=
  ⟨49463, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50226 : ∃ p q : ℕ, Counted 50226 p q :=
  ⟨50123, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50227 : ∃ p q : ℕ, Counted 50227 p q :=
  ⟨49433, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50228 : ∃ p q : ℕ, Counted 50228 p q :=
  ⟨49037, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50229 : ∃ p q : ℕ, Counted 50229 p q :=
  ⟨49121, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50230 : ∃ p q : ℕ, Counted 50230 p q :=
  ⟨50333, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50231 : ∃ p q : ℕ, Counted 50231 p q :=
  ⟨45293, 823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50232 : ∃ p q : ℕ, Counted 50232 p q :=
  ⟨50123, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50233 : ∃ p q : ℕ, Counted 50233 p q :=
  ⟨49787, 223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50234 : ∃ p q : ℕ, Counted 50234 p q :=
  ⟨50123, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50235 : ∃ p q : ℕ, Counted 50235 p q :=
  ⟨49463, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50236 : ∃ p q : ℕ, Counted 50236 p q :=
  ⟨50333, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50237 : ∃ p q : ℕ, Counted 50237 p q :=
  ⟨50123, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50238 : ∃ p q : ℕ, Counted 50238 p q :=
  ⟨50231, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50239 : ∃ p q : ℕ, Counted 50239 p q :=
  ⟨49481, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50240 : ∃ p q : ℕ, Counted 50240 p q :=
  ⟨50231, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50241 : ∃ p q : ℕ, Counted 50241 p q :=
  ⟨48413, 457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50242 : ∃ p q : ℕ, Counted 50242 p q :=
  ⟨50591, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50243 : ∃ p q : ℕ, Counted 50243 p q :=
  ⟨49481, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50244 : ∃ p q : ℕ, Counted 50244 p q :=
  ⟨50231, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50245 : ∃ p q : ℕ, Counted 50245 p q :=
  ⟨50231, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50246 : ∃ p q : ℕ, Counted 50246 p q :=
  ⟨49667, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50247 : ∃ p q : ℕ, Counted 50247 p q :=
  ⟨49811, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50248 : ∃ p q : ℕ, Counted 50248 p q :=
  ⟨50291, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50249 : ∃ p q : ℕ, Counted 50249 p q :=
  ⟨50231, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50250 : ∃ p q : ℕ, Counted 50250 p q :=
  ⟨50231, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50251 : ∃ p q : ℕ, Counted 50251 p q :=
  ⟨47657, 1297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50252 : ∃ p q : ℕ, Counted 50252 p q :=
  ⟨50231, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50253 : ∃ p q : ℕ, Counted 50253 p q :=
  ⟨49481, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50254 : ∃ p q : ℕ, Counted 50254 p q :=
  ⟨50291, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50255 : ∃ p q : ℕ, Counted 50255 p q :=
  ⟨48593, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50256 : ∃ p q : ℕ, Counted 50256 p q :=
  ⟨49943, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50257 : ∃ p q : ℕ, Counted 50257 p q :=
  ⟨50231, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50258 : ∃ p q : ℕ, Counted 50258 p q :=
  ⟨49211, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50259 : ∃ p q : ℕ, Counted 50259 p q :=
  ⟨50231, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50260 : ∃ p q : ℕ, Counted 50260 p q :=
  ⟨50363, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50261 : ∃ p q : ℕ, Counted 50261 p q :=
  ⟨49787, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50262 : ∃ p q : ℕ, Counted 50262 p q :=
  ⟨45293, 4969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50263 : ∃ p q : ℕ, Counted 50263 p q :=
  ⟨49037, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50264 : ∃ p q : ℕ, Counted 50264 p q :=
  ⟨49433, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50265 : ∃ p q : ℕ, Counted 50265 p q :=
  ⟨49037, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50266 : ∃ p q : ℕ, Counted 50266 p q :=
  ⟨50333, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50267 : ∃ p q : ℕ, Counted 50267 p q :=
  ⟨33773, 2749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50268 : ∃ p q : ℕ, Counted 50268 p q :=
  ⟨50231, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50269 : ∃ p q : ℕ, Counted 50269 p q :=
  ⟨50231, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50270 : ∃ p q : ℕ, Counted 50270 p q :=
  ⟨50231, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50271 : ∃ p q : ℕ, Counted 50271 p q :=
  ⟨50123, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50272 : ∃ p q : ℕ, Counted 50272 p q :=
  ⟨50291, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50273 : ∃ p q : ℕ, Counted 50273 p q :=
  ⟨50231, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50274 : ∃ p q : ℕ, Counted 50274 p q :=
  ⟨50231, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50275 : ∃ p q : ℕ, Counted 50275 p q :=
  ⟨49481, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50276 : ∃ p q : ℕ, Counted 50276 p q :=
  ⟨49787, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50277 : ∃ p q : ℕ, Counted 50277 p q :=
  ⟨48761, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50278 : ∃ p q : ℕ, Counted 50278 p q :=
  ⟨50291, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50279 : ∃ p q : ℕ, Counted 50279 p q :=
  ⟨49121, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50280 : ∃ p q : ℕ, Counted 50280 p q :=
  ⟨50051, 229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50281 : ∃ p q : ℕ, Counted 50281 p q :=
  ⟨50123, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50282 : ∃ p q : ℕ, Counted 50282 p q :=
  ⟨48821, 487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50283 : ∃ p q : ℕ, Counted 50283 p q :=
  ⟨50231, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50284 : ∃ p q : ℕ, Counted 50284 p q :=
  ⟨50291, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50285 : ∃ p q : ℕ, Counted 50285 p q :=
  ⟨49811, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50286 : ∃ p q : ℕ, Counted 50286 p q :=
  ⟨50123, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50287 : ∃ p q : ℕ, Counted 50287 p q :=
  ⟨48413, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50288 : ∃ p q : ℕ, Counted 50288 p q :=
  ⟨50231, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50289 : ∃ p q : ℕ, Counted 50289 p q :=
  ⟨49037, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50290 : ∃ p q : ℕ, Counted 50290 p q :=
  ⟨50333, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50291 : ∃ p q : ℕ, Counted 50291 p q :=
  ⟨48413, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50292 : ∃ p q : ℕ, Counted 50292 p q :=
  ⟨49943, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50293 : ∃ p q : ℕ, Counted 50293 p q :=
  ⟨49667, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50294 : ∃ p q : ℕ, Counted 50294 p q :=
  ⟨49463, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50295 : ∃ p q : ℕ, Counted 50295 p q :=
  ⟨50123, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50296 : ∃ p q : ℕ, Counted 50296 p q :=
  ⟨50333, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50297 : ∃ p q : ℕ, Counted 50297 p q :=
  ⟨40823, 1579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50298 : ∃ p q : ℕ, Counted 50298 p q :=
  ⟨50291, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50299 : ∃ p q : ℕ, Counted 50299 p q :=
  ⟨48821, 739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50300 : ∃ p q : ℕ, Counted 50300 p q :=
  ⟨50291, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_50151_50170 (n : ℕ) (hlo : 50151 ≤ n) (hhi : n ≤ 50170) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_50151
  · exact exists_50152
  · exact exists_50153
  · exact exists_50154
  · exact exists_50155
  · exact exists_50156
  · exact exists_50157
  · exact exists_50158
  · exact exists_50159
  · exact exists_50160
  · exact exists_50161
  · exact exists_50162
  · exact exists_50163
  · exact exists_50164
  · exact exists_50165
  · exact exists_50166
  · exact exists_50167
  · exact exists_50168
  · exact exists_50169
  · exact exists_50170
private theorem exists_block_50171_50190 (n : ℕ) (hlo : 50171 ≤ n) (hhi : n ≤ 50190) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_50171
  · exact exists_50172
  · exact exists_50173
  · exact exists_50174
  · exact exists_50175
  · exact exists_50176
  · exact exists_50177
  · exact exists_50178
  · exact exists_50179
  · exact exists_50180
  · exact exists_50181
  · exact exists_50182
  · exact exists_50183
  · exact exists_50184
  · exact exists_50185
  · exact exists_50186
  · exact exists_50187
  · exact exists_50188
  · exact exists_50189
  · exact exists_50190
private theorem exists_block_50191_50210 (n : ℕ) (hlo : 50191 ≤ n) (hhi : n ≤ 50210) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_50191
  · exact exists_50192
  · exact exists_50193
  · exact exists_50194
  · exact exists_50195
  · exact exists_50196
  · exact exists_50197
  · exact exists_50198
  · exact exists_50199
  · exact exists_50200
  · exact exists_50201
  · exact exists_50202
  · exact exists_50203
  · exact exists_50204
  · exact exists_50205
  · exact exists_50206
  · exact exists_50207
  · exact exists_50208
  · exact exists_50209
  · exact exists_50210
private theorem exists_block_50211_50230 (n : ℕ) (hlo : 50211 ≤ n) (hhi : n ≤ 50230) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_50211
  · exact exists_50212
  · exact exists_50213
  · exact exists_50214
  · exact exists_50215
  · exact exists_50216
  · exact exists_50217
  · exact exists_50218
  · exact exists_50219
  · exact exists_50220
  · exact exists_50221
  · exact exists_50222
  · exact exists_50223
  · exact exists_50224
  · exact exists_50225
  · exact exists_50226
  · exact exists_50227
  · exact exists_50228
  · exact exists_50229
  · exact exists_50230
private theorem exists_block_50231_50250 (n : ℕ) (hlo : 50231 ≤ n) (hhi : n ≤ 50250) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_50231
  · exact exists_50232
  · exact exists_50233
  · exact exists_50234
  · exact exists_50235
  · exact exists_50236
  · exact exists_50237
  · exact exists_50238
  · exact exists_50239
  · exact exists_50240
  · exact exists_50241
  · exact exists_50242
  · exact exists_50243
  · exact exists_50244
  · exact exists_50245
  · exact exists_50246
  · exact exists_50247
  · exact exists_50248
  · exact exists_50249
  · exact exists_50250
private theorem exists_block_50251_50270 (n : ℕ) (hlo : 50251 ≤ n) (hhi : n ≤ 50270) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_50251
  · exact exists_50252
  · exact exists_50253
  · exact exists_50254
  · exact exists_50255
  · exact exists_50256
  · exact exists_50257
  · exact exists_50258
  · exact exists_50259
  · exact exists_50260
  · exact exists_50261
  · exact exists_50262
  · exact exists_50263
  · exact exists_50264
  · exact exists_50265
  · exact exists_50266
  · exact exists_50267
  · exact exists_50268
  · exact exists_50269
  · exact exists_50270
private theorem exists_block_50271_50290 (n : ℕ) (hlo : 50271 ≤ n) (hhi : n ≤ 50290) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_50271
  · exact exists_50272
  · exact exists_50273
  · exact exists_50274
  · exact exists_50275
  · exact exists_50276
  · exact exists_50277
  · exact exists_50278
  · exact exists_50279
  · exact exists_50280
  · exact exists_50281
  · exact exists_50282
  · exact exists_50283
  · exact exists_50284
  · exact exists_50285
  · exact exists_50286
  · exact exists_50287
  · exact exists_50288
  · exact exists_50289
  · exact exists_50290
private theorem exists_block_50291_50300 (n : ℕ) (hlo : 50291 ≤ n) (hhi : n ≤ 50300) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact exists_50291
  · exact exists_50292
  · exact exists_50293
  · exact exists_50294
  · exact exists_50295
  · exact exists_50296
  · exact exists_50297
  · exact exists_50298
  · exact exists_50299
  · exact exists_50300

private theorem exists_of_range (n : ℕ) (hn : 50150 < n) (hN : n ≤ 50300) :
    ∃ p q : ℕ, Counted n p q := by
  rcases Nat.lt_or_ge n 50171 with h50171 | h50171
  · exact exists_block_50151_50170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h50171)
  rcases Nat.lt_or_ge n 50191 with h50191 | h50191
  · exact exists_block_50171_50190 n h50171 (Nat.lt_succ_iff.mp h50191)
  rcases Nat.lt_or_ge n 50211 with h50211 | h50211
  · exact exists_block_50191_50210 n h50191 (Nat.lt_succ_iff.mp h50211)
  rcases Nat.lt_or_ge n 50231 with h50231 | h50231
  · exact exists_block_50211_50230 n h50211 (Nat.lt_succ_iff.mp h50231)
  rcases Nat.lt_or_ge n 50251 with h50251 | h50251
  · exact exists_block_50231_50250 n h50231 (Nat.lt_succ_iff.mp h50251)
  rcases Nat.lt_or_ge n 50271 with h50271 | h50271
  · exact exists_block_50251_50270 n h50251 (Nat.lt_succ_iff.mp h50271)
  rcases Nat.lt_or_ge n 50291 with h50291 | h50291
  · exact exists_block_50271_50290 n h50271 (Nat.lt_succ_iff.mp h50291)
  exact exists_block_50291_50300 n h50291 hN

def H1 : Prop :=
  ∀ n : ℕ, 50150 < n → n ≤ 50300 → ∃ p q : ℕ, Counted n p q

def H2 : Prop :=
  ∀ n : ℕ, 50300 < n → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a218867_R1.H2 := by
  intro h1 h2 n hn hgt hne
  rcases Nat.lt_or_ge 50300 n with h | h
  · exact h2 n h hgt hne
  · exact h1 n hn h

end OMA.R_oeis_a218867_R1_H2_R1
