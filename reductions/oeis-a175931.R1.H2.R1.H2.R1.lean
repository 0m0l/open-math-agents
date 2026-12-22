import OMAReductions.R_oeis_a175931_R1_H2_R1
import Mathlib

/-
  Every m with 4239 < m ≤ 4389 satisfies the leftover claim of oeis-a175931.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (4089 < m ≤ 4239).
  The leftover is every m > 4389.
-/

namespace OMA.R_oeis_a175931_R1_H2_R1_H2_R1

private theorem exists_4240 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4240 ∧ 2*v < 4240 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4240-u)-1).Prime ∧ (6*(4240-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4240-v)-1).Prime ∧ (6*(4240-v)+1).Prime :=
  ⟨5, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4241 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4241 ∧ 2*v < 4241 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4241-u)-1).Prime ∧ (6*(4241-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4241-v)-1).Prime ∧ (6*(4241-v)+1).Prime :=
  ⟨23, 528, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4242 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4242 ∧ 2*v < 4242 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4242-u)-1).Prime ∧ (6*(4242-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4242-v)-1).Prime ∧ (6*(4242-v)+1).Prime :=
  ⟨7, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4243 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4243 ∧ 2*v < 4243 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4243-u)-1).Prime ∧ (6*(4243-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4243-v)-1).Prime ∧ (6*(4243-v)+1).Prime :=
  ⟨25, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4244 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4244 ∧ 2*v < 4244 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4244-u)-1).Prime ∧ (6*(4244-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4244-v)-1).Prime ∧ (6*(4244-v)+1).Prime :=
  ⟨72, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4245 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4245 ∧ 2*v < 4245 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4245-u)-1).Prime ∧ (6*(4245-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4245-v)-1).Prime ∧ (6*(4245-v)+1).Prime :=
  ⟨10, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4246 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4246 ∧ 2*v < 4246 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4246-u)-1).Prime ∧ (6*(4246-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4246-v)-1).Prime ∧ (6*(4246-v)+1).Prime :=
  ⟨1, 298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4247 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4247 ∧ 2*v < 4247 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4247-u)-1).Prime ∧ (6*(4247-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4247-v)-1).Prime ∧ (6*(4247-v)+1).Prime :=
  ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4248 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4248 ∧ 2*v < 4248 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4248-u)-1).Prime ∧ (6*(4248-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4248-v)-1).Prime ∧ (6*(4248-v)+1).Prime :=
  ⟨3, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4249 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4249 ∧ 2*v < 4249 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4249-u)-1).Prime ∧ (6*(4249-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4249-v)-1).Prime ∧ (6*(4249-v)+1).Prime :=
  ⟨32, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4250 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4250 ∧ 2*v < 4250 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4250-u)-1).Prime ∧ (6*(4250-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4250-v)-1).Prime ∧ (6*(4250-v)+1).Prime :=
  ⟨5, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4251 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4251 ∧ 2*v < 4251 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4251-u)-1).Prime ∧ (6*(4251-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4251-v)-1).Prime ∧ (6*(4251-v)+1).Prime :=
  ⟨33, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4252 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4252 ∧ 2*v < 4252 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4252-u)-1).Prime ∧ (6*(4252-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4252-v)-1).Prime ∧ (6*(4252-v)+1).Prime :=
  ⟨7, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4253 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4253 ∧ 2*v < 4253 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4253-u)-1).Prime ∧ (6*(4253-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4253-v)-1).Prime ∧ (6*(4253-v)+1).Prime :=
  ⟨18, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4254 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4254 ∧ 2*v < 4254 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4254-u)-1).Prime ∧ (6*(4254-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4254-v)-1).Prime ∧ (6*(4254-v)+1).Prime :=
  ⟨192, 542, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4255 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4255 ∧ 2*v < 4255 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4255-u)-1).Prime ∧ (6*(4255-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4255-v)-1).Prime ∧ (6*(4255-v)+1).Prime :=
  ⟨10, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4256 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4256 ∧ 2*v < 4256 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4256-u)-1).Prime ∧ (6*(4256-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4256-v)-1).Prime ∧ (6*(4256-v)+1).Prime :=
  ⟨38, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4257 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4257 ∧ 2*v < 4257 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4257-u)-1).Prime ∧ (6*(4257-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4257-v)-1).Prime ∧ (6*(4257-v)+1).Prime :=
  ⟨12, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4258 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4258 ∧ 2*v < 4258 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4258-u)-1).Prime ∧ (6*(4258-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4258-v)-1).Prime ∧ (6*(4258-v)+1).Prime :=
  ⟨23, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4259 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4259 ∧ 2*v < 4259 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4259-u)-1).Prime ∧ (6*(4259-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4259-v)-1).Prime ∧ (6*(4259-v)+1).Prime :=
  ⟨87, 287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4260 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4260 ∧ 2*v < 4260 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4260-u)-1).Prime ∧ (6*(4260-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4260-v)-1).Prime ∧ (6*(4260-v)+1).Prime :=
  ⟨25, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4261 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4261 ∧ 2*v < 4261 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4261-u)-1).Prime ∧ (6*(4261-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4261-v)-1).Prime ∧ (6*(4261-v)+1).Prime :=
  ⟨313, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4262 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4262 ∧ 2*v < 4262 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4262-u)-1).Prime ∧ (6*(4262-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4262-v)-1).Prime ∧ (6*(4262-v)+1).Prime :=
  ⟨17, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4263 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4263 ∧ 2*v < 4263 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4263-u)-1).Prime ∧ (6*(4263-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4263-v)-1).Prime ∧ (6*(4263-v)+1).Prime :=
  ⟨18, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4264 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4264 ∧ 2*v < 4264 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4264-u)-1).Prime ∧ (6*(4264-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4264-v)-1).Prime ∧ (6*(4264-v)+1).Prime :=
  ⟨1, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4265 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4265 ∧ 2*v < 4265 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4265-u)-1).Prime ∧ (6*(4265-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4265-v)-1).Prime ∧ (6*(4265-v)+1).Prime :=
  ⟨2, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4266 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4266 ∧ 2*v < 4266 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4266-u)-1).Prime ∧ (6*(4266-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4266-v)-1).Prime ∧ (6*(4266-v)+1).Prime :=
  ⟨3, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4267 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4267 ∧ 2*v < 4267 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4267-u)-1).Prime ∧ (6*(4267-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4267-v)-1).Prime ∧ (6*(4267-v)+1).Prime :=
  ⟨32, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4268 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4268 ∧ 2*v < 4268 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4268-u)-1).Prime ∧ (6*(4268-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4268-v)-1).Prime ∧ (6*(4268-v)+1).Prime :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4269 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4269 ∧ 2*v < 4269 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4269-u)-1).Prime ∧ (6*(4269-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4269-v)-1).Prime ∧ (6*(4269-v)+1).Prime :=
  ⟨2, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4270 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4270 ∧ 2*v < 4270 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4270-u)-1).Prime ∧ (6*(4270-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4270-v)-1).Prime ∧ (6*(4270-v)+1).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4271 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4271 ∧ 2*v < 4271 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4271-u)-1).Prime ∧ (6*(4271-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4271-v)-1).Prime ∧ (6*(4271-v)+1).Prime :=
  ⟨333, 348, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4272 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4272 ∧ 2*v < 4272 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4272-u)-1).Prime ∧ (6*(4272-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4272-v)-1).Prime ∧ (6*(4272-v)+1).Prime :=
  ⟨5, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4273 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4273 ∧ 2*v < 4273 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4273-u)-1).Prime ∧ (6*(4273-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4273-v)-1).Prime ∧ (6*(4273-v)+1).Prime :=
  ⟨10, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4274 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4274 ∧ 2*v < 4274 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4274-u)-1).Prime ∧ (6*(4274-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4274-v)-1).Prime ∧ (6*(4274-v)+1).Prime :=
  ⟨7, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4275 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4275 ∧ 2*v < 4275 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4275-u)-1).Prime ∧ (6*(4275-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4275-v)-1).Prime ∧ (6*(4275-v)+1).Prime :=
  ⟨12, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4276 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4276 ∧ 2*v < 4276 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4276-u)-1).Prime ∧ (6*(4276-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4276-v)-1).Prime ∧ (6*(4276-v)+1).Prime :=
  ⟨58, 338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4277 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4277 ∧ 2*v < 4277 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4277-u)-1).Prime ∧ (6*(4277-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4277-v)-1).Prime ∧ (6*(4277-v)+1).Prime :=
  ⟨10, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4278 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4278 ∧ 2*v < 4278 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4278-u)-1).Prime ∧ (6*(4278-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4278-v)-1).Prime ∧ (6*(4278-v)+1).Prime :=
  ⟨33, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4279 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4279 ∧ 2*v < 4279 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4279-u)-1).Prime ∧ (6*(4279-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4279-v)-1).Prime ∧ (6*(4279-v)+1).Prime :=
  ⟨12, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4280 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4280 ∧ 2*v < 4280 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4280-u)-1).Prime ∧ (6*(4280-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4280-v)-1).Prime ∧ (6*(4280-v)+1).Prime :=
  ⟨17, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4281 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4281 ∧ 2*v < 4281 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4281-u)-1).Prime ∧ (6*(4281-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4281-v)-1).Prime ∧ (6*(4281-v)+1).Prime :=
  ⟨18, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4282 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4282 ∧ 2*v < 4282 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4282-u)-1).Prime ∧ (6*(4282-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4282-v)-1).Prime ∧ (6*(4282-v)+1).Prime :=
  ⟨47, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4283 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4283 ∧ 2*v < 4283 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4283-u)-1).Prime ∧ (6*(4283-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4283-v)-1).Prime ∧ (6*(4283-v)+1).Prime :=
  ⟨38, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4284 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4284 ∧ 2*v < 4284 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4284-u)-1).Prime ∧ (6*(4284-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4284-v)-1).Prime ∧ (6*(4284-v)+1).Prime :=
  ⟨17, 312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4285 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4285 ∧ 2*v < 4285 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4285-u)-1).Prime ∧ (6*(4285-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4285-v)-1).Prime ∧ (6*(4285-v)+1).Prime :=
  ⟨18, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4286 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4286 ∧ 2*v < 4286 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4286-u)-1).Prime ∧ (6*(4286-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4286-v)-1).Prime ∧ (6*(4286-v)+1).Prime :=
  ⟨23, 268, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4287 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4287 ∧ 2*v < 4287 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4287-u)-1).Prime ∧ (6*(4287-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4287-v)-1).Prime ∧ (6*(4287-v)+1).Prime :=
  ⟨52, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4288 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4288 ∧ 2*v < 4288 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4288-u)-1).Prime ∧ (6*(4288-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4288-v)-1).Prime ∧ (6*(4288-v)+1).Prime :=
  ⟨25, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4289 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4289 ∧ 2*v < 4289 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4289-u)-1).Prime ∧ (6*(4289-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4289-v)-1).Prime ∧ (6*(4289-v)+1).Prime :=
  ⟨72, 542, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4290 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4290 ∧ 2*v < 4290 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4290-u)-1).Prime ∧ (6*(4290-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4290-v)-1).Prime ∧ (6*(4290-v)+1).Prime :=
  ⟨23, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4291 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4291 ∧ 2*v < 4291 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4291-u)-1).Prime ∧ (6*(4291-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4291-v)-1).Prime ∧ (6*(4291-v)+1).Prime :=
  ⟨138, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4292 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4292 ∧ 2*v < 4292 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4292-u)-1).Prime ∧ (6*(4292-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4292-v)-1).Prime ∧ (6*(4292-v)+1).Prime :=
  ⟨25, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4293 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4293 ∧ 2*v < 4293 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4293-u)-1).Prime ∧ (6*(4293-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4293-v)-1).Prime ∧ (6*(4293-v)+1).Prime :=
  ⟨30, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4294 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4294 ∧ 2*v < 4294 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4294-u)-1).Prime ∧ (6*(4294-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4294-v)-1).Prime ∧ (6*(4294-v)+1).Prime :=
  ⟨77, 322, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4295 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4295 ∧ 2*v < 4295 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4295-u)-1).Prime ∧ (6*(4295-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4295-v)-1).Prime ∧ (6*(4295-v)+1).Prime :=
  ⟨32, 77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4296 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4296 ∧ 2*v < 4296 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4296-u)-1).Prime ∧ (6*(4296-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4296-v)-1).Prime ∧ (6*(4296-v)+1).Prime :=
  ⟨33, 143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4297 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4297 ∧ 2*v < 4297 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4297-u)-1).Prime ∧ (6*(4297-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4297-v)-1).Prime ∧ (6*(4297-v)+1).Prime :=
  ⟨30, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4298 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4298 ∧ 2*v < 4298 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4298-u)-1).Prime ∧ (6*(4298-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4298-v)-1).Prime ∧ (6*(4298-v)+1).Prime :=
  ⟨103, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4299 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4299 ∧ 2*v < 4299 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4299-u)-1).Prime ∧ (6*(4299-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4299-v)-1).Prime ∧ (6*(4299-v)+1).Prime :=
  ⟨32, 432, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4300 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4300 ∧ 2*v < 4300 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4300-u)-1).Prime ∧ (6*(4300-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4300-v)-1).Prime ∧ (6*(4300-v)+1).Prime :=
  ⟨33, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4301 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4301 ∧ 2*v < 4301 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4301-u)-1).Prime ∧ (6*(4301-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4301-v)-1).Prime ∧ (6*(4301-v)+1).Prime :=
  ⟨1, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4302 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4302 ∧ 2*v < 4302 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4302-u)-1).Prime ∧ (6*(4302-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4302-v)-1).Prime ∧ (6*(4302-v)+1).Prime :=
  ⟨2, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4303 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4303 ∧ 2*v < 4303 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4303-u)-1).Prime ∧ (6*(4303-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4303-v)-1).Prime ∧ (6*(4303-v)+1).Prime :=
  ⟨3, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4304 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4304 ∧ 2*v < 4304 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4304-u)-1).Prime ∧ (6*(4304-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4304-v)-1).Prime ∧ (6*(4304-v)+1).Prime :=
  ⟨87, 242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4305 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4305 ∧ 2*v < 4305 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4305-u)-1).Prime ∧ (6*(4305-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4305-v)-1).Prime ∧ (6*(4305-v)+1).Prime :=
  ⟨5, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4306 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4306 ∧ 2*v < 4306 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4306-u)-1).Prime ∧ (6*(4306-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4306-v)-1).Prime ∧ (6*(4306-v)+1).Prime :=
  ⟨143, 578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4307 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4307 ∧ 2*v < 4307 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4307-u)-1).Prime ∧ (6*(4307-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4307-v)-1).Prime ∧ (6*(4307-v)+1).Prime :=
  ⟨7, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4308 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4308 ∧ 2*v < 4308 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4308-u)-1).Prime ∧ (6*(4308-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4308-v)-1).Prime ∧ (6*(4308-v)+1).Prime :=
  ⟨45, 238, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4309 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4309 ∧ 2*v < 4309 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4309-u)-1).Prime ∧ (6*(4309-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4309-v)-1).Prime ∧ (6*(4309-v)+1).Prime :=
  ⟨1, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4310 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4310 ∧ 2*v < 4310 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4310-u)-1).Prime ∧ (6*(4310-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4310-v)-1).Prime ∧ (6*(4310-v)+1).Prime :=
  ⟨2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4311 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4311 ∧ 2*v < 4311 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4311-u)-1).Prime ∧ (6*(4311-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4311-v)-1).Prime ∧ (6*(4311-v)+1).Prime :=
  ⟨3, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4312 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4312 ∧ 2*v < 4312 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4312-u)-1).Prime ∧ (6*(4312-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4312-v)-1).Prime ∧ (6*(4312-v)+1).Prime :=
  ⟨12, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4313 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4313 ∧ 2*v < 4313 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4313-u)-1).Prime ∧ (6*(4313-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4313-v)-1).Prime ∧ (6*(4313-v)+1).Prime :=
  ⟨5, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4314 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4314 ∧ 2*v < 4314 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4314-u)-1).Prime ∧ (6*(4314-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4314-v)-1).Prime ∧ (6*(4314-v)+1).Prime :=
  ⟨47, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4315 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4315 ∧ 2*v < 4315 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4315-u)-1).Prime ∧ (6*(4315-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4315-v)-1).Prime ∧ (6*(4315-v)+1).Prime :=
  ⟨7, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4316 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4316 ∧ 2*v < 4316 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4316-u)-1).Prime ∧ (6*(4316-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4316-v)-1).Prime ∧ (6*(4316-v)+1).Prime :=
  ⟨298, 378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4317 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4317 ∧ 2*v < 4317 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4317-u)-1).Prime ∧ (6*(4317-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4317-v)-1).Prime ∧ (6*(4317-v)+1).Prime :=
  ⟨17, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4318 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4318 ∧ 2*v < 4318 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4318-u)-1).Prime ∧ (6*(4318-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4318-v)-1).Prime ∧ (6*(4318-v)+1).Prime :=
  ⟨10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4319 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4319 ∧ 2*v < 4319 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4319-u)-1).Prime ∧ (6*(4319-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4319-v)-1).Prime ∧ (6*(4319-v)+1).Prime :=
  ⟨52, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4320 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4320 ∧ 2*v < 4320 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4320-u)-1).Prime ∧ (6*(4320-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4320-v)-1).Prime ∧ (6*(4320-v)+1).Prime :=
  ⟨12, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4321 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4321 ∧ 2*v < 4321 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4321-u)-1).Prime ∧ (6*(4321-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4321-v)-1).Prime ∧ (6*(4321-v)+1).Prime :=
  ⟨58, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4322 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4322 ∧ 2*v < 4322 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4322-u)-1).Prime ∧ (6*(4322-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4322-v)-1).Prime ∧ (6*(4322-v)+1).Prime :=
  ⟨77, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4323 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4323 ∧ 2*v < 4323 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4323-u)-1).Prime ∧ (6*(4323-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4323-v)-1).Prime ∧ (6*(4323-v)+1).Prime :=
  ⟨1, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4324 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4324 ∧ 2*v < 4324 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4324-u)-1).Prime ∧ (6*(4324-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4324-v)-1).Prime ∧ (6*(4324-v)+1).Prime :=
  ⟨2, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4325 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4325 ∧ 2*v < 4325 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4325-u)-1).Prime ∧ (6*(4325-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4325-v)-1).Prime ∧ (6*(4325-v)+1).Prime :=
  ⟨3, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4326 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4326 ∧ 2*v < 4326 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4326-u)-1).Prime ∧ (6*(4326-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4326-v)-1).Prime ∧ (6*(4326-v)+1).Prime :=
  ⟨18, 378, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4327 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4327 ∧ 2*v < 4327 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4327-u)-1).Prime ∧ (6*(4327-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4327-v)-1).Prime ∧ (6*(4327-v)+1).Prime :=
  ⟨5, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4328 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4328 ∧ 2*v < 4328 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4328-u)-1).Prime ∧ (6*(4328-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4328-v)-1).Prime ∧ (6*(4328-v)+1).Prime :=
  ⟨110, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4329 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4329 ∧ 2*v < 4329 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4329-u)-1).Prime ∧ (6*(4329-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4329-v)-1).Prime ∧ (6*(4329-v)+1).Prime :=
  ⟨7, 357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4330 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4330 ∧ 2*v < 4330 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4330-u)-1).Prime ∧ (6*(4330-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4330-v)-1).Prime ∧ (6*(4330-v)+1).Prime :=
  ⟨30, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4331 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4331 ∧ 2*v < 4331 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4331-u)-1).Prime ∧ (6*(4331-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4331-v)-1).Prime ∧ (6*(4331-v)+1).Prime :=
  ⟨23, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4332 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4332 ∧ 2*v < 4332 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4332-u)-1).Prime ∧ (6*(4332-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4332-v)-1).Prime ∧ (6*(4332-v)+1).Prime :=
  ⟨10, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4333 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4333 ∧ 2*v < 4333 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4333-u)-1).Prime ∧ (6*(4333-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4333-v)-1).Prime ∧ (6*(4333-v)+1).Prime :=
  ⟨25, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4334 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4334 ∧ 2*v < 4334 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4334-u)-1).Prime ∧ (6*(4334-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4334-v)-1).Prime ∧ (6*(4334-v)+1).Prime :=
  ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4335 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4335 ∧ 2*v < 4335 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4335-u)-1).Prime ∧ (6*(4335-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4335-v)-1).Prime ∧ (6*(4335-v)+1).Prime :=
  ⟨2, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4336 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4336 ∧ 2*v < 4336 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4336-u)-1).Prime ∧ (6*(4336-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4336-v)-1).Prime ∧ (6*(4336-v)+1).Prime :=
  ⟨3, 773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4337 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4337 ∧ 2*v < 4337 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4337-u)-1).Prime ∧ (6*(4337-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4337-v)-1).Prime ∧ (6*(4337-v)+1).Prime :=
  ⟨70, 352, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4338 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4338 ∧ 2*v < 4338 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4338-u)-1).Prime ∧ (6*(4338-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4338-v)-1).Prime ∧ (6*(4338-v)+1).Prime :=
  ⟨5, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4339 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4339 ∧ 2*v < 4339 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4339-u)-1).Prime ∧ (6*(4339-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4339-v)-1).Prime ∧ (6*(4339-v)+1).Prime :=
  ⟨17, 72, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4340 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4340 ∧ 2*v < 4340 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4340-u)-1).Prime ∧ (6*(4340-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4340-v)-1).Prime ∧ (6*(4340-v)+1).Prime :=
  ⟨7, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4341 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4341 ∧ 2*v < 4341 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4341-u)-1).Prime ∧ (6*(4341-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4341-v)-1).Prime ∧ (6*(4341-v)+1).Prime :=
  ⟨33, 628, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4342 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4342 ∧ 2*v < 4342 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4342-u)-1).Prime ∧ (6*(4342-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4342-v)-1).Prime ∧ (6*(4342-v)+1).Prime :=
  ⟨107, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4343 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4343 ∧ 2*v < 4343 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4343-u)-1).Prime ∧ (6*(4343-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4343-v)-1).Prime ∧ (6*(4343-v)+1).Prime :=
  ⟨10, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4344 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4344 ∧ 2*v < 4344 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4344-u)-1).Prime ∧ (6*(4344-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4344-v)-1).Prime ∧ (6*(4344-v)+1).Prime :=
  ⟨77, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4345 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4345 ∧ 2*v < 4345 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4345-u)-1).Prime ∧ (6*(4345-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4345-v)-1).Prime ∧ (6*(4345-v)+1).Prime :=
  ⟨12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4346 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4346 ∧ 2*v < 4346 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4346-u)-1).Prime ∧ (6*(4346-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4346-v)-1).Prime ∧ (6*(4346-v)+1).Prime :=
  ⟨38, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4347 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4347 ∧ 2*v < 4347 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4347-u)-1).Prime ∧ (6*(4347-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4347-v)-1).Prime ∧ (6*(4347-v)+1).Prime :=
  ⟨25, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4348 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4348 ∧ 2*v < 4348 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4348-u)-1).Prime ∧ (6*(4348-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4348-v)-1).Prime ∧ (6*(4348-v)+1).Prime :=
  ⟨40, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4349 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4349 ∧ 2*v < 4349 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4349-u)-1).Prime ∧ (6*(4349-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4349-v)-1).Prime ∧ (6*(4349-v)+1).Prime :=
  ⟨177, 287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4350 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4350 ∧ 2*v < 4350 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4350-u)-1).Prime ∧ (6*(4350-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4350-v)-1).Prime ∧ (6*(4350-v)+1).Prime :=
  ⟨17, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4351 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4351 ∧ 2*v < 4351 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4351-u)-1).Prime ∧ (6*(4351-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4351-v)-1).Prime ∧ (6*(4351-v)+1).Prime :=
  ⟨18, 333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4352 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4352 ∧ 2*v < 4352 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4352-u)-1).Prime ∧ (6*(4352-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4352-v)-1).Prime ∧ (6*(4352-v)+1).Prime :=
  ⟨30, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4353 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4353 ∧ 2*v < 4353 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4353-u)-1).Prime ∧ (6*(4353-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4353-v)-1).Prime ∧ (6*(4353-v)+1).Prime :=
  ⟨1, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4354 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4354 ∧ 2*v < 4354 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4354-u)-1).Prime ∧ (6*(4354-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4354-v)-1).Prime ∧ (6*(4354-v)+1).Prime :=
  ⟨2, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4355 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4355 ∧ 2*v < 4355 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4355-u)-1).Prime ∧ (6*(4355-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4355-v)-1).Prime ∧ (6*(4355-v)+1).Prime :=
  ⟨3, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4356 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4356 ∧ 2*v < 4356 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4356-u)-1).Prime ∧ (6*(4356-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4356-v)-1).Prime ∧ (6*(4356-v)+1).Prime :=
  ⟨23, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4357 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4357 ∧ 2*v < 4357 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4357-u)-1).Prime ∧ (6*(4357-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4357-v)-1).Prime ∧ (6*(4357-v)+1).Prime :=
  ⟨5, 287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4358 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4358 ∧ 2*v < 4358 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4358-u)-1).Prime ∧ (6*(4358-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4358-v)-1).Prime ∧ (6*(4358-v)+1).Prime :=
  ⟨25, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4359 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4359 ∧ 2*v < 4359 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4359-u)-1).Prime ∧ (6*(4359-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4359-v)-1).Prime ∧ (6*(4359-v)+1).Prime :=
  ⟨7, 432, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4360 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4360 ∧ 2*v < 4360 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4360-u)-1).Prime ∧ (6*(4360-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4360-v)-1).Prime ∧ (6*(4360-v)+1).Prime :=
  ⟨38, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4361 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4361 ∧ 2*v < 4361 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4361-u)-1).Prime ∧ (6*(4361-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4361-v)-1).Prime ∧ (6*(4361-v)+1).Prime :=
  ⟨143, 578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4362 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4362 ∧ 2*v < 4362 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4362-u)-1).Prime ∧ (6*(4362-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4362-v)-1).Prime ∧ (6*(4362-v)+1).Prime :=
  ⟨10, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4363 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4363 ∧ 2*v < 4363 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4363-u)-1).Prime ∧ (6*(4363-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4363-v)-1).Prime ∧ (6*(4363-v)+1).Prime :=
  ⟨30, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4364 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4364 ∧ 2*v < 4364 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4364-u)-1).Prime ∧ (6*(4364-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4364-v)-1).Prime ∧ (6*(4364-v)+1).Prime :=
  ⟨12, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4365 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4365 ∧ 2*v < 4365 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4365-u)-1).Prime ∧ (6*(4365-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4365-v)-1).Prime ∧ (6*(4365-v)+1).Prime :=
  ⟨32, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4366 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4366 ∧ 2*v < 4366 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4366-u)-1).Prime ∧ (6*(4366-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4366-v)-1).Prime ∧ (6*(4366-v)+1).Prime :=
  ⟨33, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4367 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4367 ∧ 2*v < 4367 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4367-u)-1).Prime ∧ (6*(4367-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4367-v)-1).Prime ∧ (6*(4367-v)+1).Prime :=
  ⟨45, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4368 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4368 ∧ 2*v < 4368 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4368-u)-1).Prime ∧ (6*(4368-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4368-v)-1).Prime ∧ (6*(4368-v)+1).Prime :=
  ⟨205, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4369 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4369 ∧ 2*v < 4369 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4369-u)-1).Prime ∧ (6*(4369-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4369-v)-1).Prime ∧ (6*(4369-v)+1).Prime :=
  ⟨17, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4370 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4370 ∧ 2*v < 4370 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4370-u)-1).Prime ∧ (6*(4370-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4370-v)-1).Prime ∧ (6*(4370-v)+1).Prime :=
  ⟨18, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4371 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4371 ∧ 2*v < 4371 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4371-u)-1).Prime ∧ (6*(4371-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4371-v)-1).Prime ∧ (6*(4371-v)+1).Prime :=
  ⟨38, 448, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4372 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4372 ∧ 2*v < 4372 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4372-u)-1).Prime ∧ (6*(4372-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4372-v)-1).Prime ∧ (6*(4372-v)+1).Prime :=
  ⟨72, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4373 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4373 ∧ 2*v < 4373 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4373-u)-1).Prime ∧ (6*(4373-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4373-v)-1).Prime ∧ (6*(4373-v)+1).Prime :=
  ⟨40, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4374 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4374 ∧ 2*v < 4374 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4374-u)-1).Prime ∧ (6*(4374-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4374-v)-1).Prime ∧ (6*(4374-v)+1).Prime :=
  ⟨52, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4375 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4375 ∧ 2*v < 4375 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4375-u)-1).Prime ∧ (6*(4375-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4375-v)-1).Prime ∧ (6*(4375-v)+1).Prime :=
  ⟨23, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4376 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4376 ∧ 2*v < 4376 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4376-u)-1).Prime ∧ (6*(4376-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4376-v)-1).Prime ∧ (6*(4376-v)+1).Prime :=
  ⟨1, 213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4377 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4377 ∧ 2*v < 4377 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4377-u)-1).Prime ∧ (6*(4377-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4377-v)-1).Prime ∧ (6*(4377-v)+1).Prime :=
  ⟨2, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4378 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4378 ∧ 2*v < 4378 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4378-u)-1).Prime ∧ (6*(4378-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4378-v)-1).Prime ∧ (6*(4378-v)+1).Prime :=
  ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4379 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4379 ∧ 2*v < 4379 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4379-u)-1).Prime ∧ (6*(4379-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4379-v)-1).Prime ∧ (6*(4379-v)+1).Prime :=
  ⟨2, 452, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4380 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4380 ∧ 2*v < 4380 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4380-u)-1).Prime ∧ (6*(4380-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4380-v)-1).Prime ∧ (6*(4380-v)+1).Prime :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4381 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4381 ∧ 2*v < 4381 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4381-u)-1).Prime ∧ (6*(4381-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4381-v)-1).Prime ∧ (6*(4381-v)+1).Prime :=
  ⟨443, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4382 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4382 ∧ 2*v < 4382 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4382-u)-1).Prime ∧ (6*(4382-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4382-v)-1).Prime ∧ (6*(4382-v)+1).Prime :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4383 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4383 ∧ 2*v < 4383 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4383-u)-1).Prime ∧ (6*(4383-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4383-v)-1).Prime ∧ (6*(4383-v)+1).Prime :=
  ⟨138, 220, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4384 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4384 ∧ 2*v < 4384 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4384-u)-1).Prime ∧ (6*(4384-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4384-v)-1).Prime ∧ (6*(4384-v)+1).Prime :=
  ⟨7, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4385 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4385 ∧ 2*v < 4385 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4385-u)-1).Prime ∧ (6*(4385-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4385-v)-1).Prime ∧ (6*(4385-v)+1).Prime :=
  ⟨10, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4386 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4386 ∧ 2*v < 4386 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4386-u)-1).Prime ∧ (6*(4386-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4386-v)-1).Prime ∧ (6*(4386-v)+1).Prime :=
  ⟨448, 543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4387 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4387 ∧ 2*v < 4387 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4387-u)-1).Prime ∧ (6*(4387-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4387-v)-1).Prime ∧ (6*(4387-v)+1).Prime :=
  ⟨10, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4388 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4388 ∧ 2*v < 4388 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4388-u)-1).Prime ∧ (6*(4388-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4388-v)-1).Prime ∧ (6*(4388-v)+1).Prime :=
  ⟨143, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4389 : ∃ u v : ℕ, u ≠ v ∧ 2*u < 4389 ∧ 2*v < 4389 ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(4389-u)-1).Prime ∧ (6*(4389-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(4389-v)-1).Prime ∧ (6*(4389-v)+1).Prime :=
  ⟨12, 172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4240_4259 (m : ℕ) (hlo : 4240 ≤ m) (hhi : m ≤ 4259) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4240
  · exact exists_4241
  · exact exists_4242
  · exact exists_4243
  · exact exists_4244
  · exact exists_4245
  · exact exists_4246
  · exact exists_4247
  · exact exists_4248
  · exact exists_4249
  · exact exists_4250
  · exact exists_4251
  · exact exists_4252
  · exact exists_4253
  · exact exists_4254
  · exact exists_4255
  · exact exists_4256
  · exact exists_4257
  · exact exists_4258
  · exact exists_4259
private theorem exists_block_4260_4279 (m : ℕ) (hlo : 4260 ≤ m) (hhi : m ≤ 4279) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4260
  · exact exists_4261
  · exact exists_4262
  · exact exists_4263
  · exact exists_4264
  · exact exists_4265
  · exact exists_4266
  · exact exists_4267
  · exact exists_4268
  · exact exists_4269
  · exact exists_4270
  · exact exists_4271
  · exact exists_4272
  · exact exists_4273
  · exact exists_4274
  · exact exists_4275
  · exact exists_4276
  · exact exists_4277
  · exact exists_4278
  · exact exists_4279
private theorem exists_block_4280_4299 (m : ℕ) (hlo : 4280 ≤ m) (hhi : m ≤ 4299) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4280
  · exact exists_4281
  · exact exists_4282
  · exact exists_4283
  · exact exists_4284
  · exact exists_4285
  · exact exists_4286
  · exact exists_4287
  · exact exists_4288
  · exact exists_4289
  · exact exists_4290
  · exact exists_4291
  · exact exists_4292
  · exact exists_4293
  · exact exists_4294
  · exact exists_4295
  · exact exists_4296
  · exact exists_4297
  · exact exists_4298
  · exact exists_4299
private theorem exists_block_4300_4319 (m : ℕ) (hlo : 4300 ≤ m) (hhi : m ≤ 4319) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4300
  · exact exists_4301
  · exact exists_4302
  · exact exists_4303
  · exact exists_4304
  · exact exists_4305
  · exact exists_4306
  · exact exists_4307
  · exact exists_4308
  · exact exists_4309
  · exact exists_4310
  · exact exists_4311
  · exact exists_4312
  · exact exists_4313
  · exact exists_4314
  · exact exists_4315
  · exact exists_4316
  · exact exists_4317
  · exact exists_4318
  · exact exists_4319
private theorem exists_block_4320_4339 (m : ℕ) (hlo : 4320 ≤ m) (hhi : m ≤ 4339) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4320
  · exact exists_4321
  · exact exists_4322
  · exact exists_4323
  · exact exists_4324
  · exact exists_4325
  · exact exists_4326
  · exact exists_4327
  · exact exists_4328
  · exact exists_4329
  · exact exists_4330
  · exact exists_4331
  · exact exists_4332
  · exact exists_4333
  · exact exists_4334
  · exact exists_4335
  · exact exists_4336
  · exact exists_4337
  · exact exists_4338
  · exact exists_4339
private theorem exists_block_4340_4359 (m : ℕ) (hlo : 4340 ≤ m) (hhi : m ≤ 4359) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4340
  · exact exists_4341
  · exact exists_4342
  · exact exists_4343
  · exact exists_4344
  · exact exists_4345
  · exact exists_4346
  · exact exists_4347
  · exact exists_4348
  · exact exists_4349
  · exact exists_4350
  · exact exists_4351
  · exact exists_4352
  · exact exists_4353
  · exact exists_4354
  · exact exists_4355
  · exact exists_4356
  · exact exists_4357
  · exact exists_4358
  · exact exists_4359
private theorem exists_block_4360_4379 (m : ℕ) (hlo : 4360 ≤ m) (hhi : m ≤ 4379) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4360
  · exact exists_4361
  · exact exists_4362
  · exact exists_4363
  · exact exists_4364
  · exact exists_4365
  · exact exists_4366
  · exact exists_4367
  · exact exists_4368
  · exact exists_4369
  · exact exists_4370
  · exact exists_4371
  · exact exists_4372
  · exact exists_4373
  · exact exists_4374
  · exact exists_4375
  · exact exists_4376
  · exact exists_4377
  · exact exists_4378
  · exact exists_4379
private theorem exists_block_4380_4389 (m : ℕ) (hlo : 4380 ≤ m) (hhi : m ≤ 4389) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  interval_cases m
  · exact exists_4380
  · exact exists_4381
  · exact exists_4382
  · exact exists_4383
  · exact exists_4384
  · exact exists_4385
  · exact exists_4386
  · exact exists_4387
  · exact exists_4388
  · exact exists_4389

private theorem exists_of_range (m : ℕ) (hn : 4239 < m) (hN : m ≤ 4389) :
    ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime := by
  rcases Nat.lt_or_ge m 4260 with h4260 | h4260
  · exact exists_block_4240_4259 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4260)
  rcases Nat.lt_or_ge m 4280 with h4280 | h4280
  · exact exists_block_4260_4279 m h4260 (Nat.lt_succ_iff.mp h4280)
  rcases Nat.lt_or_ge m 4300 with h4300 | h4300
  · exact exists_block_4280_4299 m h4280 (Nat.lt_succ_iff.mp h4300)
  rcases Nat.lt_or_ge m 4320 with h4320 | h4320
  · exact exists_block_4300_4319 m h4300 (Nat.lt_succ_iff.mp h4320)
  rcases Nat.lt_or_ge m 4340 with h4340 | h4340
  · exact exists_block_4320_4339 m h4320 (Nat.lt_succ_iff.mp h4340)
  rcases Nat.lt_or_ge m 4360 with h4360 | h4360
  · exact exists_block_4340_4359 m h4340 (Nat.lt_succ_iff.mp h4360)
  rcases Nat.lt_or_ge m 4380 with h4380 | h4380
  · exact exists_block_4360_4379 m h4360 (Nat.lt_succ_iff.mp h4380)
  exact exists_block_4380_4389 m h4380 hN

def H1 : Prop :=
  ∀ m : ℕ, 4239 < m → m ≤ 4389 → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 4389 < m → ∃ u v : ℕ, u ≠ v ∧ 2*u < m ∧ 2*v < m ∧ (6*u-1).Prime ∧ (6*u+1).Prime ∧ (6*(m-u)-1).Prime ∧ (6*(m-u)+1).Prime ∧ (6*v-1).Prime ∧ (6*v+1).Prime ∧ (6*(m-v)-1).Prime ∧ (6*(m-v)+1).Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a175931_R1_H2_R1.H2 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 4389 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a175931_R1_H2_R1_H2_R1
