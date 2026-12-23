import OMAReductions.R_oeis_a240233_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 3150 < n ≤ 3300 satisfies the leftover claim of oeis-a240233.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (3000 < n ≤ 3150).
  The leftover is every n > 3300.
-/

namespace OMA.R_oeis_a240233_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3151 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3151) ∧ Nat.Prime (p + 12 * 3151) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3152 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3152) ∧ Nat.Prime (p + 12 * 3152) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3153 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3153) ∧ Nat.Prime (p + 12 * 3153) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3154 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3154) ∧ Nat.Prime (p + 12 * 3154) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3155 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3155) ∧ Nat.Prime (p + 12 * 3155) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3156 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3156) ∧ Nat.Prime (p + 12 * 3156) :=
  ⟨277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3157 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3157) ∧ Nat.Prime (p + 12 * 3157) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3158 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3158) ∧ Nat.Prime (p + 12 * 3158) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3159 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3159) ∧ Nat.Prime (p + 12 * 3159) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3160 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3160) ∧ Nat.Prime (p + 12 * 3160) :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3161 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3161) ∧ Nat.Prime (p + 12 * 3161) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3162 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3162) ∧ Nat.Prime (p + 12 * 3162) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3163 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3163) ∧ Nat.Prime (p + 12 * 3163) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3164 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3164) ∧ Nat.Prime (p + 12 * 3164) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3165 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3165) ∧ Nat.Prime (p + 12 * 3165) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3166 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3166) ∧ Nat.Prime (p + 12 * 3166) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3167 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3167) ∧ Nat.Prime (p + 12 * 3167) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3168 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3168) ∧ Nat.Prime (p + 12 * 3168) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3169 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3169) ∧ Nat.Prime (p + 12 * 3169) :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3170 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3170) ∧ Nat.Prime (p + 12 * 3170) :=
  ⟨137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3171 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3171) ∧ Nat.Prime (p + 12 * 3171) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3172 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3172) ∧ Nat.Prime (p + 12 * 3172) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3173 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3173) ∧ Nat.Prime (p + 12 * 3173) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3174 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3174) ∧ Nat.Prime (p + 12 * 3174) :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3175 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3175) ∧ Nat.Prime (p + 12 * 3175) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3176 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3176) ∧ Nat.Prime (p + 12 * 3176) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3177 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3177) ∧ Nat.Prime (p + 12 * 3177) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3178 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3178) ∧ Nat.Prime (p + 12 * 3178) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3179 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3179) ∧ Nat.Prime (p + 12 * 3179) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3180 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3180) ∧ Nat.Prime (p + 12 * 3180) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3181 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3181) ∧ Nat.Prime (p + 12 * 3181) :=
  ⟨127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3182 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3182) ∧ Nat.Prime (p + 12 * 3182) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3183 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3183) ∧ Nat.Prime (p + 12 * 3183) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3184 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3184) ∧ Nat.Prime (p + 12 * 3184) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3185 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3185) ∧ Nat.Prime (p + 12 * 3185) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3186 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3186) ∧ Nat.Prime (p + 12 * 3186) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3187 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3187) ∧ Nat.Prime (p + 12 * 3187) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3188 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3188) ∧ Nat.Prime (p + 12 * 3188) :=
  ⟨191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3189 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3189) ∧ Nat.Prime (p + 12 * 3189) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3190 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3190) ∧ Nat.Prime (p + 12 * 3190) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3191 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3191) ∧ Nat.Prime (p + 12 * 3191) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3192 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3192) ∧ Nat.Prime (p + 12 * 3192) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3193 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3193) ∧ Nat.Prime (p + 12 * 3193) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3194 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3194) ∧ Nat.Prime (p + 12 * 3194) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3195 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3195) ∧ Nat.Prime (p + 12 * 3195) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3196 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3196) ∧ Nat.Prime (p + 12 * 3196) :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3197 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3197) ∧ Nat.Prime (p + 12 * 3197) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3198 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3198) ∧ Nat.Prime (p + 12 * 3198) :=
  ⟨71, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3199 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3199) ∧ Nat.Prime (p + 12 * 3199) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3200 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3200) ∧ Nat.Prime (p + 12 * 3200) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3201 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3201) ∧ Nat.Prime (p + 12 * 3201) :=
  ⟨181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3202 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3202) ∧ Nat.Prime (p + 12 * 3202) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3203 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3203) ∧ Nat.Prime (p + 12 * 3203) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3204 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3204) ∧ Nat.Prime (p + 12 * 3204) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3205 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3205) ∧ Nat.Prime (p + 12 * 3205) :=
  ⟨149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3206 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3206) ∧ Nat.Prime (p + 12 * 3206) :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3207 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3207) ∧ Nat.Prime (p + 12 * 3207) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3208 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3208) ∧ Nat.Prime (p + 12 * 3208) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3209 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3209) ∧ Nat.Prime (p + 12 * 3209) :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3210 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3210) ∧ Nat.Prime (p + 12 * 3210) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3211 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3211) ∧ Nat.Prime (p + 12 * 3211) :=
  ⟨107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3212 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3212) ∧ Nat.Prime (p + 12 * 3212) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3213 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3213) ∧ Nat.Prime (p + 12 * 3213) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3214 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3214) ∧ Nat.Prime (p + 12 * 3214) :=
  ⟨103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3215 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3215) ∧ Nat.Prime (p + 12 * 3215) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3216 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3216) ∧ Nat.Prime (p + 12 * 3216) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3217 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3217) ∧ Nat.Prime (p + 12 * 3217) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3218 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3218) ∧ Nat.Prime (p + 12 * 3218) :=
  ⟨83, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3219 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3219) ∧ Nat.Prime (p + 12 * 3219) :=
  ⟨109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3220 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3220) ∧ Nat.Prime (p + 12 * 3220) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3221 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3221) ∧ Nat.Prime (p + 12 * 3221) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3222 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3222) ∧ Nat.Prime (p + 12 * 3222) :=
  ⟨47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3223 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3223) ∧ Nat.Prime (p + 12 * 3223) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3224 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3224) ∧ Nat.Prime (p + 12 * 3224) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3225 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3225) ∧ Nat.Prime (p + 12 * 3225) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3226 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3226) ∧ Nat.Prime (p + 12 * 3226) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3227 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3227) ∧ Nat.Prime (p + 12 * 3227) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3228 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3228) ∧ Nat.Prime (p + 12 * 3228) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3229 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3229) ∧ Nat.Prime (p + 12 * 3229) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3230 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3230) ∧ Nat.Prime (p + 12 * 3230) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3231 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3231) ∧ Nat.Prime (p + 12 * 3231) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3232 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3232) ∧ Nat.Prime (p + 12 * 3232) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3233 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3233) ∧ Nat.Prime (p + 12 * 3233) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3234 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3234) ∧ Nat.Prime (p + 12 * 3234) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3235 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3235) ∧ Nat.Prime (p + 12 * 3235) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3236 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3236) ∧ Nat.Prime (p + 12 * 3236) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3237 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3237) ∧ Nat.Prime (p + 12 * 3237) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3238 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3238) ∧ Nat.Prime (p + 12 * 3238) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3239 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3239) ∧ Nat.Prime (p + 12 * 3239) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3240 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3240) ∧ Nat.Prime (p + 12 * 3240) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3241 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3241) ∧ Nat.Prime (p + 12 * 3241) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3242 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3242) ∧ Nat.Prime (p + 12 * 3242) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3243 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3243) ∧ Nat.Prime (p + 12 * 3243) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3244 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3244) ∧ Nat.Prime (p + 12 * 3244) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3245 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3245) ∧ Nat.Prime (p + 12 * 3245) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3246 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3246) ∧ Nat.Prime (p + 12 * 3246) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3247 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3247) ∧ Nat.Prime (p + 12 * 3247) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3248 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3248) ∧ Nat.Prime (p + 12 * 3248) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3249 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3249) ∧ Nat.Prime (p + 12 * 3249) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3250 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3250) ∧ Nat.Prime (p + 12 * 3250) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3251 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3251) ∧ Nat.Prime (p + 12 * 3251) :=
  ⟨347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3252 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3252) ∧ Nat.Prime (p + 12 * 3252) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3253 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3253) ∧ Nat.Prime (p + 12 * 3253) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3254 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3254) ∧ Nat.Prime (p + 12 * 3254) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3255 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3255) ∧ Nat.Prime (p + 12 * 3255) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3256 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3256) ∧ Nat.Prime (p + 12 * 3256) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3257 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3257) ∧ Nat.Prime (p + 12 * 3257) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3258 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3258) ∧ Nat.Prime (p + 12 * 3258) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3259 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3259) ∧ Nat.Prime (p + 12 * 3259) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3260 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3260) ∧ Nat.Prime (p + 12 * 3260) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3261 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3261) ∧ Nat.Prime (p + 12 * 3261) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3262 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3262) ∧ Nat.Prime (p + 12 * 3262) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3263 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3263) ∧ Nat.Prime (p + 12 * 3263) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3264 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3264) ∧ Nat.Prime (p + 12 * 3264) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3265 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3265) ∧ Nat.Prime (p + 12 * 3265) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3266 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3266) ∧ Nat.Prime (p + 12 * 3266) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3267 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3267) ∧ Nat.Prime (p + 12 * 3267) :=
  ⟨97, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3268 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3268) ∧ Nat.Prime (p + 12 * 3268) :=
  ⟨101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3269 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3269) ∧ Nat.Prime (p + 12 * 3269) :=
  ⟨73, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3270 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3270) ∧ Nat.Prime (p + 12 * 3270) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3271 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3271) ∧ Nat.Prime (p + 12 * 3271) :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3272 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3272) ∧ Nat.Prime (p + 12 * 3272) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3273 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3273) ∧ Nat.Prime (p + 12 * 3273) :=
  ⟨163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3274 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3274) ∧ Nat.Prime (p + 12 * 3274) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3275 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3275) ∧ Nat.Prime (p + 12 * 3275) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3276 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3276) ∧ Nat.Prime (p + 12 * 3276) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3277 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3277) ∧ Nat.Prime (p + 12 * 3277) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3278 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3278) ∧ Nat.Prime (p + 12 * 3278) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3279 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3279) ∧ Nat.Prime (p + 12 * 3279) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3280 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3280) ∧ Nat.Prime (p + 12 * 3280) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3281 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3281) ∧ Nat.Prime (p + 12 * 3281) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3282 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3282) ∧ Nat.Prime (p + 12 * 3282) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3283 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3283) ∧ Nat.Prime (p + 12 * 3283) :=
  ⟨103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3284 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3284) ∧ Nat.Prime (p + 12 * 3284) :=
  ⟨223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3285 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3285) ∧ Nat.Prime (p + 12 * 3285) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3286 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3286) ∧ Nat.Prime (p + 12 * 3286) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3287 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3287) ∧ Nat.Prime (p + 12 * 3287) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3288 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3288) ∧ Nat.Prime (p + 12 * 3288) :=
  ⟨113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3289 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3289) ∧ Nat.Prime (p + 12 * 3289) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3290 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3290) ∧ Nat.Prime (p + 12 * 3290) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3291 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3291) ∧ Nat.Prime (p + 12 * 3291) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3292 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3292) ∧ Nat.Prime (p + 12 * 3292) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3293 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3293) ∧ Nat.Prime (p + 12 * 3293) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3294 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3294) ∧ Nat.Prime (p + 12 * 3294) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3295 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3295) ∧ Nat.Prime (p + 12 * 3295) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3296 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3296) ∧ Nat.Prime (p + 12 * 3296) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3297 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3297) ∧ Nat.Prime (p + 12 * 3297) :=
  ⟨59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3298 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3298) ∧ Nat.Prime (p + 12 * 3298) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3299 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3299) ∧ Nat.Prime (p + 12 * 3299) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3300 : ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * 3300) ∧ Nat.Prime (p + 12 * 3300) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_3151_3170 (n : ℕ) (hlo : 3151 ≤ n) (hhi : n ≤ 3170) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3151
  · exact exists_3152
  · exact exists_3153
  · exact exists_3154
  · exact exists_3155
  · exact exists_3156
  · exact exists_3157
  · exact exists_3158
  · exact exists_3159
  · exact exists_3160
  · exact exists_3161
  · exact exists_3162
  · exact exists_3163
  · exact exists_3164
  · exact exists_3165
  · exact exists_3166
  · exact exists_3167
  · exact exists_3168
  · exact exists_3169
  · exact exists_3170
private theorem exists_block_3171_3190 (n : ℕ) (hlo : 3171 ≤ n) (hhi : n ≤ 3190) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3171
  · exact exists_3172
  · exact exists_3173
  · exact exists_3174
  · exact exists_3175
  · exact exists_3176
  · exact exists_3177
  · exact exists_3178
  · exact exists_3179
  · exact exists_3180
  · exact exists_3181
  · exact exists_3182
  · exact exists_3183
  · exact exists_3184
  · exact exists_3185
  · exact exists_3186
  · exact exists_3187
  · exact exists_3188
  · exact exists_3189
  · exact exists_3190
private theorem exists_block_3191_3210 (n : ℕ) (hlo : 3191 ≤ n) (hhi : n ≤ 3210) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3191
  · exact exists_3192
  · exact exists_3193
  · exact exists_3194
  · exact exists_3195
  · exact exists_3196
  · exact exists_3197
  · exact exists_3198
  · exact exists_3199
  · exact exists_3200
  · exact exists_3201
  · exact exists_3202
  · exact exists_3203
  · exact exists_3204
  · exact exists_3205
  · exact exists_3206
  · exact exists_3207
  · exact exists_3208
  · exact exists_3209
  · exact exists_3210
private theorem exists_block_3211_3230 (n : ℕ) (hlo : 3211 ≤ n) (hhi : n ≤ 3230) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3211
  · exact exists_3212
  · exact exists_3213
  · exact exists_3214
  · exact exists_3215
  · exact exists_3216
  · exact exists_3217
  · exact exists_3218
  · exact exists_3219
  · exact exists_3220
  · exact exists_3221
  · exact exists_3222
  · exact exists_3223
  · exact exists_3224
  · exact exists_3225
  · exact exists_3226
  · exact exists_3227
  · exact exists_3228
  · exact exists_3229
  · exact exists_3230
private theorem exists_block_3231_3250 (n : ℕ) (hlo : 3231 ≤ n) (hhi : n ≤ 3250) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3231
  · exact exists_3232
  · exact exists_3233
  · exact exists_3234
  · exact exists_3235
  · exact exists_3236
  · exact exists_3237
  · exact exists_3238
  · exact exists_3239
  · exact exists_3240
  · exact exists_3241
  · exact exists_3242
  · exact exists_3243
  · exact exists_3244
  · exact exists_3245
  · exact exists_3246
  · exact exists_3247
  · exact exists_3248
  · exact exists_3249
  · exact exists_3250
private theorem exists_block_3251_3270 (n : ℕ) (hlo : 3251 ≤ n) (hhi : n ≤ 3270) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3251
  · exact exists_3252
  · exact exists_3253
  · exact exists_3254
  · exact exists_3255
  · exact exists_3256
  · exact exists_3257
  · exact exists_3258
  · exact exists_3259
  · exact exists_3260
  · exact exists_3261
  · exact exists_3262
  · exact exists_3263
  · exact exists_3264
  · exact exists_3265
  · exact exists_3266
  · exact exists_3267
  · exact exists_3268
  · exact exists_3269
  · exact exists_3270
private theorem exists_block_3271_3290 (n : ℕ) (hlo : 3271 ≤ n) (hhi : n ≤ 3290) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3271
  · exact exists_3272
  · exact exists_3273
  · exact exists_3274
  · exact exists_3275
  · exact exists_3276
  · exact exists_3277
  · exact exists_3278
  · exact exists_3279
  · exact exists_3280
  · exact exists_3281
  · exact exists_3282
  · exact exists_3283
  · exact exists_3284
  · exact exists_3285
  · exact exists_3286
  · exact exists_3287
  · exact exists_3288
  · exact exists_3289
  · exact exists_3290
private theorem exists_block_3291_3300 (n : ℕ) (hlo : 3291 ≤ n) (hhi : n ≤ 3300) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  interval_cases n
  · exact exists_3291
  · exact exists_3292
  · exact exists_3293
  · exact exists_3294
  · exact exists_3295
  · exact exists_3296
  · exact exists_3297
  · exact exists_3298
  · exact exists_3299
  · exact exists_3300

private theorem exists_of_range (n : ℕ) (hn : 3150 < n) (hN : n ≤ 3300) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  rcases Nat.lt_or_ge n 3171 with h3171 | h3171
  · exact exists_block_3151_3170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3171)
  rcases Nat.lt_or_ge n 3191 with h3191 | h3191
  · exact exists_block_3171_3190 n h3171 (Nat.lt_succ_iff.mp h3191)
  rcases Nat.lt_or_ge n 3211 with h3211 | h3211
  · exact exists_block_3191_3210 n h3191 (Nat.lt_succ_iff.mp h3211)
  rcases Nat.lt_or_ge n 3231 with h3231 | h3231
  · exact exists_block_3211_3230 n h3211 (Nat.lt_succ_iff.mp h3231)
  rcases Nat.lt_or_ge n 3251 with h3251 | h3251
  · exact exists_block_3231_3250 n h3231 (Nat.lt_succ_iff.mp h3251)
  rcases Nat.lt_or_ge n 3271 with h3271 | h3271
  · exact exists_block_3251_3270 n h3251 (Nat.lt_succ_iff.mp h3271)
  rcases Nat.lt_or_ge n 3291 with h3291 | h3291
  · exact exists_block_3271_3290 n h3271 (Nat.lt_succ_iff.mp h3291)
  exact exists_block_3291_3300 n h3291 hN

def H1 : Prop :=
  ∀ n : ℕ, 3150 < n → n ≤ 3300 → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

def H2 : Prop :=
  ∀ n : ℕ, 3300 < n → 0 < n → 1000 < n → ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a240233_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0 hx1
  rcases Nat.lt_or_ge 3300 n with h | h
  · exact h2 n h hx0 hx1
  · exact h1 n hl h

end OMA.R_oeis_a240233_R1_H2_R1_H2_R1_H2_R1
