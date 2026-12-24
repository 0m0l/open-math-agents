import OMAReductions.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib


namespace Cert325142

private theorem pr_8951 : Nat.Prime 8951 := by norm_num
private theorem pr_9011 : Nat.Prime 9011 := by norm_num
private theorem pr_9059 : Nat.Prime 9059 := by norm_num
private theorem pr_9109 : Nat.Prime 9109 := by norm_num
private theorem pr_9127 : Nat.Prime 9127 := by norm_num
private theorem pr_9133 : Nat.Prime 9133 := by norm_num
private theorem pr_9137 : Nat.Prime 9137 := by norm_num
private theorem pr_9151 : Nat.Prime 9151 := by norm_num
private theorem pr_9157 : Nat.Prime 9157 := by norm_num
private theorem pr_9161 : Nat.Prime 9161 := by norm_num
private theorem pr_9173 : Nat.Prime 9173 := by norm_num
private theorem pr_9181 : Nat.Prime 9181 := by norm_num
private theorem pr_9187 : Nat.Prime 9187 := by norm_num
private theorem pr_9199 : Nat.Prime 9199 := by norm_num
private theorem pr_9203 : Nat.Prime 9203 := by norm_num
private theorem pr_9209 : Nat.Prime 9209 := by norm_num
private theorem pr_9221 : Nat.Prime 9221 := by norm_num
private theorem pr_9227 : Nat.Prime 9227 := by norm_num
private theorem pr_9239 : Nat.Prime 9239 := by norm_num
private theorem pr_9241 : Nat.Prime 9241 := by norm_num
private theorem pr_9257 : Nat.Prime 9257 := by norm_num
private theorem pr_9277 : Nat.Prime 9277 := by norm_num
private theorem pr_9281 : Nat.Prime 9281 := by norm_num
private theorem pr_9283 : Nat.Prime 9283 := by norm_num
private theorem pr_9293 : Nat.Prime 9293 := by norm_num
private theorem pr_9311 : Nat.Prime 9311 := by norm_num
private theorem pr_9319 : Nat.Prime 9319 := by norm_num
private theorem pr_9323 : Nat.Prime 9323 := by norm_num
private theorem pr_9337 : Nat.Prime 9337 := by norm_num
private theorem pr_9341 : Nat.Prime 9341 := by norm_num
private theorem pr_9343 : Nat.Prime 9343 := by norm_num
private theorem pr_9349 : Nat.Prime 9349 := by norm_num
private theorem pr_9371 : Nat.Prime 9371 := by norm_num
private theorem pr_9377 : Nat.Prime 9377 := by norm_num
private theorem pr_9391 : Nat.Prime 9391 := by norm_num
private theorem pr_9397 : Nat.Prime 9397 := by norm_num
private theorem pr_9403 : Nat.Prime 9403 := by norm_num
private theorem pr_9413 : Nat.Prime 9413 := by norm_num
private theorem pr_9419 : Nat.Prime 9419 := by norm_num
private theorem pr_9421 : Nat.Prime 9421 := by norm_num
private theorem pr_9431 : Nat.Prime 9431 := by norm_num
private theorem pr_9433 : Nat.Prime 9433 := by norm_num
private theorem pr_9437 : Nat.Prime 9437 := by norm_num
private theorem pr_9439 : Nat.Prime 9439 := by norm_num
private theorem pr_9461 : Nat.Prime 9461 := by norm_num
private theorem pr_9463 : Nat.Prime 9463 := by norm_num
private theorem pr_9467 : Nat.Prime 9467 := by norm_num
private theorem pr_9473 : Nat.Prime 9473 := by norm_num
private theorem pr_9479 : Nat.Prime 9479 := by norm_num
private theorem pr_9511 : Nat.Prime 9511 := by norm_num
private theorem pr_9547 : Nat.Prime 9547 := by norm_num

private def P (n : ℕ) : Prop := ∃ k : ℕ, (n-k).Prime ∧ (n+k).Prime
private theorem at_9151 : P 9151 := ⟨0, pr_9151, pr_9151⟩
private theorem at_9152 : P 9152 := ⟨141, pr_9011, pr_9293⟩
private theorem at_9153 : P 9153 := ⟨20, pr_9133, pr_9173⟩
private theorem at_9154 : P 9154 := ⟨3, pr_9151, pr_9157⟩
private theorem at_9155 : P 9155 := ⟨18, pr_9137, pr_9173⟩
private theorem at_9156 : P 9156 := ⟨5, pr_9151, pr_9161⟩
private theorem at_9157 : P 9157 := ⟨0, pr_9157, pr_9157⟩
private theorem at_9158 : P 9158 := ⟨99, pr_9059, pr_9257⟩
private theorem at_9159 : P 9159 := ⟨2, pr_9157, pr_9161⟩
private theorem at_9160 : P 9160 := ⟨27, pr_9133, pr_9187⟩
private theorem at_9161 : P 9161 := ⟨0, pr_9161, pr_9161⟩
private theorem at_9162 : P 9162 := ⟨11, pr_9151, pr_9173⟩
private theorem at_9163 : P 9163 := ⟨36, pr_9127, pr_9199⟩
private theorem at_9164 : P 9164 := ⟨213, pr_8951, pr_9377⟩
private theorem at_9165 : P 9165 := ⟨8, pr_9157, pr_9173⟩
private theorem at_9166 : P 9166 := ⟨15, pr_9151, pr_9181⟩
private theorem at_9167 : P 9167 := ⟨6, pr_9161, pr_9173⟩
private theorem at_9168 : P 9168 := ⟨31, pr_9137, pr_9199⟩
private theorem at_9169 : P 9169 := ⟨12, pr_9157, pr_9181⟩
private theorem at_9170 : P 9170 := ⟨33, pr_9137, pr_9203⟩
private theorem at_9171 : P 9171 := ⟨10, pr_9161, pr_9181⟩
private theorem at_9172 : P 9172 := ⟨15, pr_9157, pr_9187⟩
private theorem at_9173 : P 9173 := ⟨0, pr_9173, pr_9173⟩
private theorem at_9174 : P 9174 := ⟨13, pr_9161, pr_9187⟩
private theorem at_9175 : P 9175 := ⟨24, pr_9151, pr_9199⟩
private theorem at_9176 : P 9176 := ⟨117, pr_9059, pr_9293⟩
private theorem at_9177 : P 9177 := ⟨4, pr_9173, pr_9181⟩
private theorem at_9178 : P 9178 := ⟨21, pr_9157, pr_9199⟩
private theorem at_9179 : P 9179 := ⟨42, pr_9137, pr_9221⟩
private theorem at_9180 : P 9180 := ⟨7, pr_9173, pr_9187⟩
private theorem at_9181 : P 9181 := ⟨0, pr_9181, pr_9181⟩
private theorem at_9182 : P 9182 := ⟨21, pr_9161, pr_9203⟩
private theorem at_9183 : P 9183 := ⟨26, pr_9157, pr_9209⟩
private theorem at_9184 : P 9184 := ⟨3, pr_9181, pr_9187⟩
private theorem at_9185 : P 9185 := ⟨24, pr_9161, pr_9209⟩
private theorem at_9186 : P 9186 := ⟨13, pr_9173, pr_9199⟩
private theorem at_9187 : P 9187 := ⟨0, pr_9187, pr_9187⟩
private theorem at_9188 : P 9188 := ⟨15, pr_9173, pr_9203⟩
private theorem at_9189 : P 9189 := ⟨32, pr_9157, pr_9221⟩
private theorem at_9190 : P 9190 := ⟨9, pr_9181, pr_9199⟩
private theorem at_9191 : P 9191 := ⟨18, pr_9173, pr_9209⟩
private theorem at_9192 : P 9192 := ⟨11, pr_9181, pr_9203⟩
private theorem at_9193 : P 9193 := ⟨6, pr_9187, pr_9199⟩
private theorem at_9194 : P 9194 := ⟨33, pr_9161, pr_9227⟩
private theorem at_9195 : P 9195 := ⟨8, pr_9187, pr_9203⟩
private theorem at_9196 : P 9196 := ⟨45, pr_9151, pr_9241⟩
private theorem at_9197 : P 9197 := ⟨24, pr_9173, pr_9221⟩
private theorem at_9198 : P 9198 := ⟨11, pr_9187, pr_9209⟩
private theorem at_9199 : P 9199 := ⟨0, pr_9199, pr_9199⟩
private theorem at_9200 : P 9200 := ⟨27, pr_9173, pr_9227⟩
private theorem at_9201 : P 9201 := ⟨2, pr_9199, pr_9203⟩
private theorem at_9202 : P 9202 := ⟨75, pr_9127, pr_9277⟩
private theorem at_9203 : P 9203 := ⟨0, pr_9203, pr_9203⟩
private theorem at_9204 : P 9204 := ⟨5, pr_9199, pr_9209⟩
private theorem at_9205 : P 9205 := ⟨72, pr_9133, pr_9277⟩
private theorem at_9206 : P 9206 := ⟨3, pr_9203, pr_9209⟩
private theorem at_9207 : P 9207 := ⟨20, pr_9187, pr_9227⟩
private theorem at_9208 : P 9208 := ⟨75, pr_9133, pr_9283⟩
private theorem at_9209 : P 9209 := ⟨0, pr_9209, pr_9209⟩
private theorem at_9210 : P 9210 := ⟨11, pr_9199, pr_9221⟩
private theorem at_9211 : P 9211 := ⟨30, pr_9181, pr_9241⟩
private theorem at_9212 : P 9212 := ⟨9, pr_9203, pr_9221⟩
private theorem at_9213 : P 9213 := ⟨14, pr_9199, pr_9227⟩
private theorem at_9214 : P 9214 := ⟨27, pr_9187, pr_9241⟩
private theorem at_9215 : P 9215 := ⟨6, pr_9209, pr_9221⟩
private theorem at_9216 : P 9216 := ⟨65, pr_9151, pr_9281⟩
private theorem at_9217 : P 9217 := ⟨60, pr_9157, pr_9277⟩
private theorem at_9218 : P 9218 := ⟨9, pr_9209, pr_9227⟩
private theorem at_9219 : P 9219 := ⟨20, pr_9199, pr_9239⟩
private theorem at_9220 : P 9220 := ⟨21, pr_9199, pr_9241⟩
private theorem at_9221 : P 9221 := ⟨0, pr_9221, pr_9221⟩
private theorem at_9222 : P 9222 := ⟨19, pr_9203, pr_9241⟩
private theorem at_9223 : P 9223 := ⟨96, pr_9127, pr_9319⟩
private theorem at_9224 : P 9224 := ⟨3, pr_9221, pr_9227⟩
private theorem at_9225 : P 9225 := ⟨16, pr_9209, pr_9241⟩
private theorem at_9226 : P 9226 := ⟨93, pr_9133, pr_9319⟩
private theorem at_9227 : P 9227 := ⟨0, pr_9227, pr_9227⟩
private theorem at_9228 : P 9228 := ⟨29, pr_9199, pr_9257⟩
private theorem at_9229 : P 9229 := ⟨48, pr_9181, pr_9277⟩
private theorem at_9230 : P 9230 := ⟨9, pr_9221, pr_9239⟩
private theorem at_9231 : P 9231 := ⟨10, pr_9221, pr_9241⟩
private theorem at_9232 : P 9232 := ⟨45, pr_9187, pr_9277⟩
private theorem at_9233 : P 9233 := ⟨6, pr_9227, pr_9239⟩
private theorem at_9234 : P 9234 := ⟨7, pr_9227, pr_9241⟩
private theorem at_9235 : P 9235 := ⟨48, pr_9187, pr_9283⟩
private theorem at_9236 : P 9236 := ⟨75, pr_9161, pr_9311⟩
private theorem at_9237 : P 9237 := ⟨56, pr_9181, pr_9293⟩
private theorem at_9238 : P 9238 := ⟨39, pr_9199, pr_9277⟩
private theorem at_9239 : P 9239 := ⟨0, pr_9239, pr_9239⟩
private theorem at_9240 : P 9240 := ⟨1, pr_9239, pr_9241⟩
private theorem at_9241 : P 9241 := ⟨0, pr_9241, pr_9241⟩
private theorem at_9242 : P 9242 := ⟨15, pr_9227, pr_9257⟩
private theorem at_9243 : P 9243 := ⟨34, pr_9209, pr_9277⟩
private theorem at_9244 : P 9244 := ⟨93, pr_9151, pr_9337⟩
private theorem at_9245 : P 9245 := ⟨36, pr_9209, pr_9281⟩
private theorem at_9246 : P 9246 := ⟨37, pr_9209, pr_9283⟩
private theorem at_9247 : P 9247 := ⟨90, pr_9157, pr_9337⟩
private theorem at_9248 : P 9248 := ⟨9, pr_9239, pr_9257⟩
private theorem at_9249 : P 9249 := ⟨8, pr_9241, pr_9257⟩
private theorem at_9250 : P 9250 := ⟨69, pr_9181, pr_9319⟩
private theorem at_9251 : P 9251 := ⟨30, pr_9221, pr_9281⟩
private theorem at_9252 : P 9252 := ⟨25, pr_9227, pr_9277⟩
private theorem at_9253 : P 9253 := ⟨66, pr_9187, pr_9319⟩
private theorem at_9254 : P 9254 := ⟨27, pr_9227, pr_9281⟩
private theorem at_9255 : P 9255 := ⟨28, pr_9227, pr_9283⟩
private theorem at_9256 : P 9256 := ⟨147, pr_9109, pr_9403⟩
private theorem at_9257 : P 9257 := ⟨0, pr_9257, pr_9257⟩
private theorem at_9258 : P 9258 := ⟨19, pr_9239, pr_9277⟩
private theorem at_9259 : P 9259 := ⟨18, pr_9241, pr_9277⟩
private theorem at_9260 : P 9260 := ⟨21, pr_9239, pr_9281⟩
private theorem at_9261 : P 9261 := ⟨20, pr_9241, pr_9281⟩
private theorem at_9262 : P 9262 := ⟨21, pr_9241, pr_9283⟩
private theorem at_9263 : P 9263 := ⟨60, pr_9203, pr_9323⟩
private theorem at_9264 : P 9264 := ⟨55, pr_9209, pr_9319⟩
private theorem at_9265 : P 9265 := ⟨78, pr_9187, pr_9343⟩
private theorem at_9266 : P 9266 := ⟨27, pr_9239, pr_9293⟩
private theorem at_9267 : P 9267 := ⟨10, pr_9257, pr_9277⟩
private theorem at_9268 : P 9268 := ⟨69, pr_9199, pr_9337⟩
private theorem at_9269 : P 9269 := ⟨12, pr_9257, pr_9281⟩
private theorem at_9270 : P 9270 := ⟨13, pr_9257, pr_9283⟩
private theorem at_9271 : P 9271 := ⟨72, pr_9199, pr_9343⟩
private theorem at_9272 : P 9272 := ⟨51, pr_9221, pr_9323⟩
private theorem at_9273 : P 9273 := ⟨46, pr_9227, pr_9319⟩
private theorem at_9274 : P 9274 := ⟨75, pr_9199, pr_9349⟩
private theorem at_9275 : P 9275 := ⟨18, pr_9257, pr_9293⟩
private theorem at_9276 : P 9276 := ⟨35, pr_9241, pr_9311⟩
private theorem at_9277 : P 9277 := ⟨0, pr_9277, pr_9277⟩
private theorem at_9278 : P 9278 := ⟨141, pr_9137, pr_9419⟩
private theorem at_9279 : P 9279 := ⟨2, pr_9277, pr_9281⟩
private theorem at_9280 : P 9280 := ⟨3, pr_9277, pr_9283⟩
private theorem at_9281 : P 9281 := ⟨0, pr_9281, pr_9281⟩
private theorem at_9282 : P 9282 := ⟨1, pr_9281, pr_9283⟩
private theorem at_9283 : P 9283 := ⟨0, pr_9283, pr_9283⟩
private theorem at_9284 : P 9284 := ⟨27, pr_9257, pr_9311⟩
private theorem at_9285 : P 9285 := ⟨8, pr_9277, pr_9293⟩
private theorem at_9286 : P 9286 := ⟨105, pr_9181, pr_9391⟩
private theorem at_9287 : P 9287 := ⟨6, pr_9281, pr_9293⟩
private theorem at_9288 : P 9288 := ⟨5, pr_9283, pr_9293⟩
private theorem at_9289 : P 9289 := ⟨48, pr_9241, pr_9337⟩
private theorem at_9290 : P 9290 := ⟨33, pr_9257, pr_9323⟩
private theorem at_9291 : P 9291 := ⟨50, pr_9241, pr_9341⟩
private theorem at_9292 : P 9292 := ⟨51, pr_9241, pr_9343⟩
private theorem at_9293 : P 9293 := ⟨0, pr_9293, pr_9293⟩
private theorem at_9294 : P 9294 := ⟨17, pr_9277, pr_9311⟩
private theorem at_9295 : P 9295 := ⟨54, pr_9241, pr_9349⟩
private theorem at_9296 : P 9296 := ⟨15, pr_9281, pr_9311⟩
private theorem at_9297 : P 9297 := ⟨14, pr_9283, pr_9311⟩
private theorem at_9298 : P 9298 := ⟨21, pr_9277, pr_9319⟩
private theorem at_9299 : P 9299 := ⟨42, pr_9257, pr_9341⟩
private theorem at_9300 : P 9300 := ⟨19, pr_9281, pr_9319⟩
private theorem at_9301 : P 9301 := ⟨18, pr_9283, pr_9319⟩
private theorem at_9302 : P 9302 := ⟨9, pr_9293, pr_9311⟩
private theorem at_9303 : P 9303 := ⟨20, pr_9283, pr_9323⟩
private theorem at_9304 : P 9304 := ⟨117, pr_9187, pr_9421⟩
private theorem at_9305 : P 9305 := ⟨66, pr_9239, pr_9371⟩
private theorem at_9306 : P 9306 := ⟨13, pr_9293, pr_9319⟩
private theorem at_9307 : P 9307 := ⟨30, pr_9277, pr_9337⟩
private theorem at_9308 : P 9308 := ⟨15, pr_9293, pr_9323⟩
private theorem at_9309 : P 9309 := ⟨28, pr_9281, pr_9337⟩
private theorem at_9310 : P 9310 := ⟨27, pr_9283, pr_9337⟩
private theorem at_9311 : P 9311 := ⟨0, pr_9311, pr_9311⟩
private theorem at_9312 : P 9312 := ⟨29, pr_9283, pr_9341⟩
private theorem at_9313 : P 9313 := ⟨30, pr_9283, pr_9343⟩
private theorem at_9314 : P 9314 := ⟨57, pr_9257, pr_9371⟩
private theorem at_9315 : P 9315 := ⟨4, pr_9311, pr_9319⟩
private theorem at_9316 : P 9316 := ⟨33, pr_9283, pr_9349⟩
private theorem at_9317 : P 9317 := ⟨6, pr_9311, pr_9323⟩
private theorem at_9318 : P 9318 := ⟨25, pr_9293, pr_9343⟩
private theorem at_9319 : P 9319 := ⟨0, pr_9319, pr_9319⟩
private theorem at_9320 : P 9320 := ⟨93, pr_9227, pr_9413⟩
private theorem at_9321 : P 9321 := ⟨2, pr_9319, pr_9323⟩
private theorem at_9322 : P 9322 := ⟨81, pr_9241, pr_9403⟩
private theorem at_9323 : P 9323 := ⟨0, pr_9323, pr_9323⟩
private theorem at_9324 : P 9324 := ⟨13, pr_9311, pr_9337⟩
private theorem at_9325 : P 9325 := ⟨138, pr_9187, pr_9463⟩
private theorem at_9326 : P 9326 := ⟨15, pr_9311, pr_9341⟩
private theorem at_9327 : P 9327 := ⟨16, pr_9311, pr_9343⟩
private theorem at_9328 : P 9328 := ⟨9, pr_9319, pr_9337⟩
private theorem at_9329 : P 9329 := ⟨48, pr_9281, pr_9377⟩
private theorem at_9330 : P 9330 := ⟨7, pr_9323, pr_9337⟩
private theorem at_9331 : P 9331 := ⟨12, pr_9319, pr_9343⟩
private theorem at_9332 : P 9332 := ⟨9, pr_9323, pr_9341⟩
private theorem at_9333 : P 9333 := ⟨10, pr_9323, pr_9343⟩
private theorem at_9334 : P 9334 := ⟨15, pr_9319, pr_9349⟩
private theorem at_9335 : P 9335 := ⟨42, pr_9293, pr_9377⟩
private theorem at_9336 : P 9336 := ⟨13, pr_9323, pr_9349⟩
private theorem at_9337 : P 9337 := ⟨0, pr_9337, pr_9337⟩
private theorem at_9338 : P 9338 := ⟨81, pr_9257, pr_9419⟩
private theorem at_9339 : P 9339 := ⟨2, pr_9337, pr_9341⟩
private theorem at_9340 : P 9340 := ⟨3, pr_9337, pr_9343⟩
private theorem at_9341 : P 9341 := ⟨0, pr_9341, pr_9341⟩
private theorem at_9342 : P 9342 := ⟨1, pr_9341, pr_9343⟩
private theorem at_9343 : P 9343 := ⟨0, pr_9343, pr_9343⟩
private theorem at_9344 : P 9344 := ⟨33, pr_9311, pr_9377⟩
private theorem at_9345 : P 9345 := ⟨4, pr_9341, pr_9349⟩
private theorem at_9346 : P 9346 := ⟨3, pr_9343, pr_9349⟩
private theorem at_9347 : P 9347 := ⟨24, pr_9323, pr_9371⟩
private theorem at_9348 : P 9348 := ⟨29, pr_9319, pr_9377⟩
private theorem at_9349 : P 9349 := ⟨0, pr_9349, pr_9349⟩
private theorem at_9350 : P 9350 := ⟨27, pr_9323, pr_9377⟩
private theorem at_9351 : P 9351 := ⟨40, pr_9311, pr_9391⟩
private theorem at_9352 : P 9352 := ⟨69, pr_9283, pr_9421⟩
private theorem at_9353 : P 9353 := ⟨60, pr_9293, pr_9413⟩
private theorem at_9354 : P 9354 := ⟨17, pr_9337, pr_9371⟩
private theorem at_9355 : P 9355 := ⟨36, pr_9319, pr_9391⟩
private theorem at_9356 : P 9356 := ⟨15, pr_9341, pr_9371⟩
private theorem at_9357 : P 9357 := ⟨14, pr_9343, pr_9371⟩
private theorem at_9358 : P 9358 := ⟨39, pr_9319, pr_9397⟩
private theorem at_9359 : P 9359 := ⟨18, pr_9341, pr_9377⟩
private theorem at_9360 : P 9360 := ⟨11, pr_9349, pr_9371⟩
private theorem at_9361 : P 9361 := ⟨42, pr_9319, pr_9403⟩
private theorem at_9362 : P 9362 := ⟨51, pr_9311, pr_9413⟩
private theorem at_9363 : P 9363 := ⟨14, pr_9349, pr_9377⟩
private theorem at_9364 : P 9364 := ⟨27, pr_9337, pr_9391⟩
private theorem at_9365 : P 9365 := ⟨54, pr_9311, pr_9419⟩
private theorem at_9366 : P 9366 := ⟨25, pr_9341, pr_9391⟩
private theorem at_9367 : P 9367 := ⟨24, pr_9343, pr_9391⟩
private theorem at_9368 : P 9368 := ⟨45, pr_9323, pr_9413⟩
private theorem at_9369 : P 9369 := ⟨28, pr_9341, pr_9397⟩
private theorem at_9370 : P 9370 := ⟨21, pr_9349, pr_9391⟩
private theorem at_9371 : P 9371 := ⟨0, pr_9371, pr_9371⟩
private theorem at_9372 : P 9372 := ⟨31, pr_9341, pr_9403⟩
private theorem at_9373 : P 9373 := ⟨24, pr_9349, pr_9397⟩
private theorem at_9374 : P 9374 := ⟨3, pr_9371, pr_9377⟩
private theorem at_9375 : P 9375 := ⟨38, pr_9337, pr_9413⟩
private theorem at_9376 : P 9376 := ⟨27, pr_9349, pr_9403⟩
private theorem at_9377 : P 9377 := ⟨0, pr_9377, pr_9377⟩
private theorem at_9378 : P 9378 := ⟨35, pr_9343, pr_9413⟩
private theorem at_9379 : P 9379 := ⟨42, pr_9337, pr_9421⟩
private theorem at_9380 : P 9380 := ⟨39, pr_9341, pr_9419⟩
private theorem at_9381 : P 9381 := ⟨10, pr_9371, pr_9391⟩
private theorem at_9382 : P 9382 := ⟨39, pr_9343, pr_9421⟩
private theorem at_9383 : P 9383 := ⟨90, pr_9293, pr_9473⟩
private theorem at_9384 : P 9384 := ⟨7, pr_9377, pr_9391⟩
private theorem at_9385 : P 9385 := ⟨36, pr_9349, pr_9421⟩
private theorem at_9386 : P 9386 := ⟨45, pr_9341, pr_9431⟩
private theorem at_9387 : P 9387 := ⟨10, pr_9377, pr_9397⟩
private theorem at_9388 : P 9388 := ⟨45, pr_9343, pr_9433⟩
private theorem at_9389 : P 9389 := ⟨48, pr_9341, pr_9437⟩
private theorem at_9390 : P 9390 := ⟨13, pr_9377, pr_9403⟩
private theorem at_9391 : P 9391 := ⟨0, pr_9391, pr_9391⟩
private theorem at_9392 : P 9392 := ⟨21, pr_9371, pr_9413⟩
private theorem at_9393 : P 9393 := ⟨44, pr_9349, pr_9437⟩
private theorem at_9394 : P 9394 := ⟨3, pr_9391, pr_9397⟩
private theorem at_9395 : P 9395 := ⟨18, pr_9377, pr_9413⟩
private theorem at_9396 : P 9396 := ⟨25, pr_9371, pr_9421⟩
private theorem at_9397 : P 9397 := ⟨0, pr_9397, pr_9397⟩
private theorem at_9398 : P 9398 := ⟨21, pr_9377, pr_9419⟩
private theorem at_9399 : P 9399 := ⟨22, pr_9377, pr_9421⟩
private theorem at_9400 : P 9400 := ⟨3, pr_9397, pr_9403⟩
private theorem at_9401 : P 9401 := ⟨30, pr_9371, pr_9431⟩
private theorem at_9402 : P 9402 := ⟨11, pr_9391, pr_9413⟩
private theorem at_9403 : P 9403 := ⟨0, pr_9403, pr_9403⟩
private theorem at_9404 : P 9404 := ⟨27, pr_9377, pr_9431⟩
private theorem at_9405 : P 9405 := ⟨8, pr_9397, pr_9413⟩
private theorem at_9406 : P 9406 := ⟨15, pr_9391, pr_9421⟩
private theorem at_9407 : P 9407 := ⟨30, pr_9377, pr_9437⟩
private theorem at_9408 : P 9408 := ⟨5, pr_9403, pr_9413⟩
private theorem at_9409 : P 9409 := ⟨12, pr_9397, pr_9421⟩
private theorem at_9410 : P 9410 := ⟨69, pr_9341, pr_9479⟩
private theorem at_9411 : P 9411 := ⟨8, pr_9403, pr_9419⟩
private theorem at_9412 : P 9412 := ⟨9, pr_9403, pr_9421⟩
private theorem at_9413 : P 9413 := ⟨0, pr_9413, pr_9413⟩
private theorem at_9414 : P 9414 := ⟨17, pr_9397, pr_9431⟩
private theorem at_9415 : P 9415 := ⟨18, pr_9397, pr_9433⟩
private theorem at_9416 : P 9416 := ⟨3, pr_9413, pr_9419⟩
private theorem at_9417 : P 9417 := ⟨4, pr_9413, pr_9421⟩
private theorem at_9418 : P 9418 := ⟨15, pr_9403, pr_9433⟩
private theorem at_9419 : P 9419 := ⟨0, pr_9419, pr_9419⟩
private theorem at_9420 : P 9420 := ⟨1, pr_9419, pr_9421⟩
private theorem at_9421 : P 9421 := ⟨0, pr_9421, pr_9421⟩
private theorem at_9422 : P 9422 := ⟨9, pr_9413, pr_9431⟩
private theorem at_9423 : P 9423 := ⟨10, pr_9413, pr_9433⟩
private theorem at_9424 : P 9424 := ⟨87, pr_9337, pr_9511⟩
private theorem at_9425 : P 9425 := ⟨6, pr_9419, pr_9431⟩
private theorem at_9426 : P 9426 := ⟨5, pr_9421, pr_9431⟩
private theorem at_9427 : P 9427 := ⟨6, pr_9421, pr_9433⟩
private theorem at_9428 : P 9428 := ⟨9, pr_9419, pr_9437⟩
private theorem at_9429 : P 9429 := ⟨8, pr_9421, pr_9437⟩
private theorem at_9430 : P 9430 := ⟨9, pr_9421, pr_9439⟩
private theorem at_9431 : P 9431 := ⟨0, pr_9431, pr_9431⟩
private theorem at_9432 : P 9432 := ⟨1, pr_9431, pr_9433⟩
private theorem at_9433 : P 9433 := ⟨0, pr_9433, pr_9433⟩
private theorem at_9434 : P 9434 := ⟨3, pr_9431, pr_9437⟩
private theorem at_9435 : P 9435 := ⟨2, pr_9433, pr_9437⟩
private theorem at_9436 : P 9436 := ⟨3, pr_9433, pr_9439⟩
private theorem at_9437 : P 9437 := ⟨0, pr_9437, pr_9437⟩
private theorem at_9438 : P 9438 := ⟨1, pr_9437, pr_9439⟩
private theorem at_9439 : P 9439 := ⟨0, pr_9439, pr_9439⟩
private theorem at_9440 : P 9440 := ⟨21, pr_9419, pr_9461⟩
private theorem at_9441 : P 9441 := ⟨20, pr_9421, pr_9461⟩
private theorem at_9442 : P 9442 := ⟨21, pr_9421, pr_9463⟩
private theorem at_9443 : P 9443 := ⟨24, pr_9419, pr_9467⟩
private theorem at_9444 : P 9444 := ⟨23, pr_9421, pr_9467⟩
private theorem at_9445 : P 9445 := ⟨102, pr_9343, pr_9547⟩
private theorem at_9446 : P 9446 := ⟨15, pr_9431, pr_9461⟩
private theorem at_9447 : P 9447 := ⟨14, pr_9433, pr_9461⟩
private theorem at_9448 : P 9448 := ⟨15, pr_9433, pr_9463⟩
private theorem at_9449 : P 9449 := ⟨12, pr_9437, pr_9461⟩
private theorem at_9450 : P 9450 := ⟨11, pr_9439, pr_9461⟩

set_option maxRecDepth 1000000 in
private theorem block_0 (i : Fin 20) : P (9151 + i.val) := by
  fin_cases i
  · exact at_9151
  · exact at_9152
  · exact at_9153
  · exact at_9154
  · exact at_9155
  · exact at_9156
  · exact at_9157
  · exact at_9158
  · exact at_9159
  · exact at_9160
  · exact at_9161
  · exact at_9162
  · exact at_9163
  · exact at_9164
  · exact at_9165
  · exact at_9166
  · exact at_9167
  · exact at_9168
  · exact at_9169
  · exact at_9170

set_option maxRecDepth 1000000 in
private theorem block_20 (i : Fin 20) : P (9171 + i.val) := by
  fin_cases i
  · exact at_9171
  · exact at_9172
  · exact at_9173
  · exact at_9174
  · exact at_9175
  · exact at_9176
  · exact at_9177
  · exact at_9178
  · exact at_9179
  · exact at_9180
  · exact at_9181
  · exact at_9182
  · exact at_9183
  · exact at_9184
  · exact at_9185
  · exact at_9186
  · exact at_9187
  · exact at_9188
  · exact at_9189
  · exact at_9190

set_option maxRecDepth 1000000 in
private theorem block_40 (i : Fin 20) : P (9191 + i.val) := by
  fin_cases i
  · exact at_9191
  · exact at_9192
  · exact at_9193
  · exact at_9194
  · exact at_9195
  · exact at_9196
  · exact at_9197
  · exact at_9198
  · exact at_9199
  · exact at_9200
  · exact at_9201
  · exact at_9202
  · exact at_9203
  · exact at_9204
  · exact at_9205
  · exact at_9206
  · exact at_9207
  · exact at_9208
  · exact at_9209
  · exact at_9210

set_option maxRecDepth 1000000 in
private theorem block_60 (i : Fin 20) : P (9211 + i.val) := by
  fin_cases i
  · exact at_9211
  · exact at_9212
  · exact at_9213
  · exact at_9214
  · exact at_9215
  · exact at_9216
  · exact at_9217
  · exact at_9218
  · exact at_9219
  · exact at_9220
  · exact at_9221
  · exact at_9222
  · exact at_9223
  · exact at_9224
  · exact at_9225
  · exact at_9226
  · exact at_9227
  · exact at_9228
  · exact at_9229
  · exact at_9230

set_option maxRecDepth 1000000 in
private theorem block_80 (i : Fin 20) : P (9231 + i.val) := by
  fin_cases i
  · exact at_9231
  · exact at_9232
  · exact at_9233
  · exact at_9234
  · exact at_9235
  · exact at_9236
  · exact at_9237
  · exact at_9238
  · exact at_9239
  · exact at_9240
  · exact at_9241
  · exact at_9242
  · exact at_9243
  · exact at_9244
  · exact at_9245
  · exact at_9246
  · exact at_9247
  · exact at_9248
  · exact at_9249
  · exact at_9250

set_option maxRecDepth 1000000 in
private theorem block_100 (i : Fin 20) : P (9251 + i.val) := by
  fin_cases i
  · exact at_9251
  · exact at_9252
  · exact at_9253
  · exact at_9254
  · exact at_9255
  · exact at_9256
  · exact at_9257
  · exact at_9258
  · exact at_9259
  · exact at_9260
  · exact at_9261
  · exact at_9262
  · exact at_9263
  · exact at_9264
  · exact at_9265
  · exact at_9266
  · exact at_9267
  · exact at_9268
  · exact at_9269
  · exact at_9270

set_option maxRecDepth 1000000 in
private theorem block_120 (i : Fin 20) : P (9271 + i.val) := by
  fin_cases i
  · exact at_9271
  · exact at_9272
  · exact at_9273
  · exact at_9274
  · exact at_9275
  · exact at_9276
  · exact at_9277
  · exact at_9278
  · exact at_9279
  · exact at_9280
  · exact at_9281
  · exact at_9282
  · exact at_9283
  · exact at_9284
  · exact at_9285
  · exact at_9286
  · exact at_9287
  · exact at_9288
  · exact at_9289
  · exact at_9290

set_option maxRecDepth 1000000 in
private theorem block_140 (i : Fin 20) : P (9291 + i.val) := by
  fin_cases i
  · exact at_9291
  · exact at_9292
  · exact at_9293
  · exact at_9294
  · exact at_9295
  · exact at_9296
  · exact at_9297
  · exact at_9298
  · exact at_9299
  · exact at_9300
  · exact at_9301
  · exact at_9302
  · exact at_9303
  · exact at_9304
  · exact at_9305
  · exact at_9306
  · exact at_9307
  · exact at_9308
  · exact at_9309
  · exact at_9310

set_option maxRecDepth 1000000 in
private theorem block_160 (i : Fin 20) : P (9311 + i.val) := by
  fin_cases i
  · exact at_9311
  · exact at_9312
  · exact at_9313
  · exact at_9314
  · exact at_9315
  · exact at_9316
  · exact at_9317
  · exact at_9318
  · exact at_9319
  · exact at_9320
  · exact at_9321
  · exact at_9322
  · exact at_9323
  · exact at_9324
  · exact at_9325
  · exact at_9326
  · exact at_9327
  · exact at_9328
  · exact at_9329
  · exact at_9330

set_option maxRecDepth 1000000 in
private theorem block_180 (i : Fin 20) : P (9331 + i.val) := by
  fin_cases i
  · exact at_9331
  · exact at_9332
  · exact at_9333
  · exact at_9334
  · exact at_9335
  · exact at_9336
  · exact at_9337
  · exact at_9338
  · exact at_9339
  · exact at_9340
  · exact at_9341
  · exact at_9342
  · exact at_9343
  · exact at_9344
  · exact at_9345
  · exact at_9346
  · exact at_9347
  · exact at_9348
  · exact at_9349
  · exact at_9350

set_option maxRecDepth 1000000 in
private theorem block_200 (i : Fin 20) : P (9351 + i.val) := by
  fin_cases i
  · exact at_9351
  · exact at_9352
  · exact at_9353
  · exact at_9354
  · exact at_9355
  · exact at_9356
  · exact at_9357
  · exact at_9358
  · exact at_9359
  · exact at_9360
  · exact at_9361
  · exact at_9362
  · exact at_9363
  · exact at_9364
  · exact at_9365
  · exact at_9366
  · exact at_9367
  · exact at_9368
  · exact at_9369
  · exact at_9370

set_option maxRecDepth 1000000 in
private theorem block_220 (i : Fin 20) : P (9371 + i.val) := by
  fin_cases i
  · exact at_9371
  · exact at_9372
  · exact at_9373
  · exact at_9374
  · exact at_9375
  · exact at_9376
  · exact at_9377
  · exact at_9378
  · exact at_9379
  · exact at_9380
  · exact at_9381
  · exact at_9382
  · exact at_9383
  · exact at_9384
  · exact at_9385
  · exact at_9386
  · exact at_9387
  · exact at_9388
  · exact at_9389
  · exact at_9390

set_option maxRecDepth 1000000 in
private theorem block_240 (i : Fin 20) : P (9391 + i.val) := by
  fin_cases i
  · exact at_9391
  · exact at_9392
  · exact at_9393
  · exact at_9394
  · exact at_9395
  · exact at_9396
  · exact at_9397
  · exact at_9398
  · exact at_9399
  · exact at_9400
  · exact at_9401
  · exact at_9402
  · exact at_9403
  · exact at_9404
  · exact at_9405
  · exact at_9406
  · exact at_9407
  · exact at_9408
  · exact at_9409
  · exact at_9410

set_option maxRecDepth 1000000 in
private theorem block_260 (i : Fin 20) : P (9411 + i.val) := by
  fin_cases i
  · exact at_9411
  · exact at_9412
  · exact at_9413
  · exact at_9414
  · exact at_9415
  · exact at_9416
  · exact at_9417
  · exact at_9418
  · exact at_9419
  · exact at_9420
  · exact at_9421
  · exact at_9422
  · exact at_9423
  · exact at_9424
  · exact at_9425
  · exact at_9426
  · exact at_9427
  · exact at_9428
  · exact at_9429
  · exact at_9430

set_option maxRecDepth 1000000 in
private theorem block_280 (i : Fin 20) : P (9431 + i.val) := by
  fin_cases i
  · exact at_9431
  · exact at_9432
  · exact at_9433
  · exact at_9434
  · exact at_9435
  · exact at_9436
  · exact at_9437
  · exact at_9438
  · exact at_9439
  · exact at_9440
  · exact at_9441
  · exact at_9442
  · exact at_9443
  · exact at_9444
  · exact at_9445
  · exact at_9446
  · exact at_9447
  · exact at_9448
  · exact at_9449
  · exact at_9450

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem proof : OMA.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hn hu _
  let i := n - 9151
  by_cases h0 : i < 20
  · have hlow : 0 ≤ i := by omega
    let v : Fin 20 := ⟨i-0, by omega⟩
    have he : 9151 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_0 v
  by_cases h20 : i < 40
  · have hlow : 20 ≤ i := by omega
    let v : Fin 20 := ⟨i-20, by omega⟩
    have he : 9171 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_20 v
  by_cases h40 : i < 60
  · have hlow : 40 ≤ i := by omega
    let v : Fin 20 := ⟨i-40, by omega⟩
    have he : 9191 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_40 v
  by_cases h60 : i < 80
  · have hlow : 60 ≤ i := by omega
    let v : Fin 20 := ⟨i-60, by omega⟩
    have he : 9211 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_60 v
  by_cases h80 : i < 100
  · have hlow : 80 ≤ i := by omega
    let v : Fin 20 := ⟨i-80, by omega⟩
    have he : 9231 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_80 v
  by_cases h100 : i < 120
  · have hlow : 100 ≤ i := by omega
    let v : Fin 20 := ⟨i-100, by omega⟩
    have he : 9251 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_100 v
  by_cases h120 : i < 140
  · have hlow : 120 ≤ i := by omega
    let v : Fin 20 := ⟨i-120, by omega⟩
    have he : 9271 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_120 v
  by_cases h140 : i < 160
  · have hlow : 140 ≤ i := by omega
    let v : Fin 20 := ⟨i-140, by omega⟩
    have he : 9291 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_140 v
  by_cases h160 : i < 180
  · have hlow : 160 ≤ i := by omega
    let v : Fin 20 := ⟨i-160, by omega⟩
    have he : 9311 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_160 v
  by_cases h180 : i < 200
  · have hlow : 180 ≤ i := by omega
    let v : Fin 20 := ⟨i-180, by omega⟩
    have he : 9331 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_180 v
  by_cases h200 : i < 220
  · have hlow : 200 ≤ i := by omega
    let v : Fin 20 := ⟨i-200, by omega⟩
    have he : 9351 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_200 v
  by_cases h220 : i < 240
  · have hlow : 220 ≤ i := by omega
    let v : Fin 20 := ⟨i-220, by omega⟩
    have he : 9371 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_220 v
  by_cases h240 : i < 260
  · have hlow : 240 ≤ i := by omega
    let v : Fin 20 := ⟨i-240, by omega⟩
    have he : 9391 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_240 v
  by_cases h260 : i < 280
  · have hlow : 260 ≤ i := by omega
    let v : Fin 20 := ⟨i-260, by omega⟩
    have he : 9411 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_260 v
  by_cases h280 : i < 300
  · have hlow : 280 ≤ i := by omega
    let v : Fin 20 := ⟨i-280, by omega⟩
    have he : 9431 + v.val = n := by dsimp [v, i] at *; omega
    exact he ▸ block_280 v
  · exfalso; dsimp [i] at *; omega

end Cert325142

theorem OMA.solution : OMA.R_oeis_a325142_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := Cert325142.proof
