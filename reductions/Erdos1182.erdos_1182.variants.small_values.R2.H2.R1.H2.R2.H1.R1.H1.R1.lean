import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1

/-! The order-9 template via canonical deletion chains: every maximal avoider on 16 vertices has a chain of canonical one-vertex extensions (H1); chains reach one of the 53 avoiders on 11 vertices (H2); the subtrees above them end at the listed graphs (H3, H4). -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  let E := fun q a b : ℕ => a != b && q.testBit (max a b * (max a b - 1) / 2 + min a b)
  let M := fun m q : ℕ => (∀ a < m, ∀ b < m, a ≠ b → E q a b = false → ∃ z < m, E q a z ∧ E q b z) ∧
    ¬∃ f : Fin 9 ↪ Fin m, ∀ i j : Fin 9, i < j → (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → E q (f i) (f j) = false
  let N := fun m q a : ℕ => (List.range m).filter (E q a)
  let s := fun m q a : ℕ => ((N m q a).map (fun b => (N m q b).length)).sum
  let I := fun m q a : ℕ => ((N m q a).length * 256 + s m q a) * 4096 + ((N m q a).map (s m q)).sum
  let st := fun m p q : ℕ => M (m+1) q ∧ (∀ u ≤ m, I (m+1) q 0 ≤ I (m+1) q u) ∧
    ∀ a < m, ∀ b < m, E q (a+1) (b+1) = (E p a b && !(E q 0 (a+1) && E q 0 (b+1)))
  let iso := fun m q r : ℕ => ∃ e : Fin m ≃ Fin m, ∀ a b : Fin m, E q a b = E r (e a) (e b)
  ∀ P : SimpleGraph (Fin 16), Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
  (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i<j → (2251801971660822 : ℕ).testBit (i.val*9+j.val)=false → ¬P.Adj (f i) (f j)) →
  ∃ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 : ℕ, st 0 q0 q1 ∧ st 1 q1 q2 ∧ st 2 q2 q3 ∧ st 3 q3 q4 ∧ st 4 q4 q5 ∧ st 5 q5 q6 ∧ st 6 q6 q7 ∧ st 7 q7 q8 ∧ st 8 q8 q9 ∧ st 9 q9 q10 ∧ st 10 q10 q11 ∧ st 11 q11 q12 ∧ st 12 q12 q13 ∧ st 13 q13 q14 ∧ st 14 q14 q15 ∧ st 15 q15 q16 ∧
    ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔ E q16 (e i) (e j) = true

def H2 : Prop :=
  let E := fun q a b : ℕ => a != b && q.testBit (max a b * (max a b - 1) / 2 + min a b)
  let M := fun m q : ℕ => (∀ a < m, ∀ b < m, a ≠ b → E q a b = false → ∃ z < m, E q a z ∧ E q b z) ∧
    ¬∃ f : Fin 9 ↪ Fin m, ∀ i j : Fin 9, i < j → (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → E q (f i) (f j) = false
  let N := fun m q a : ℕ => (List.range m).filter (E q a)
  let s := fun m q a : ℕ => ((N m q a).map (fun b => (N m q b).length)).sum
  let I := fun m q a : ℕ => ((N m q a).length * 256 + s m q a) * 4096 + ((N m q a).map (s m q)).sum
  let st := fun m p q : ℕ => M (m+1) q ∧ (∀ u ≤ m, I (m+1) q 0 ≤ I (m+1) q u) ∧
    ∀ a < m, ∀ b < m, E q (a+1) (b+1) = (E p a b && !(E q 0 (a+1) && E q 0 (b+1)))
  let iso := fun m q r : ℕ => ∃ e : Fin m ≃ Fin m, ∀ a b : Fin m, E q a b = E r (e a) (e b)
  ∀ q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 : ℕ, (∃ x ∈ ((List.range 1).map (fun t => (0x0 >>> (0 * t)) % 2 ^ 0)), iso 0 q0 x) →
    st 0 q0 q1 → st 1 q1 q2 → st 2 q2 q3 → st 3 q3 q4 → st 4 q4 q5 → st 5 q5 q6 → st 6 q6 q7 → st 7 q7 q8 → st 8 q8 q9 → st 9 q9 q10 → st 10 q10 q11 →
    ∃ c ∈ ((List.range 53).map (fun t => (0x7e3f3f7ff80001fcfefffc000007f3fbf400000047e3f3f7d000008f87c7cf8108933f9fc7e04100003f9fe3f80000007e3f3efd000008fc7e7e3e084003f1f9f808210963e1f1f3e021254ff7fff80000000fefcfc06000001ff0ef1e0000003be3dc381088003fe19e3cf000019ecf3f61800000fdf1f01c7000073b9c7cc3180003f1fbe7c0c00003ee3e338e70003b1d9d80c31f803b1d9e7c8000ccf67cfe00000098fc6f8fe0000400fcaf1ec280000371d7e038002201f6e5e038820007ec78f61c00000fcb74f62400001f9f2c86860000c71bc730e000403e66d4544c40013c7b988f001001db1c3dc7044003e2ebe7c0820087e78b416380000bccd5259980003387f98cb180003b5c5c03d801103e3e7cf8184001c4e49d34066023e1f1e4f04200c0f58b94a159803e1f0060c4a4f20f0b5594a410963d1d9e7a800084d471648001941f801a2652ac0210ec6f86e34004007ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55)), iso 11 q11 c

def H3 : Prop :=
  let E := fun q a b : ℕ => a != b && q.testBit (max a b * (max a b - 1) / 2 + min a b)
  let M := fun m q : ℕ => (∀ a < m, ∀ b < m, a ≠ b → E q a b = false → ∃ z < m, E q a z ∧ E q b z) ∧
    ¬∃ f : Fin 9 ↪ Fin m, ∀ i j : Fin 9, i < j → (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → E q (f i) (f j) = false
  let N := fun m q a : ℕ => (List.range m).filter (E q a)
  let s := fun m q a : ℕ => ((N m q a).map (fun b => (N m q b).length)).sum
  let I := fun m q a : ℕ => ((N m q a).length * 256 + s m q a) * 4096 + ((N m q a).map (s m q)).sum
  let st := fun m p q : ℕ => M (m+1) q ∧ (∀ u ≤ m, I (m+1) q 0 ≤ I (m+1) q u) ∧
    ∀ a < m, ∀ b < m, E q (a+1) (b+1) = (E p a b && !(E q 0 (a+1) && E q 0 (b+1)))
  let iso := fun m q r : ℕ => ∃ e : Fin m ≃ Fin m, ∀ a b : Fin m, E q a b = E r (e a) (e b)
  ∀ q11 q12 q13 q14 q15 q16 : ℕ, (∃ x ∈ ((List.range 9).map (fun t => (0x7e3f3f7ff80001f0f8f9f0211267e3f3f0104212c7c3e3e7c0424a83ee3e338e70003b1d9d80c31f801db1c3dc7044000f948b6a56900399cc03250bb40 >>> (55 * t)) % 2 ^ 55)), iso 11 q11 x) →
    st 11 q11 q12 → st 12 q12 q13 → st 13 q13 q14 → st 14 q14 q15 → st 15 q15 q16 →
    ∃ l ∈ ((List.range 21).map (fun t => (0xff0003f81fc1fc3f8fe7f7ffe0000031c746e1c8dc7380180c0c000070defc000f807c04e49cb8dc60012499b3099e19b909c61d23e208848618220008ea1c5984d834f0b0060142852a04fe0000f00b412c439e0f0f01020840f8001c80a88d05c20f0082282315f8fe0000780d8154499d0e8f0081060001f2193b0780fcd0cc298580c30000614d8530164164c6d266c728000510fe0006600cc2a84b0d255f00211200f8001130864384a6325c0211896113f8000c60a48c85e00f00c12423995822950c48918a15f07a00804040f0c0fe0000d809c33039162d8e4040a100213504a81a81975021306508004021f8001c08d08a51582d008148429cf8fe0004700e415431970d4e20241080f8001380a48c85c239008124239978f80008d0894d21c21e01221163a960fe0000781b024c3c164d1e41010500 >>> (120 * t)) % 2 ^ 120)), iso 16 q16 l

def H4 : Prop :=
  let E := fun q a b : ℕ => a != b && q.testBit (max a b * (max a b - 1) / 2 + min a b)
  let M := fun m q : ℕ => (∀ a < m, ∀ b < m, a ≠ b → E q a b = false → ∃ z < m, E q a z ∧ E q b z) ∧
    ¬∃ f : Fin 9 ↪ Fin m, ∀ i j : Fin 9, i < j → (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → E q (f i) (f j) = false
  let N := fun m q a : ℕ => (List.range m).filter (E q a)
  let s := fun m q a : ℕ => ((N m q a).map (fun b => (N m q b).length)).sum
  let I := fun m q a : ℕ => ((N m q a).length * 256 + s m q a) * 4096 + ((N m q a).map (s m q)).sum
  let st := fun m p q : ℕ => M (m+1) q ∧ (∀ u ≤ m, I (m+1) q 0 ≤ I (m+1) q u) ∧
    ∀ a < m, ∀ b < m, E q (a+1) (b+1) = (E p a b && !(E q 0 (a+1) && E q 0 (b+1)))
  let iso := fun m q r : ℕ => ∃ e : Fin m ≃ Fin m, ∀ a b : Fin m, E q a b = E r (e a) (e b)
  ∀ q11 q12 q13 q14 q15 q16 : ℕ, (∃ x ∈ ((List.range 44).map (fun t => (0x1fcfefffc000007f3fbf400000047e3f3f7d000009fcfe3f02080001fcff1fc0000003f1f9f7e8000047e3f3f1f042001feffff00000001fdf9f80c000003fe1de3c00000077c7b8702110007fc33c79e000033d9e7ec3000001fbe3e038e0000e7738f986300007e3f7cf8180001d8ecf3e4000667b3e7f0000004c7e37c7f00002007e578f61400001b8ebf01c001100fb72f01c410003f63c7b0e000007e5ba7b1200000fcf9643430000638de3987000201f336a2a2620009e3dcc47800800f8baf9f0208021f9e2d058e00002f335496660000ce1fe632c60000ed71700f600440f8f9f3e0610007139274d019808f87c793c1080303d62e52856600f87c01831293c83c2d5652904258f47679ea00021351c5920006507e0068994ab00843b1be1b8d001003e66a534ce000 >>> (55 * t)) % 2 ^ 55)), iso 11 q11 x) →
    st 11 q11 q12 → st 12 q12 q13 → st 13 q13 q14 → st 14 q14 q15 → st 15 q15 q16 →
    ∃ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), iso 16 q16 l

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4
  dsimp only [H1, H2, H3, H4, OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1.H1] at h1 h2 h3 h4 ⊢
  intro P hm hav
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, e, he⟩ := h1 P hm hav
  obtain ⟨c, hc, hi⟩ := h2 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 ⟨0, by decide, Equiv.refl _, fun a => Fin.elim0 a⟩ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  rcases (by decide +kernel : ∀ c ∈ ((List.range 53).map (fun t => (0x7e3f3f7ff80001fcfefffc000007f3fbf400000047e3f3f7d000008f87c7cf8108933f9fc7e04100003f9fe3f80000007e3f3efd000008fc7e7e3e084003f1f9f808210963e1f1f3e021254ff7fff80000000fefcfc06000001ff0ef1e0000003be3dc381088003fe19e3cf000019ecf3f61800000fdf1f01c7000073b9c7cc3180003f1fbe7c0c00003ee3e338e70003b1d9d80c31f803b1d9e7c8000ccf67cfe00000098fc6f8fe0000400fcaf1ec280000371d7e038002201f6e5e038820007ec78f61c00000fcb74f62400001f9f2c86860000c71bc730e000403e66d4544c40013c7b988f001001db1c3dc7044003e2ebe7c0820087e78b416380000bccd5259980003387f98cb180003b5c5c03d801103e3e7cf8184001c4e49d34066023e1f1e4f04200c0f58b94a159803e1f0060c4a4f20f0b5594a410963d1d9e7a800084d471648001941f801a2652ac0210ec6f86e34004007ca45b52b48001f33529a67000399cc03250bb40 >>> (55 * t)) % 2 ^ 55)), c ∈ ((List.range 9).map (fun t => (0x7e3f3f7ff80001f0f8f9f0211267e3f3f0104212c7c3e3e7c0424a83ee3e338e70003b1d9d80c31f801db1c3dc7044000f948b6a56900399cc03250bb40 >>> (55 * t)) % 2 ^ 55)) ∨ c ∈ ((List.range 44).map (fun t => (0x1fcfefffc000007f3fbf400000047e3f3f7d000009fcfe3f02080001fcff1fc0000003f1f9f7e8000047e3f3f1f042001feffff00000001fdf9f80c000003fe1de3c00000077c7b8702110007fc33c79e000033d9e7ec3000001fbe3e038e0000e7738f986300007e3f7cf8180001d8ecf3e4000667b3e7f0000004c7e37c7f00002007e578f61400001b8ebf01c001100fb72f01c410003f63c7b0e000007e5ba7b1200000fcf9643430000638de3987000201f336a2a2620009e3dcc47800800f8baf9f0208021f9e2d058e00002f335496660000ce1fe632c60000ed71700f600440f8f9f3e0610007139274d019808f87c793c1080303d62e52856600f87c01831293c83c2d5652904258f47679ea00021351c5920006507e0068994ab00843b1be1b8d001003e66a534ce000 >>> (55 * t)) % 2 ^ 55))) c hc with h | h
  · obtain ⟨l, hl, e', he'⟩ := h3 q11 q12 q13 q14 q15 q16 ⟨c, h, hi⟩ s11 s12 s13 s14 s15
    refine ⟨l, (by decide +kernel : ∀ l ∈ ((List.range 21).map (fun t => (0xff0003f81fc1fc3f8fe7f7ffe0000031c746e1c8dc7380180c0c000070defc000f807c04e49cb8dc60012499b3099e19b909c61d23e208848618220008ea1c5984d834f0b0060142852a04fe0000f00b412c439e0f0f01020840f8001c80a88d05c20f0082282315f8fe0000780d8154499d0e8f0081060001f2193b0780fcd0cc298580c30000614d8530164164c6d266c728000510fe0006600cc2a84b0d255f00211200f8001130864384a6325c0211896113f8000c60a48c85e00f00c12423995822950c48918a15f07a00804040f0c0fe0000d809c33039162d8e4040a100213504a81a81975021306508004021f8001c08d08a51582d008148429cf8fe0004700e415431970d4e20241080f8001380a48c85c239008124239978f80008d0894d21c21e01221163a960fe0000781b024c3c164d1e41010500 >>> (120 * t)) % 2 ^ 120)), l ∈ ([0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000] : List ℕ)) l hl,
      e.trans e', fun i j => ?_⟩
    rw [he i j, he' (e i) (e j)]
    simp [Equiv.trans_apply, Bool.and_eq_true, bne_iff_ne]
  · obtain ⟨l, hl, e', he'⟩ := h4 q11 q12 q13 q14 q15 q16 ⟨c, h, hi⟩ s11 s12 s13 s14 s15
    refine ⟨l, (by decide +kernel : ∀ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), l ∈ ([0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000] : List ℕ)) l hl,
      e.trans e', fun i j => ?_⟩
    rw [he i j, he' (e i) (e j)]
    simp [Equiv.trans_apply, Bool.and_eq_true, bne_iff_ne]

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1
