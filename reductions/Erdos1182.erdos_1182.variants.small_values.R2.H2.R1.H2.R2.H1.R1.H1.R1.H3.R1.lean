import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1

/-! Canonical chains through 9 graphs on 11 vertices: one step (certificate) and the subtrees below. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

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
  ∀ p q : ℕ, (∃ x ∈ ((List.range 9).map (fun t => (0x7e3f3f7ff80001f0f8f9f0211267e3f3f0104212c7c3e3e7c0424a83ee3e338e70003b1d9d80c31f801db1c3dc7044000f948b6a56900399cc03250bb40 >>> (55 * t)) % 2 ^ 55)), iso 11 p x) → st 11 p q →
    ∃ c ∈ ((List.range 38).map (fun t => (0xfc3f1f9fbf02112c3f8fe7f7ffe000000fc3f1f9fbe8000047e1f8fcfc041088b1f87e3f3f0104212c3e8fa7e7efc000010f7c39e1e3c0844801fb8fc73871c00003c6f187c70e39c000e3b8fc71830c7c000f63d9edf3e0000181d876c7c771c11200eec787dc381080009b49cb1c90d822039c20f78874e39c0041f98fc63971c000007bc28e9e3c0600101d98f39c671c11201f87e3747c1043000f43d1e81224a506d6699a30b09c7011cd9665852523e6cc000ec3b1e5e798000c9c6718323263f000b03e59d2cd26608000334a42cd4544404b0ce4de854a21184800fa998a11699240033ccf07d050f06001f87e0060a14296611f01e169a438821007c0785a990c28c006c9cc00c0e313a580398ec797cf80001230e1df0ce1c3840018985e6c6ce210300745d107070cf4400dd47505454061c4b2 >>> (66 * t)) % 2 ^ 66)), iso 12 q c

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
  ∀ q12 q13 q14 q15 q16 : ℕ, (∃ x ∈ ((List.range 12).map (fun t => (0xfc3f1f9fbf02112c3f8fe7f7ffe0000038ee3f1c60c31f0001d876c7c771c112026d272c724360880e7083de21d38e700107663ce719c7044819a668c2c271c0473719c60c8c98fc002c334a42cd4544404b626179b1b38840c01d47505454061c4b2 >>> (66 * t)) % 2 ^ 66)), iso 12 q12 x) →
    st 12 q12 q13 → st 13 q13 q14 → st 14 q14 q15 → st 15 q15 q16 →
    ∃ l ∈ ((List.range 21).map (fun t => (0xff0003f81fc1fc3f8fe7f7ffe0000031c746e1c8dc7380180c0c000070defc000f807c04e49cb8dc60012499b3099e19b909c61d23e208848618220008ea1c5984d834f0b0060142852a04fe0000f00b412c439e0f0f01020840f8001c80a88d05c20f0082282315f8fe0000780d8154499d0e8f0081060001f2193b0780fcd0cc298580c30000614d8530164164c6d266c728000510fe0006600cc2a84b0d255f00211200f8001130864384a6325c0211896113f8000c60a48c85e00f00c12423995822950c48918a15f07a00804040f0c0fe0000d809c33039162d8e4040a100213504a81a81975021306508004021f8001c08d08a51582d008148429cf8fe0004700e415431970d4e20241080f8001380a48c85c239008124239978f80008d0894d21c21e01221163a960fe0000781b024c3c164d1e41010500 >>> (120 * t)) % 2 ^ 120)), iso 16 q16 l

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
  ∀ q12 q13 q14 q15 q16 : ℕ, (∃ x ∈ ((List.range 13).map (fun t => (0x19665852523e6cc000ec3b1e5e798000c80f9674b3499820000ce4de854a21184800fa998a11699240033ccf07d050f06001f87e0060a14296611f01e169a438821007c0785a990c28c006c9cc00c0e313a580398ec797cf80001230e1df0ce1c384001d17441c1c33d1003 >>> (66 * t)) % 2 ^ 66)), iso 12 q12 x) →
    st 12 q12 q13 → st 13 q13 q14 → st 14 q14 q15 → st 15 q15 q16 →
    ∃ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), iso 16 q16 l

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
  ∀ q12 q13 q14 q15 q16 : ℕ, (∃ x ∈ ((List.range 13).map (fun t => (0x3f0fc7e7efa000011f87e3f3f0104222c7e1f8fcfc041084b0fa3e9f9fbf0000043df0e7878f02112007ee3f1ce1c700000f1bc61f1c38e70000f63d9edf3e0000183bb1e1f70e04200007e63f18e5c7000001ef0a3a78f0180041f87e3747c1043000f43d1e81224a506d >>> (66 * t)) % 2 ^ 66)), iso 12 q12 x) →
    st 12 q12 q13 → st 13 q13 q14 → st 14 q14 q15 → st 15 q15 q16 →
    ∃ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), iso 16 q16 l

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  dsimp only [H1, H2, H3, H4, OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1.H3] at h1 h2 h3 h4 ⊢
  intro q11 q12 q13 q14 q15 q16 hx s11 s12 s13 s14 s15
  obtain ⟨c, hc, hi⟩ := h1 q11 q12 hx s11
  rcases (by decide +kernel : ∀ c ∈ ((List.range 38).map (fun t => (0xfc3f1f9fbf02112c3f8fe7f7ffe000000fc3f1f9fbe8000047e1f8fcfc041088b1f87e3f3f0104212c3e8fa7e7efc000010f7c39e1e3c0844801fb8fc73871c00003c6f187c70e39c000e3b8fc71830c7c000f63d9edf3e0000181d876c7c771c11200eec787dc381080009b49cb1c90d822039c20f78874e39c0041f98fc63971c000007bc28e9e3c0600101d98f39c671c11201f87e3747c1043000f43d1e81224a506d6699a30b09c7011cd9665852523e6cc000ec3b1e5e798000c9c6718323263f000b03e59d2cd26608000334a42cd4544404b0ce4de854a21184800fa998a11699240033ccf07d050f06001f87e0060a14296611f01e169a438821007c0785a990c28c006c9cc00c0e313a580398ec797cf80001230e1df0ce1c3840018985e6c6ce210300745d107070cf4400dd47505454061c4b2 >>> (66 * t)) % 2 ^ 66)), c ∈ ((List.range 12).map (fun t => (0xfc3f1f9fbf02112c3f8fe7f7ffe0000038ee3f1c60c31f0001d876c7c771c112026d272c724360880e7083de21d38e700107663ce719c7044819a668c2c271c0473719c60c8c98fc002c334a42cd4544404b626179b1b38840c01d47505454061c4b2 >>> (66 * t)) % 2 ^ 66)) ∨ c ∈ ((List.range 13).map (fun t => (0x19665852523e6cc000ec3b1e5e798000c80f9674b3499820000ce4de854a21184800fa998a11699240033ccf07d050f06001f87e0060a14296611f01e169a438821007c0785a990c28c006c9cc00c0e313a580398ec797cf80001230e1df0ce1c384001d17441c1c33d1003 >>> (66 * t)) % 2 ^ 66)) ∨ c ∈ ((List.range 13).map (fun t => (0x3f0fc7e7efa000011f87e3f3f0104222c7e1f8fcfc041084b0fa3e9f9fbf0000043df0e7878f02112007ee3f1ce1c700000f1bc61f1c38e70000f63d9edf3e0000183bb1e1f70e04200007e63f18e5c7000001ef0a3a78f0180041f87e3747c1043000f43d1e81224a506d >>> (66 * t)) % 2 ^ 66))) c hc with h | h | h
  · obtain ⟨l, hl, hl'⟩ := h2 q12 q13 q14 q15 q16 ⟨c, h, hi⟩ s12 s13 s14 s15
    exact ⟨l, (by decide +kernel : ∀ l ∈ ((List.range 21).map (fun t => (0xff0003f81fc1fc3f8fe7f7ffe0000031c746e1c8dc7380180c0c000070defc000f807c04e49cb8dc60012499b3099e19b909c61d23e208848618220008ea1c5984d834f0b0060142852a04fe0000f00b412c439e0f0f01020840f8001c80a88d05c20f0082282315f8fe0000780d8154499d0e8f0081060001f2193b0780fcd0cc298580c30000614d8530164164c6d266c728000510fe0006600cc2a84b0d255f00211200f8001130864384a6325c0211896113f8000c60a48c85e00f00c12423995822950c48918a15f07a00804040f0c0fe0000d809c33039162d8e4040a100213504a81a81975021306508004021f8001c08d08a51582d008148429cf8fe0004700e415431970d4e20241080f8001380a48c85c239008124239978f80008d0894d21c21e01221163a960fe0000781b024c3c164d1e41010500 >>> (120 * t)) % 2 ^ 120)), l ∈ ((List.range 21).map (fun t => (0xff0003f81fc1fc3f8fe7f7ffe0000031c746e1c8dc7380180c0c000070defc000f807c04e49cb8dc60012499b3099e19b909c61d23e208848618220008ea1c5984d834f0b0060142852a04fe0000f00b412c439e0f0f01020840f8001c80a88d05c20f0082282315f8fe0000780d8154499d0e8f0081060001f2193b0780fcd0cc298580c30000614d8530164164c6d266c728000510fe0006600cc2a84b0d255f00211200f8001130864384a6325c0211896113f8000c60a48c85e00f00c12423995822950c48918a15f07a00804040f0c0fe0000d809c33039162d8e4040a100213504a81a81975021306508004021f8001c08d08a51582d008148429cf8fe0004700e415431970d4e20241080f8001380a48c85c239008124239978f80008d0894d21c21e01221163a960fe0000781b024c3c164d1e41010500 >>> (120 * t)) % 2 ^ 120))) l hl, hl'⟩
  · obtain ⟨l, hl, hl'⟩ := h3 q12 q13 q14 q15 q16 ⟨c, h, hi⟩ s12 s13 s14 s15
    exact ⟨l, (by decide +kernel : ∀ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), l ∈ ((List.range 21).map (fun t => (0xff0003f81fc1fc3f8fe7f7ffe0000031c746e1c8dc7380180c0c000070defc000f807c04e49cb8dc60012499b3099e19b909c61d23e208848618220008ea1c5984d834f0b0060142852a04fe0000f00b412c439e0f0f01020840f8001c80a88d05c20f0082282315f8fe0000780d8154499d0e8f0081060001f2193b0780fcd0cc298580c30000614d8530164164c6d266c728000510fe0006600cc2a84b0d255f00211200f8001130864384a6325c0211896113f8000c60a48c85e00f00c12423995822950c48918a15f07a00804040f0c0fe0000d809c33039162d8e4040a100213504a81a81975021306508004021f8001c08d08a51582d008148429cf8fe0004700e415431970d4e20241080f8001380a48c85c239008124239978f80008d0894d21c21e01221163a960fe0000781b024c3c164d1e41010500 >>> (120 * t)) % 2 ^ 120))) l hl, hl'⟩
  · obtain ⟨l, hl, hl'⟩ := h4 q12 q13 q14 q15 q16 ⟨c, h, hi⟩ s12 s13 s14 s15
    exact ⟨l, (by decide +kernel : ∀ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), l ∈ ((List.range 21).map (fun t => (0xff0003f81fc1fc3f8fe7f7ffe0000031c746e1c8dc7380180c0c000070defc000f807c04e49cb8dc60012499b3099e19b909c61d23e208848618220008ea1c5984d834f0b0060142852a04fe0000f00b412c439e0f0f01020840f8001c80a88d05c20f0082282315f8fe0000780d8154499d0e8f0081060001f2193b0780fcd0cc298580c30000614d8530164164c6d266c728000510fe0006600cc2a84b0d255f00211200f8001130864384a6325c0211896113f8000c60a48c85e00f00c12423995822950c48918a15f07a00804040f0c0fe0000d809c33039162d8e4040a100213504a81a81975021306508004021f8001c08d08a51582d008148429cf8fe0004700e415431970d4e20241080f8001380a48c85c239008124239978f80008d0894d21c21e01221163a960fe0000781b024c3c164d1e41010500 >>> (120 * t)) % 2 ^ 120))) l hl, hl'⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1
