import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1

/-! Canonical chains through 44 graphs on 11 vertices, split into 2 groups. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1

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
  ∀ q11 q12 q13 q14 q15 q16 : ℕ, (∃ x ∈ ((List.range 22).map (fun t => (0x3f63c7b0e000007e5ba7b1200000fcf9643430000638de3987000201f336a2a2620009e3dcc47800800f8baf9f0208021f9e2d058e00002f335496660000ce1fe632c60000ed71700f600440f8f9f3e0610007139274d019808f87c793c1080303d62e52856600f87c01831293c83c2d5652904258f47679ea00021351c5920006507e0068994ab00843b1be1b8d001003e66a534ce000 >>> (55 * t)) % 2 ^ 55)), iso 11 q11 x) →
    st 11 q11 q12 → st 12 q12 q13 → st 13 q13 q14 → st 14 q14 q15 → st 15 q15 q16 →
    ∃ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), iso 16 q16 l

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
  ∀ q11 q12 q13 q14 q15 q16 : ℕ, (∃ x ∈ ((List.range 22).map (fun t => (0x7f3fbfff000001fcfefd00000011f8fcfdf4000027f3f8fc08200007f3fc7f0000000fc7e7dfa000011f8fcfc7c108007fbfffc00000007f7e7e03000000ff8778f0000001df1ee1c0844001ff0cf1e780000cf679fb0c000007ef8f80e3800039dce3e618c0001f8fdf3e060000763b3cf9000199ecf9fc00000131f8df1fc0000801f95e3d85000006e3afc070004403edcbc0710400 >>> (55 * t)) % 2 ^ 55)), iso 11 q11 x) →
    st 11 q11 q12 → st 12 q12 q13 → st 13 q13 q14 → st 14 q14 q15 → st 15 q15 q16 →
    ∃ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), iso 16 q16 l

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1.H4] at h1 h2 ⊢
  intro q11 q12 q13 q14 q15 q16 hx s11 s12 s13 s14 s15
  obtain ⟨x, hx, hi⟩ := hx
  rcases (by decide +kernel : ∀ x ∈ ((List.range 44).map (fun t => (0x1fcfefffc000007f3fbf400000047e3f3f7d000009fcfe3f02080001fcff1fc0000003f1f9f7e8000047e3f3f1f042001feffff00000001fdf9f80c000003fe1de3c00000077c7b8702110007fc33c79e000033d9e7ec3000001fbe3e038e0000e7738f986300007e3f7cf8180001d8ecf3e4000667b3e7f0000004c7e37c7f00002007e578f61400001b8ebf01c001100fb72f01c410003f63c7b0e000007e5ba7b1200000fcf9643430000638de3987000201f336a2a2620009e3dcc47800800f8baf9f0208021f9e2d058e00002f335496660000ce1fe632c60000ed71700f600440f8f9f3e0610007139274d019808f87c793c1080303d62e52856600f87c01831293c83c2d5652904258f47679ea00021351c5920006507e0068994ab00843b1be1b8d001003e66a534ce000 >>> (55 * t)) % 2 ^ 55)), x ∈ ((List.range 22).map (fun t => (0x3f63c7b0e000007e5ba7b1200000fcf9643430000638de3987000201f336a2a2620009e3dcc47800800f8baf9f0208021f9e2d058e00002f335496660000ce1fe632c60000ed71700f600440f8f9f3e0610007139274d019808f87c793c1080303d62e52856600f87c01831293c83c2d5652904258f47679ea00021351c5920006507e0068994ab00843b1be1b8d001003e66a534ce000 >>> (55 * t)) % 2 ^ 55)) ∨ x ∈ ((List.range 22).map (fun t => (0x7f3fbfff000001fcfefd00000011f8fcfdf4000027f3f8fc08200007f3fc7f0000000fc7e7dfa000011f8fcfc7c108007fbfffc00000007f7e7e03000000ff8778f0000001df1ee1c0844001ff0cf1e780000cf679fb0c000007ef8f80e3800039dce3e618c0001f8fdf3e060000763b3cf9000199ecf9fc00000131f8df1fc0000801f95e3d85000006e3afc070004403edcbc0710400 >>> (55 * t)) % 2 ^ 55))) x hx with h | h
  · obtain ⟨l, hl, hl'⟩ := h1 q11 q12 q13 q14 q15 q16 ⟨x, h, hi⟩ s11 s12 s13 s14 s15
    exact ⟨l, (by decide +kernel : ∀ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120))) l hl, hl'⟩
  · obtain ⟨l, hl, hl'⟩ := h2 q11 q12 q13 q14 q15 q16 ⟨x, h, hi⟩ s11 s12 s13 s14 s15
    exact ⟨l, (by decide +kernel : ∀ l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120)), l ∈ ((List.range 0).map (fun t => (0x0 >>> (120 * t)) % 2 ^ 120))) l hl, hl'⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1
