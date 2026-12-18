import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2

/-! The three Brandt–Brinkmann–Harmuth templates of the penultimate classification, one hypothesis each (orders 9, 10 and 10). -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1

def H1 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 16), Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
  (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i<j → (2251801971660822 : ℕ).testBit (i.val*9+j.val)=false → ¬P.Adj (f i) (f j)) →
  ∃ q∈([0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000] : List ℕ), ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H2 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  ∃ q∈([0x1613219570c23d09828633c808844428445a08,0x9a056606c244428c22514a45243c0186141121,0x1026c0193542ab0d45282965528b8020808400c,0xc0f2319864a06d0398f31f07a00202020e100,0x6660a6524b512c8698694cd33380408006121,0x25d01ad04bc0d730eb0e922b0ba050a100001,0x3099309660d38332401803482130660c084033,0x46194a2564640e115266142d14dc0303122121,0x1f80005c20d822c319258e29a001060971a0cf2,0x7f007f18f1833066466543d0f5826c000000,0x673098f049e0d9c9386c73831980408003300,0x9c7063b12664999b0db0f04209040871c1120,0xc19cc19c04c61318e4ce4db66d80000c08401e,0xc8c7c8c70e7039c63e1c1f80180c0c00001df8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

def H3 : Prop :=
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  ∃ q∈([0xc229c119110c223403fc003412254a2900d080,0x102780187c2148488a90d11556a2002080105a8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 t
  fin_cases t
  · exact h1
  · exact h2
  · exact h3

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1
