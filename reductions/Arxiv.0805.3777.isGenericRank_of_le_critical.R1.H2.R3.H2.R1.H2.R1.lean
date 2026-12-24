import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1

/- Friedland, Conjecture 5.1. In the gap c=b+a−3, write d=ab−2r.
At even d≥4 every even index supplies a start and every nondivisor
of 4d²−5d supplies one more. Complementary divisors straddle 2d.
At d=22 the eight divisors of 1826 leave exactly sixty pairs.
H2 and H3 give their tangent witnesses. H4 retains all other inputs. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1_H2_R1

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem size : 2*({(2,914),(3,610),(4,457),(4,458),(5,366),(6,305),(6,306),(7,262),(8,229),(8,230),(9,204),(10,183),(10,184),(12,153),(12,154),(13,142),(14,131),(14,132),(15,122),(16,115),(16,116),(17,108),(18,102),(18,103),(19,98),(20,92),(20,93),(21,88),(22,84),(23,80),(24,77),(24,78),(25,74),(26,71),(26,72),(27,68),(28,66),(28,67),(29,64),(30,61),(30,62),(31,60),(32,58),(32,59),(33,56),(34,54),(34,55),(35,54),(36,51),(36,52),(37,50),(38,49),(38,50),(39,48),(40,46),(40,47),(41,46),(42,44),(42,45),(43,44)} : Finset (ℕ × ℕ)).card +
    (Nat.divisors 1826).card = 6*22-4 := by decide +kernel

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
private theorem census : ∀ p ∈ ({(2,914),(3,610),(4,457),(4,458),(5,366),(6,305),(6,306),(7,262),(8,229),(8,230),(9,204),(10,183),(10,184),(12,153),(12,154),(13,142),(14,131),(14,132),(15,122),(16,115),(16,116),(17,108),(18,102),(18,103),(19,98),(20,92),(20,93),(21,88),(22,84),(23,80),(24,77),(24,78),(25,74),(26,71),(26,72),(27,68),(28,66),(28,67),(29,64),(30,61),(30,62),(31,60),(32,58),(32,59),(33,56),(34,54),(34,55),(35,54),(36,51),(36,52),(37,50),(38,49),(38,50),(39,48),(40,46),(40,47),(41,46),(42,44),(42,45),(43,44)} : Finset (ℕ × ℕ)),
    let x:=p.1
    let y:=p.2
    let q:=1826/x
    2≤x ∧ x<44 ∧ ((x%2=0 ∧ y=q+1) ∨ (¬ x ∣ 1826 ∧ y=q+1+(if x%2=0 then 1 else (q+1)%2))) ∧
    let a:=44+x
    let b:=44+y
    let c:=b+(a-3)
    let r:=c*22+(x*y-1826)/2
    (a,b,c,r) ∈ [
  (46,958,1001,22023),
  (47,654,698,15358),
  (48,501,546,12013),
  (48,502,547,12037),
  (49,410,456,10034),
  (50,349,396,8714),
  (50,350,397,8739)] ∨ (a,b,c,r) ∈ [
  (51,306,354,7792),
  (52,273,322,7087),
  (52,274,323,7113),
  (53,248,298,6561),
  (54,227,278,6118),
  (54,228,279,6145),
  (56,197,250,5505),
  (56,198,251,5533),
  (57,186,240,5290),
  (58,175,230,5064),
  (58,176,231,5093),
  (59,166,222,4886),
  (60,159,216,4759),
  (60,160,217,4789),
  (61,152,210,4625),
  (62,146,205,4515),
  (62,147,206,4546),
  (63,142,202,4462),
  (64,136,197,4341),
  (64,137,198,4373),
  (65,132,194,4279),
  (66,128,191,4213),
  (67,124,188,4143),
  (68,121,186,4103),
  (68,122,187,4137),
  (69,118,184,4060),
  (70,115,182,4014),
  (70,116,183,4049),
  (71,112,180,3965),
  (72,110,179,3949),
  (72,111,180,3985),
  (73,108,178,3931),
  (74,105,176,3874),
  (74,106,177,3911),
  (75,104,176,3889),
  (76,102,175,3865),
  (76,103,176,3903),
  (77,100,174,3839),
  (78,98,173,3811),
  (78,99,174,3850),
  (79,98,174,3860),
  (80,95,172,3789),
  (80,96,173,3829),
  (81,94,172,3796),
  (82,93,172,3802),
  (82,94,173,3843),
  (83,92,172,3807),
  (84,90,171,3769),
  (84,91,172,3811),
  (85,90,172,3814),
  (86,88,171,3773),
  (86,89,172,3816),
  (87,88,172,3817)] := by decide +kernel

/-- A cardinality certificate for any even deficit and proposed set of starts. -/
def H1 : Prop :=
  ∀ d : ℕ, 4≤d → d%2=0 → ∀ L : Finset (ℕ × ℕ),
    (∀ p ∈ L,
      let x:=p.1
      let y:=p.2
      let v:=4*d*d-5*d
      let q:=v/x
      2≤x ∧ x<2*d ∧ ((x%2=0 ∧ y=q+1) ∨ (¬ x ∣ v ∧ y=q+1+(if x%2=0 then 1 else (q+1)%2)))) →
    2*L.card+(Nat.divisors (4*d*d-5*d)).card=6*d-4 →
    ((∀ p ∈ L,
      let a:=2*d+p.1
      let b:=2*d+p.2
      let c:=b+(a-3)
      let r:=c*d+(p.1*p.2-(4*d*d-5*d))/2
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) ↔
    ∀ a b : ℕ, 4≤a → a≤b →
      let c:=b+(a-3)
      let r:=a*b*c ⌈/⌉ (a+b+c-2)
      a*b-2*r=d →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k)))

/-- The first seven starts, including both with unit surplus. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (46,958,1001,22023),
  (47,654,698,15358),
  (48,501,546,12013),
  (48,502,547,12037),
  (49,410,456,10034),
  (50,349,396,8714),
  (50,350,397,8739)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The other fifty-three starts. -/
def H3 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (51,306,354,7792),
  (52,273,322,7087),
  (52,274,323,7113),
  (53,248,298,6561),
  (54,227,278,6118),
  (54,228,279,6145),
  (56,197,250,5505),
  (56,198,251,5533),
  (57,186,240,5290),
  (58,175,230,5064),
  (58,176,231,5093),
  (59,166,222,4886),
  (60,159,216,4759),
  (60,160,217,4789),
  (61,152,210,4625),
  (62,146,205,4515),
  (62,147,206,4546),
  (63,142,202,4462),
  (64,136,197,4341),
  (64,137,198,4373),
  (65,132,194,4279),
  (66,128,191,4213),
  (67,124,188,4143),
  (68,121,186,4103),
  (68,122,187,4137),
  (69,118,184,4060),
  (70,115,182,4014),
  (70,116,183,4049),
  (71,112,180,3965),
  (72,110,179,3949),
  (72,111,180,3985),
  (73,108,178,3931),
  (74,105,176,3874),
  (74,106,177,3911),
  (75,104,176,3889),
  (76,102,175,3865),
  (76,103,176,3903),
  (77,100,174,3839),
  (78,98,173,3811),
  (78,99,174,3850),
  (79,98,174,3860),
  (80,95,172,3789),
  (80,96,173,3829),
  (81,94,172,3796),
  (82,93,172,3802),
  (82,94,173,3843),
  (83,92,172,3807),
  (84,90,171,3769),
  (84,91,172,3811),
  (85,90,172,3814),
  (86,88,171,3773),
  (86,89,172,3816),
  (87,88,172,3817)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The original grid problem away from the completed level. -/
def H4 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c < (a - 1) * (b - 1) →
    (b = c → 6 ≤ a) →
    ¬(a = 3 ∧ c = b + 1) →
    ¬(a = 4 ∧ c = b + 1) →
    (∀ h k : ℕ, 2 ≤ h → h ≤ k → (a, b, c) ≠ (2 * h, 2 * k, 2 * k + 2 * h - 2)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    (c=b+(a-3) → a*b-2*r ≠ 22) →
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1.H2 := by
  intro transfer one two rest a b c ha ab bc strict square three four evenCase r D
  by_cases active : c=b+(a-3) ∧ a*b-2*r=22
  · have first : 4≤a := by
      by_contra! tiny
      have high := square (by omega)
      omega
    apply CriticalReduction.bounded_of_witness
    obtain ⟨eq,level⟩ := active
    subst c
    have entries : ∀ p ∈ ({(2,914),(3,610),(4,457),(4,458),(5,366),(6,305),(6,306),(7,262),(8,229),(8,230),(9,204),(10,183),(10,184),(12,153),(12,154),(13,142),(14,131),(14,132),(15,122),(16,115),(16,116),(17,108),(18,102),(18,103),(19,98),(20,92),(20,93),(21,88),(22,84),(23,80),(24,77),(24,78),(25,74),(26,71),(26,72),(27,68),(28,66),(28,67),(29,64),(30,61),(30,62),(31,60),(32,58),(32,59),(33,56),(34,54),(34,55),(35,54),(36,51),(36,52),(37,50),(38,49),(38,50),(39,48),(40,46),(40,47),(41,46),(42,44),(42,45),(43,44)} : Finset (ℕ × ℕ)),
        let x:=p.1
        let y:=p.2
        let q:=1826/x
        2≤x ∧ x<44 ∧ ((x%2=0 ∧ y=q+1) ∨ (¬ x ∣ 1826 ∧ y=q+1+(if x%2=0 then 1 else (q+1)%2))) := by
      intro p hp
      obtain ⟨lo,hi,kind,_⟩ := census p hp
      exact ⟨lo,hi,kind⟩
    refine (transfer 22 (by decide) (by decide) _ entries size).mp ?_ a b first ab level
    intro p hp
    exact (census p hp).2.2.2.elim (one _ _ _ _) (two _ _ _ _)
  exact rest a b c ha ab bc strict square three four evenCase (fun eq level => active ⟨eq,level⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1_H2_R1
