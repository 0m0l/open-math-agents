import OMAReductions.R_Erdos945_erdos_945_variants_constant_R2_H2_R1

/-!
# Primitive radical ranges at exponent four thirds

The prime factors shared by the scaling factor and a primitive triple
give an exact radical identity. This lets us reduce the gcd-weighted
inequality to primitive ordered triples. Two elementary exponent
trade-offs cover additional regions with constants four and two.
The three remaining cases are disjoint.

Credit: @pRizz.
-/

/- Exact radical scaling for primitive additive triples. -/

open Finset UniqueFactorizationMonoid

namespace AbcFourThirds

private theorem rad_gcd_mul (g x : ℕ) (hg : 0<g) (hx : 0<x) :
    radical (g*x)*radical (g.gcd x) = radical g*radical x := by
  simp only [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_mul hg.ne' hx.ne',
    Nat.primeFactors_gcd hg.ne' hx.ne']
  exact Finset.prod_union_inter

theorem radical_scale_identity {g a b : ℕ} (hg : 0<g) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) :
    (radical (g*a)*radical (g*b)*radical (g*(a+b))) *
      radical (g.gcd (a*b*(a+b))) =
    (radical g)^3 * (radical a*radical b*radical (a+b)) := by
  classical
  let U := (g.gcd a).primeFactors
  let V := (g.gcd b).primeFactors
  let W := (g.gcd (a+b)).primeFactors
  have hsum : 0 < a+b := by omega
  have hac : a.Coprime (a+b) := Nat.coprime_self_add_right.mpr hc
  have hbc : b.Coprime (a+b) := Nat.coprime_add_self_right.mpr hc.symm
  have hu : U ⊆ a.primeFactors := by
    dsimp [U]
    rw [Nat.primeFactors_gcd hg.ne' ha.ne']
    exact inter_subset_right
  have hv : V ⊆ b.primeFactors := by
    dsimp [V]
    rw [Nat.primeFactors_gcd hg.ne' hb.ne']
    exact inter_subset_right
  have hw : W ⊆ (a+b).primeFactors := by
    dsimp [W]
    rw [Nat.primeFactors_gcd hg.ne' hsum.ne']
    exact inter_subset_right
  have huv : Disjoint U V := hc.disjoint_primeFactors.mono hu hv
  have huw : Disjoint U W := hac.disjoint_primeFactors.mono hu hw
  have hvw : Disjoint V W := hbc.disjoint_primeFactors.mono hv hw
  have hunion : (g.gcd (a*b*(a+b))).primeFactors = U ∪ V ∪ W := by
    dsimp [U,V,W]
    rw [Nat.primeFactors_gcd hg.ne' (by positivity),
      Nat.primeFactors_mul (by positivity) hsum.ne',
      Nat.primeFactors_mul ha.ne' hb.ne',
      Nat.primeFactors_gcd hg.ne' ha.ne',Nat.primeFactors_gcd hg.ne' hb.ne',
      Nat.primeFactors_gcd hg.ne' hsum.ne']
    ext p
    simp only [mem_inter,mem_union]
    tauto
  have hprod : radical (g.gcd (a*b*(a+b))) =
      radical (g.gcd a)*radical (g.gcd b)*radical (g.gcd (a+b)) := by
    simp only [Nat.radical_eq_prod_primeFactors,hunion]
    rw [Finset.prod_union (disjoint_union_left.mpr ⟨huw,hvw⟩),Finset.prod_union huv]
  rw [hprod]
  calc
    _ = (radical (g*a)*radical (g.gcd a)) *
        (radical (g*b)*radical (g.gcd b)) *
        (radical (g*(a+b))*radical (g.gcd (a+b))) := by ring
    _ = _ := by rw [rad_gcd_mul g a hg ha,rad_gcd_mul g b hg hb,rad_gcd_mul g (a+b) hg hsum]; ring

theorem radical_scale_lower {g a b : ℕ} (hg : 0<g) (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime b) :
    (radical g)^2*(radical a*radical b*radical (a+b)) ≤
      radical (g*a)*radical (g*b)*radical (g*(a+b)) := by
  have hd : radical (g.gcd (a*b*(a+b))) ≤ radical g :=
    Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical (Nat.gcd_dvd_left _ _) hg.ne')
  apply Nat.le_of_mul_le_mul_right _ (Nat.radical_pos g)
  calc
    _ = (radical g)^3*(radical a*radical b*radical (a+b)) := by ring
    _ = _ := (radical_scale_identity hg ha hb hc).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hd

theorem from_coprime (C : ℕ)
    (h : ∀ a b : ℕ, 0<a → 0<b → a.Coprime b →
      (a+b)^3 ≤ C*(radical a*radical b*radical (a+b))^4)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    (a+b)^3 * (radical (a.gcd b))^8 ≤
      C*(a.gcd b)^3*(radical a*radical b*radical (a+b))^4 := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨d,u,v,_,hc,hA,hB⟩ := Nat.exists_coprime' hg
  have hgd : g = d := by
    dsimp only [g]
    rw [hA,hB,Nat.gcd_mul_right,show u.gcd v = 1 from hc,one_mul]
  have heu : a = g*u := hA.trans (by rw [hgd,mul_comm])
  have hev : b = g*v := hB.trans (by rw [hgd,mul_comm])
  have hu : 0<u := by
    by_contra! hu
    have hu0 : u=0 := by omega
    rw [hu0,mul_zero] at heu
    omega
  have hv : 0<v := by
    by_contra! hv
    have hv0 : v=0 := by omega
    rw [hv0,mul_zero] at hev
    omega
  change (a+b)^3*radical g^8 ≤ C*g^3*(radical a*radical b*radical (a+b))^4
  rw [heu,hev,← Nat.mul_add]
  calc
    _ = g^3*radical g^8*(u+v)^3 := by ring
    _ ≤ g^3*radical g^8*(C*(radical u*radical v*radical (u+v))^4) :=
      Nat.mul_le_mul_left _ (h u v hu hv hc)
    _ = C*g^3*(radical g^2*(radical u*radical v*radical (u+v)))^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (radical_scale_lower hg hu hv hc) _)

end AbcFourThirds

open UniqueFactorizationMonoid

namespace AbcFourThirds

theorem region_two_four {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ radical b ^ 2) (hc : a + b ≤ radical (a + b) ^ 4) :
    (a + b) ^ 3 ≤ 4 * (radical a * radical b * radical (a + b)) ^ 4 := by
  have hsum : (a + b) ^ 2 ≤ (2 * b) ^ 2 :=
    Nat.pow_le_pow_left (by omega) _
  have hb2 : b ^ 2 ≤ radical b ^ 4 := calc
    _ ≤ (radical b ^ 2) ^ 2 := Nat.pow_le_pow_left hb _
    _ = _ := by ring
  have ha : 1 ≤ radical a := Nat.radical_pos _
  calc
    _ = (a + b) ^ 2 * (a + b) := by ring
    _ ≤ (2 * b) ^ 2 * radical (a + b) ^ 4 := Nat.mul_le_mul hsum hc
    _ = 4 * (b ^ 2 * radical (a + b) ^ 4) := by ring
    _ ≤ 4 * (radical b ^ 4 * radical (a + b) ^ 4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb2)
    _ = 4 * (1 * radical b * radical (a + b)) ^ 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)) _)

theorem region_four_two {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ radical b ^ 4) (hc : a + b ≤ radical (a + b) ^ 2) :
    (a + b) ^ 3 ≤ 2 * (radical a * radical b * radical (a + b)) ^ 4 := by
  have hsum : a + b ≤ 2 * radical b ^ 4 :=
    (show a + b ≤ 2 * b by omega).trans (Nat.mul_le_mul_left _ hb)
  have hc2 : (a + b) ^ 2 ≤ radical (a + b) ^ 4 := calc
    _ ≤ (radical (a + b) ^ 2) ^ 2 := Nat.pow_le_pow_left hc _
    _ = _ := by ring
  have ha : 1 ≤ radical a := Nat.radical_pos _
  calc
    _ = (a + b) * (a + b) ^ 2 := by ring
    _ ≤ (2 * radical b ^ 4) * radical (a + b) ^ 4 := Nat.mul_le_mul hsum hc2
    _ = 2 * (1 * radical b * radical (a + b)) ^ 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)) _)

end AbcFourThirds

open UniqueFactorizationMonoid

namespace OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1_H1_R1

/-- Primitive triples for which the sum exceeds the fourth power of its radical. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b → a.Coprime b →
    radical (a + b) ^ 4 < a + b →
    (a + b) ^ 3 ≤ C * (radical a * radical b * radical (a + b)) ^ 4

/-- Primitive triples with intermediate sum and larger summand above its radical square. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b → a.Coprime b →
    radical (a + b) ^ 2 < a + b → a + b ≤ radical (a + b) ^ 4 →
    radical b ^ 2 < b →
    (a + b) ^ 3 ≤ C * (radical a * radical b * radical (a + b)) ^ 4

/-- Primitive triples with sum below its radical square and larger summand above its radical fourth power. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b → a.Coprime b →
    a + b ≤ radical (a + b) ^ 2 → radical b ^ 4 < b →
    (a + b) ^ 3 ≤ C * (radical a * radical b * radical (a + b)) ^ 4

theorem main : H1 → H2 → H3 → OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1.H1 := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩ ⟨C3, h3⟩
  let C := C1 + C2 + C3 + 4
  have hC1 : C1 ≤ C := by dsimp [C]; omega
  have hC2 : C2 ≤ C := by dsimp [C]; omega
  have hC3 : C3 ≤ C := by dsimp [C]; omega
  have hC4 : 4 ≤ C := by dsimp [C]; omega
  have hCtwo : 2 ≤ C := by omega
  have ordered (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (hg : a.Coprime b) :
      (a + b) ^ 3 ≤ C * (radical a * radical b * radical (a + b)) ^ 4 := by
    by_cases hs4 : a + b ≤ radical (a + b) ^ 4
    · by_cases hs2 : a + b ≤ radical (a + b) ^ 2
      · by_cases hb4 : b ≤ radical b ^ 4
        · exact (AbcFourThirds.region_four_two hab hb4 hs2).trans (Nat.mul_le_mul_right _ hCtwo)
        · exact (h3 a b ha hb hab hg hs2 (Nat.lt_of_not_ge hb4)).trans
            (Nat.mul_le_mul_right _ hC3)
      · by_cases hb2 : b ≤ radical b ^ 2
        · exact (AbcFourThirds.region_two_four hab hb2 hs4).trans (Nat.mul_le_mul_right _ hC4)
        · exact (h2 a b ha hb hab hg (Nat.lt_of_not_ge hs2) hs4 (Nat.lt_of_not_ge hb2)).trans
            (Nat.mul_le_mul_right _ hC2)
    · exact (h1 a b ha hb hab hg (Nat.lt_of_not_ge hs4)).trans (Nat.mul_le_mul_right _ hC1)
  have primitive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hg : a.Coprime b) :
      (a + b) ^ 3 ≤ C * (radical a * radical b * radical (a + b)) ^ 4 := by
    rcases le_total a b with hab | hba
    · exact ordered a b ha hb hab hg
    · simpa only [Nat.add_comm, Nat.mul_comm (radical b) (radical a)] using
        ordered b a hb ha hba hg.symm
  refine ⟨C, ?_⟩
  intro a b ha hb
  exact (Nat.le_mul_of_pos_right _ (pow_pos (Nat.radical_pos _) _)).trans
    (AbcFourThirds.from_coprime C primitive a b ha hb)

end OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1_H1_R1
