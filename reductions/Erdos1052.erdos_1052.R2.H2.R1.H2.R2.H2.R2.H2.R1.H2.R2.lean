import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1

/-! Reduction of the mixed-shift bound to two cases of the prime expansion. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1
  (prime_factor_two_pow_add_one_order product_prime_factorization)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1.Sparse
  (S_mem S_sq facts two_mul_le exists_prime_mod3 not_dvd_fourth_5)

private theorem clear_pair {L R u v X p : ℕ} (hLR : L < R)
    (huv : u*v = L*R) (hu : (R-L)*X = u+L) (hv : (R-L)*p = v+L) :
    L*(1+X)*(1+p) = R*X*p := by
  let D := R-L
  change D*X = u+L at hu
  change D*p = v+L at hv
  have hD : 0 < D := by dsimp [D]; omega
  have hsum : D+L = R := by dsimp [D]; omega
  have hcross : D*(D*X*p) + L*L = D*(L+L*X+L*p) + L*L := by
    calc
      D*(D*X*p) + L*L = (u+L)*(v+L) + L*L := by
        rw [← hu, ← hv]
        ring
      _ = u*v + L*(u+L) + L*(v+L) := by ring
      _ = L*(D+L) + L*(D*X) + L*(D*p) := by rw [huv, hsum, hu, hv]
      _ = D*(L+L*X+L*p) + L*L := by ring
  have hb : D*X*p = L+L*X+L*p :=
    mul_left_cancel₀ hD.ne' (Nat.add_right_cancel hcross)
  calc
    L*(1+X)*(1+p) = D*X*p + L*X*p := by rw [hb]; ring
    _ = R*X*p := by rw [← hsum]; ring

private theorem five_support {e q : ℕ} (hq : q.Prime) (hd : q ∣ 5^e) :
    q ∈ ({5} : Finset ℕ) :=
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      (hq.dvd_of_dvd_pow hd))

private theorem in_balance {a e : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) =
      (2^(a+1)*5^e)*(∏ q ∈ S, q))
    {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5)
    (hd : q ∣ (2^a+1)*(5^e+1)*(∏ r ∈ S, (r+1))) : q ∈ S :=
  S_mem (N := ({5} : Finset ℕ))
    (fun r hr => ⟨(hs r hr).1, (hs r hr).2.1⟩)
    (fun _ hp hd' => five_support hp hd') E hq h2 (by simpa using h5) hd

private theorem balance_source {a e : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) =
      (2^(a+1)*5^e)*(∏ q ∈ S, q))
    {q : ℕ} (hq : q ∈ S) :
    q ∣ (2^a+1)*(5^e+1) ∨ ∃ r ∈ S, 2*q ≤ r+1 ∧ q ∣ r+1 := by
  have hd : q ∣ (2^(a+1)*5^e)*(∏ r ∈ S, r) :=
    (Finset.dvd_prod_of_mem (fun r : ℕ => r) hq).mul_left _
  rw [← E] at hd
  obtain ⟨hqp, hq2, _⟩ := hs q hq
  rcases (Nat.Prime.dvd_mul hqp).mp hd with h | h
  · exact Or.inl h
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h
    exact Or.inr ⟨r, hr, two_mul_le hqp hq2 (hs r hr).1 (hs r hr).2.1 hqr, hqr⟩

private theorem least_closed {a e : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) =
      (2^(a+1)*5^e)*(∏ q ∈ S, q)) (q : ℕ) :
    q ∈ S ↔ ∀ U : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 →
        (r ∣ (2^a+1)*(5^e+1) ∨ ∃ t ∈ U, r ∣ t+1) → r ∈ U) → q ∈ U := by
  classical
  constructor
  · intro hq U hU
    by_contra hnot
    let V := S.filter (fun t => t ∉ U)
    have hv : V.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hnot⟩⟩
    let s := V.max' hv
    have hvs : s ∈ S.filter (fun t => t ∉ U) := Finset.max'_mem V hv
    obtain ⟨hsS, hsU⟩ := Finset.mem_filter.mp hvs
    obtain ⟨hsp, hs2, hs5⟩ := hs s hsS
    refine hsU (hU s hsp hs2 hs5 ?_)
    rcases balance_source hs E hsS with h | ⟨r, hr, hsr, hd⟩
    · exact Or.inl h
    · right
      refine ⟨r, ?_, hd⟩
      by_contra hrU
      have hrV : r ∈ V := Finset.mem_filter.mpr ⟨hr, hrU⟩
      have hrle : r ≤ s := Finset.le_max' V r hrV
      have hsge := hsp.two_le
      omega
  · intro h
    apply h S
    intro r hr h2 h5 hd
    apply in_balance hs E hr h2 h5
    rcases hd with hd | ⟨t, ht, hd⟩
    · exact hd.mul_right _
    · exact (hd.trans (Finset.dvd_prod_of_mem (fun t => t+1) ht)).mul_left _

private theorem ancestor_of_large_prime {a e p : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) =
      (2^(a+1)*5^e)*(∏ q ∈ S, q))
    (hp : p ∈ S) (hbig : 5^e+1 < p) :
    ∃ r ∈ S, r ∣ 2^a+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y ∣ x+1) r p := by
  classical
  let good : ℕ → Prop := fun q => ∃ r ∈ S, r ∣ 2^a+1 ∧
    Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y ∣ x+1) r q
  let U := S.filter (fun q => q ≤ 5^e+1 ∨ good q)
  have closed : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
      (q ∣ (2^a+1)*(5^e+1) ∨ ∃ t ∈ U, q ∣ t+1) → q ∈ U := by
    intro q hq hq2 hq5 hd
    have hqS : q ∈ S := by
      apply in_balance hs E hq hq2 hq5
      rcases hd with hd | ⟨t, ht, hqt⟩
      · exact hd.mul_right _
      · have htS := (Finset.mem_filter.mp ht).1
        exact (hqt.trans (Finset.dvd_prod_of_mem (fun t => t+1) htS)).mul_left _
    refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
    rcases hd with hd | ⟨t, ht, hqt⟩
    · rcases (Nat.Prime.dvd_mul hq).mp hd with hd | hd
      · exact Or.inr ⟨q, hqS, hd, Relation.ReflTransGen.refl⟩
      · exact Or.inl (Nat.le_of_dvd (by positivity) hd)
    · obtain ⟨htS, htcase⟩ := Finset.mem_filter.mp ht
      rcases htcase with hsmall | ⟨r, hr, hrd, hpath⟩
      · left
        have hstep := two_mul_le hq hq2 (hs t htS).1 (hs t htS).2.1 hqt
        have hqge := hq.two_le
        omega
      · exact Or.inr ⟨r, hr, hrd, Relation.ReflTransGen.tail hpath ⟨hqS, hqt⟩⟩
  have hpU := (least_closed hs E p).mp hp U closed
  exact (Finset.mem_filter.mp hpU).2.resolve_left (not_le_of_gt hbig)

private theorem divisor_residue {a e : ℕ} {S : Finset ℕ}
    (he : 2 ≤ e) (hoe : Odd e)
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (hc : ∀ q ∈ S, q % 3 ≠ 2)
    (E : (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) =
      (2^(a+1)*5^e)*(∏ q ∈ S, q)) :
    ∀ d : ℕ, d ∣ e → d % 6 = 1 := by
  intro d hd
  obtain ⟨b, hb⟩ := hd
  have hno : ¬ 2 ∣ e := Nat.not_even_iff_odd.mpr hoe ∘ even_iff_two_dvd.mpr
  have hdo : Odd d := Nat.not_even_iff_odd.mp
    (fun h => hno ((even_iff_two_dvd.mp h).trans ⟨b, hb⟩))
  have hbo : Odd b := by
    apply Nat.not_even_iff_odd.mp
    intro h
    apply hno
    rw [hb]
    exact (even_iff_two_dvd.mp h).mul_left d
  have hseed : 5^d+1 ∣ 5^e+1 := by
    rw [hb, pow_mul]
    simpa only [one_pow] using hbo.nat_add_dvd_pow_add_pow (5^d) 1
  have hpow : (5 : ℕ)^(6*(d/6)) ≡ 1 [MOD 36] := by
    simpa only [pow_mul, one_pow] using
      ((show (5 : ℕ)^6 ≡ 1 [MOD 36] by decide).pow (d/6))
  have hmod := (hpow.mul (Nat.ModEq.refl ((5 : ℕ)^(d%6)))).add (Nat.ModEq.refl 1)
  rw [one_mul, ← pow_add, show 6*(d/6)+d%6 = d by omega] at hmod
  change (5^d+1)%36 = (5^(d%6)+1)%36 at hmod
  have hpar := Nat.odd_iff.mp hdo
  have hcases : d%6 = 1 ∨ d%6 = 3 ∨ d%6 = 5 := by omega
  rcases hcases with h | h | h
  · exact h
  · exfalso
    rw [h] at hmod
    norm_num at hmod
    have h9 : 3*3 ∣ 5^d+1 := by
      change 9 ∣ 5^d+1
      omega
    exact S_sq (N := ({5} : Finset ℕ))
      (fun r hr => ⟨(hs r hr).1, (hs r hr).2.1⟩)
      (fun _ hp hd' => five_support hp hd') E
      Nat.prime_three (by decide) (by decide)
      (((h9.trans hseed).mul_left (2^a+1)).mul_right _)
  · exfalso
    rw [h] at hmod
    norm_num at hmod
    let c := (5^d+1)/6
    have hform : c = 6*((5^d+1)/36)+5 := by dsimp [c]; omega
    have hcd : c ∣ 5^d+1 := ⟨6, by rw [hform]; omega⟩
    obtain ⟨q, hp, hqc, hq3⟩ := exists_prime_mod3 c (by omega)
    have hq2 : q ≠ 2 := by
      intro hq
      have htwo : 2 ∣ c := hq ▸ hqc
      omega
    have hqd := hqc.trans (hcd.trans hseed)
    have hq5 : q ≠ 5 := by
      intro hq
      have hfive : 5 ∣ 5^e+1 := hq ▸ hqd
      have hone : 5 ∣ 1 :=
        (Nat.dvd_add_right (dvd_pow_self 5 (by omega : e ≠ 0))).mp hfive
      omega
    exact hc q (in_balance hs E hp hq2 hq5
      ((hqd.mul_left (2^a+1)).mul_right _)) hq3

private theorem five_budget {a e j : ℕ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (E : (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) =
      (2^(a+1)*5^e)*(∏ q ∈ S, q))
    (hroot : 5 ∣ 2^a+1) (hshift : 5^j ∣ ∏ q ∈ S, (q+1)) :
    j < e := by
  have hd : 5^(j+1) ∣ (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) := by
    rw [pow_succ]
    refine (mul_dvd_mul hshift hroot).trans ⟨5^e+1, ?_⟩
    ring
  rw [E] at hd
  have hprod : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (hs q hq).1.ne_zero)
  have hcore : (2^(a+1)*5^e : ℕ) ≠ 0 := by positivity
  have h5 : Nat.Prime 5 := by decide
  have h5out : 5 ∉ S := fun h => (hs 5 h).2.2 rfl
  have hv := ((Nat.factorization_le_iff_dvd
    (pow_ne_zero (j+1) (by decide : (5 : ℕ) ≠ 0)) (mul_ne_zero hcore hprod)).mpr hd) 5
  rw [Nat.factorization_mul hcore hprod, Finsupp.add_apply,
    Nat.factorization_mul (by positivity : (2 : ℕ)^(a+1) ≠ 0)
      (by positivity : (5 : ℕ)^e ≠ 0), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    product_prime_factorization (fun q hq => (hs q hq).1) 5, if_neg h5out] at hv
  have hj : j+1 ≤ e := by
    simpa [Nat.Prime.factorization_pow h5, Finsupp.single_apply] using hv
  omega

private theorem exponent_lt_power (k : ℕ) : k < 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    have hpos : 0 < (2 : ℕ)^k := by positivity
    omega

/-- The odd part of the shift is a positive power of five. -/
def H1 : Prop :=
  ∀ e : ℕ, 2 ≤ e → Odd e → ∃ K : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ), (∀ d : ℕ, d ∣ e → d % 6 = 1) →
    5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
    (∀ q : ℕ, q ∈ S ↔ ∀ U : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 →
        (r ∣ (2^a+1)*(5^e+1) ∨ ∃ t ∈ U, r ∣ t+1) → r ∈ U) → q ∈ U) →
    4 ≤ S.card → 3 ∈ S → (∀ q ∈ S, q % 3 ≠ 2) →
    (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) = (2^(a+1)*5^e)*(∏ q ∈ S, q) →
    ∀ p k j : ℕ, p ∈ S → 5^e+1 < p → p % 12 = 7 →
      (∃! r : ℕ, r ∈ S ∧ 2*p ≤ r+1 ∧ p ∣ r+1) →
      (∃ r ∈ S, r ∣ 2^a+1 ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y ∣ x+1) r p) →
      0 < j → j < e → Odd (k+j) → 1+p = 2^k*5^j → k ≤ K

/-- The shift has a prime divisor from the expansion. -/
def H2 : Prop :=
  ∀ e : ℕ, 2 ≤ e → Odd e → ∃ K : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ), (∀ d : ℕ, d ∣ e → d % 6 = 1) →
    5 ≤ a → a % 4 = 2 → ¬ 5 ∣ a →
    (∀ q : ℕ, q ∈ S ↔ ∀ U : Finset ℕ,
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 →
        (r ∣ (2^a+1)*(5^e+1) ∨ ∃ t ∈ U, r ∣ t+1) → r ∈ U) → q ∈ U) →
    4 ≤ S.card → 3 ∈ S → (∀ q ∈ S, q % 3 ≠ 2) →
    (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) = (2^(a+1)*5^e)*(∏ q ∈ S, q) →
    ∀ p k : ℕ, p ∈ S → 5^e+1 < p → p % 12 = 7 →
      (∃! r : ℕ, r ∈ S ∧ 2*p ≤ r+1 ∧ p ∣ r+1) →
      (∃ r ∈ S, r ∣ 2^a+1 ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y ∣ x+1) r p) →
      (∃ q ∈ S, q ∣ p+1) → 2^k ∣ p+1 → k ≤ K

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 e he hoe
  obtain ⟨K₁, hK₁⟩ := h1 e he hoe
  obtain ⟨K₂, hK₂⟩ := h2 e he hoe
  refine ⟨max (5^e+1) (max K₁ K₂), ?_⟩
  intro T u v k m
  let L := (1+5^e)*∏ t ∈ T, (1+t)
  let R := 2*5^e*∏ t ∈ T, t
  let D := R-L
  let X := (u+L)/D
  let p := (v+L)/D
  let a := Nat.log2 X
  let S := insert p T
  change (L < R ∧ u*v = L*R ∧ D ∣ u+L ∧ D ∣ v+L ∧
    X = 2^a ∧ 5 ≤ a ∧ Even a ∧ 5 ∣ 1+X ∧ p ∉ T ∧ p % 12 = 7 ∧
    4 ≤ S.card ∧ S ⊆ Finset.Icc 3 ((1+X)*(1+5^e)) ∧ 3 ∈ S ∧
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ X*5^e) ∧ (∀ t ∈ S, t % 3 ≠ 2)) →
    1+p = 2^k*m → Odd m → 1 < m → k ≤ max (5^e+1) (max K₁ K₂)
  rintro ⟨hLR, huv, hu, hv, hX, ha, hae, hfive, hpT, hp12, hcard, _, h3,
    hs₀, hc⟩ hshift hmo hm
  by_cases hsmall : p ≤ 5^e+1
  · have hpow : 2^k ≤ 1+p := by
      rw [hshift]
      simpa only [mul_one] using Nat.mul_le_mul_left (2^k) (show 1 ≤ m by omega)
    have hkp : k ≤ p := by
      have := exponent_lt_power k
      omega
    exact hkp.trans (hsmall.trans (le_max_left _ _))
  have hpbig : 5^e+1 < p := by omega
  have hbal : L*(1+X)*(1+p) = R*X*p :=
    clear_pair hLR huv (Nat.mul_div_cancel' hu) (Nat.mul_div_cancel' hv)
  have hprod₁ : (∏ q ∈ S, (q+1)) = (p+1)*(∏ q ∈ T, (q+1)) :=
    Finset.prod_insert hpT
  have hprod₂ : (∏ q ∈ S, q) = p*(∏ q ∈ T, q) := Finset.prod_insert hpT
  have hcomm : (∏ q ∈ T, (1+q)) = ∏ q ∈ T, (q+1) :=
    Finset.prod_congr rfl (fun q _ => Nat.add_comm 1 q)
  have E : (2^a+1)*(5^e+1)*(∏ q ∈ S, (q+1)) =
      (2^(a+1)*5^e)*(∏ q ∈ S, q) := by
    rw [hprod₁, hprod₂, pow_succ]
    rw [hX] at hbal
    dsimp only [L, R] at hbal
    rw [hcomm] at hbal
    linear_combination hbal
  have hs : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 := by
    intro q hq
    refine ⟨(hs₀ q hq).1, ?_, ?_⟩
    · intro hq2
      apply (hs₀ q hq).2
      rw [hq2, hX]
      exact (dvd_pow_self 2 (by omega : a ≠ 0)).mul_right _
    · intro hq5
      apply (hs₀ q hq).2
      rw [hq5]
      exact (dvd_pow_self 5 (by omega : e ≠ 0)).mul_left _
  have hpS : p ∈ S := Finset.mem_insert_self p T
  obtain ⟨hpp, hp2, hp5⟩ := hs p hpS
  have h5root : 5 ∣ 2^a+1 := by
    simpa only [hX, Nat.add_comm 1 (2^a)] using hfive
  have ha₂ : 2 ∣ a := even_iff_two_dvd.mp hae
  have ha₄ : a % 4 = 2 := by
    by_contra h
    obtain ⟨b, hb⟩ : ∃ b : ℕ, a = b*4 := ⟨a/4, by omega⟩
    have hd := h5root
    rw [hb, pow_mul] at hd
    exact not_dvd_fourth_5 _ hd
  have ha₅ : ¬ 5 ∣ a := by
    intro h
    have h10 : 10 ∣ a :=
      (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd ha₂ h
    obtain ⟨b, hb⟩ := h10
    have hbo : Odd b := Nat.odd_iff.mpr (by omega)
    have hd := hbo.nat_add_dvd_pow_add_pow ((2 : ℕ)^10) 1
    rw [one_pow, ← pow_mul, ← hb] at hd
    have h41 := (by decide : 41 ∣ 2^10+1).trans hd
    exact hc 41 (in_balance hs E (by decide) (by decide) (by decide)
      ((h41.mul_right _).mul_right _)) (by decide)
  have hnotroot : ¬ p ∣ (2^a+1)*(5^e+1) := by
    intro hd
    rcases (Nat.Prime.dvd_mul hpp).mp hd with hd | hd
    · have hfour : 4 ∣ p-1 := by
        simpa using prime_factor_two_pow_add_one_order (r := 1)
          hpp hp2 (by simpa using ha₂) hd
      omega
    · exact (not_le_of_gt hpbig) (Nat.le_of_dvd (by positivity) hd)
  have hparent : ∃! r : ℕ, r ∈ S ∧ 2*p ≤ r+1 ∧ p ∣ r+1 := by
    rcases balance_source hs E hpS with h | ⟨r, hr, hpr, hd⟩
    · exact (hnotroot h).elim
    · have huniq := (facts (N := ({5} : Finset ℕ))
        (fun t ht => ⟨(hs t ht).1, (hs t ht).2.1⟩)
        (fun _ hq hd' => five_support hq hd') E).2.2.1
      refine ⟨r, ⟨hr, hpr, hd⟩, ?_⟩
      intro t ht
      exact huniq p hpp hp2 (by simpa using hp5) t ht.1 r hr ht.2.2 hd
  have hclosed := least_closed hs E
  have hancestor := ancestor_of_large_prime hs E hpS hpbig
  have hdres := divisor_residue he hoe hs hc E
  have hmd : m ∣ p+1 := ⟨2^k, calc
    p+1 = 1+p := Nat.add_comm _ _
    _ = 2^k*m := hshift
    _ = m*2^k := Nat.mul_comm _ _⟩
  let j := m.factorization 5
  let b := m / 5^j
  have hmul : 5^j*b = m := Nat.ordProj_mul_ordCompl_eq_self m 5
  by_cases hb : b = 1
  · have hm₅ : m = 5^j := by simpa only [hb, mul_one] using hmul.symm
    have hj : 0 < j := by
      by_contra hn
      have hj₀ : j = 0 := by omega
      rw [hj₀, pow_zero] at hm₅
      omega
    have hjd : 5^j ∣ p+1 := hm₅ ▸ hmd
    have hjlt := five_budget hs E h5root
      (hjd.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hpS))
    have hshift₅ : 1+p = 2^k*5^j := by rwa [← hm₅]
    have hmod₅ : (5 : ℕ)^j % 3 = (2 : ℕ)^j % 3 :=
      (show (5 : ℕ) ≡ 2 [MOD 3] by decide).pow j
    have hrem : (2 : ℕ)^(k+j) % 3 = 2 := by
      rw [pow_add, Nat.mul_mod, ← hmod₅, ← Nat.mul_mod, ← hshift₅]
      omega
    have hpar : Odd (k+j) := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨l, hl⟩
      have hkl : k+j = 2*l := by omega
      have hcongr : (2 : ℕ)^(2*l) ≡ 1 [MOD 3] := by
        simpa only [pow_mul, one_pow] using
          ((show (2 : ℕ)^2 ≡ 1 [MOD 3] by decide).pow l)
      change (2 : ℕ)^(2*l) % 3 = 1 at hcongr
      rw [hkl] at hrem
      omega
    have hk := hK₁ a S hdres ha ha₄ ha₅ hclosed hcard h3 hc E
      p k j hpS hpbig hp12 hparent hancestor hj hjlt hpar hshift₅
    exact (hk.trans (le_max_left _ _)).trans (le_max_right _ _)
  · let q := b.minFac
    have hq : q.Prime := Nat.minFac_prime hb
    have hqb : q ∣ b := Nat.minFac_dvd b
    have hq₅ : q ≠ 5 := by
      intro hq5
      have hnot : ¬ 5 ∣ b :=
        Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) (by omega : m ≠ 0)
      exact hnot (hq5 ▸ hqb)
    have hqm : q ∣ m := hqb.trans (Nat.ordCompl_dvd m 5)
    have hq₂ : q ≠ 2 := by
      intro hq2
      exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr (hq2 ▸ hqm))
    have hqp : q ∣ p+1 := hqm.trans hmd
    have hqS := in_balance hs E hq hq₂ hq₅
      ((hqp.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hpS)).mul_left _)
    have hpow : 2^k ∣ p+1 := ⟨m, (Nat.add_comm p 1).trans hshift⟩
    have hk := hK₂ a S hdres ha ha₄ ha₅ hclosed hcard h3 hc E
      p k hpS hpbig hp12 hparent hancestor ⟨q, hqS, hqp⟩ hpow
    exact (hk.trans (le_max_right _ _)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1_H2_R2
