import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H3_R1
import Mathlib

section
open Finset Real
open scoped ArithmeticFunction.vonMangoldt
open OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1 (cr ef)
class K_BV : Prop where
  h : ∀A:ℝ,0≤A→∃C:ℝ,0≤C∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀Q:ℕ,Q≤√x/log x^(A+5)→∑q∈Icc 1 Q,(if h:0<q then sup' _ (cr h) fun a=>|(#{n∈range (x+1)|n.Prime∧n%q=a%q}:ℝ)-x.primeCounting/q.totient| else 0)≤C*x/log x^A
end

section
variable [K_BV]
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
lemma zcl0
  {m : ℕ} (hm : 0 < m) :
  (1 : ℝ) / (m : ℝ) ^ 2 ≤
   2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
 have hmR : (0 : ℝ) < m := by exact_mod_cast hm
 have hmOneR : (1 : ℝ) ≤ m := by
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm.ne')
 have hm1R : (0 : ℝ) < m + 1 := by positivity
 field_simp [ne_of_gt hmR, ne_of_gt hm1R]
 ring_nf
 nlinarith
lemma zcm0
  {D Q : ℕ} (hD : 0 < D) (hDQ : D ≤ Q) :
  (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
   2 / (D : ℝ) := by
 calc
  (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
    ∑ m ∈ Finset.Ico D Q,
     2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
   apply Finset.sum_le_sum
   intro m hm
   exact zcl0
    (lt_of_lt_of_le hD (Finset.mem_Ico.mp hm).1)
  _ = 2 * ((1 : ℝ) / D - 1 / Q) := by
   rw [← Finset.mul_sum]
   have htel := Finset.sum_Ico_sub (fun m : ℕ => -((1 : ℝ) / m)) hDQ
   simpa only [neg_sub_neg, Nat.cast_add, Nat.cast_one] using
    congrArg (fun x : ℝ => 2 * x) htel
  _ ≤ 2 / (D : ℝ) := by
   have hQnonneg : (0 : ℝ) ≤ 1 / Q := by positivity
   have hle : 2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ hQnonneg) (by norm_num)
   calc
    2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) := hle
    _ = 2 / (D : ℝ) := by ring
lemma zcn0
  {n : ℕ} (hn : Squarefree n) :
  n ≤ n.totient * n.divisors.card := by
 have hn0 : n ≠ 0 := hn.ne_zero
 have htot : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,
   Nat.prod_primeFactors_of_squarefree hn,
   Nat.div_self (Nat.pos_of_ne_zero hn0), one_mul]
 have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, 2 := by
  rw [Nat.card_divisors hn0]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn
   (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
 calc
  n = ∏ p ∈ n.primeFactors, p :=
   (Nat.prod_primeFactors_of_squarefree hn).symm
  _ ≤ ∏ p ∈ n.primeFactors, ((p - 1) * 2) := by
   refine Finset.prod_le_prod (fun p hp => Nat.zero_le _) ?_
   intro p hp
   have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
   omega
  _ = (∏ p ∈ n.primeFactors, (p - 1)) *
    ∏ p ∈ n.primeFactors, 2 := by
   rw [Finset.prod_mul_distrib]
  _ = n.totient * n.divisors.card := by rw [htot, hcard]
lemma zco0
  {n : ℕ} (hn : Squarefree n) :
  (Nat.totient n : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / n := by
 have hnpos : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
 have hφpos : 0 < n.totient := Nat.totient_pos.mpr hnpos
 have hnat := zcn0 hn
 have hreal : (n : ℝ) ≤ (n.totient : ℝ) * n.divisors.card := by
  exact_mod_cast hnat
 rw [inv_eq_one_div]
 rw [div_le_div_iff₀ (by exact_mod_cast hφpos) (by exact_mod_cast hnpos)]
 simpa [mul_comm] using hreal
def zN0 (Q : ℕ) : ℝ := by
 classical
 exact ∑ d ∈ Finset.Icc 1 Q,
  if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0
private def zQ0 (Q : ℕ) : Finset (ℕ × ℕ) :=
 ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter
  (fun ab => ab.1 * ab.2 ≤ Q)
lemma zcp0 (Q : ℕ) :
  (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) =
   ∑ ab ∈ zQ0 Q,
    (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
 classical
 calc
  (∑ n ∈ Finset.Icc 1 Q,
    (n.divisors.card : ℝ) / (n : ℝ) ^ 2) =
    ∑ n ∈ Finset.Icc 1 Q, ∑ _d ∈ n.divisors,
     (1 : ℝ) / (n : ℝ) ^ 2 := by
   apply Finset.sum_congr rfl
   intro n hn
   rw [Finset.sum_const, nsmul_eq_mul]
   ring
  _ = ∑ x ∈ (Finset.Icc 1 Q).sigma (fun n => n.divisors),
    (1 : ℝ) / (x.1 : ℝ) ^ 2 := by
   rw [Finset.sum_sigma']
  _ = ∑ ab ∈ zQ0 Q,
    (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
   refine Finset.sum_bij'
    (fun x _ => (x.2, x.1 / x.2))
    (fun ab _ => ⟨ab.1 * ab.2, ab.1⟩) ?_ ?_ ?_ ?_ ?_
   ·intro x hx
    have hmem := Finset.mem_sigma.mp hx
    have hn := Finset.mem_Icc.mp hmem.1
    have hdvd := (Nat.mem_divisors.mp hmem.2).1
    have hnPos : 0 < x.1 := zero_lt_one.trans_le hn.1
    have hdPos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hnPos
    have hdLe : x.2 ≤ x.1 := Nat.le_of_dvd hnPos hdvd
    have hqPos : 0 < x.1 / x.2 := Nat.div_pos hdLe hdPos
    simp only [zQ0, Finset.mem_filter,
     Finset.mem_product]
    exact ⟨⟨Finset.mem_Icc.mpr ⟨hdPos, hdLe.trans hn.2⟩,
     Finset.mem_Icc.mpr ⟨hqPos, (Nat.div_le_self _ _).trans hn.2⟩⟩,
     (Nat.mul_div_cancel' hdvd).trans_le hn.2⟩
   ·intro ab hab
    simp only [zQ0, Finset.mem_filter,
     Finset.mem_product] at hab
    have haPos := (Finset.mem_Icc.mp hab.1.1).1
    have hbPos := (Finset.mem_Icc.mp hab.1.2).1
    apply Finset.mem_sigma.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos haPos hbPos, hab.2⟩,
     Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right _ _,
      (Nat.mul_pos haPos hbPos).ne'⟩⟩
   ·intro x hx
    have hmem := Finset.mem_sigma.mp hx
    apply Sigma.ext
    ·exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmem.2)
    ·simp
   ·intro ab hab
    simp only [zQ0, Finset.mem_filter,
     Finset.mem_product] at hab
    exact Prod.ext rfl (Nat.mul_div_cancel_left _
     (Finset.mem_Icc.mp hab.1.1).1)
   ·intro x hx
    have hmem := Finset.mem_sigma.mp hx
    have hprod : (x.1 : ℝ) =
      (x.2 : ℝ) * (x.1 / x.2 : ℕ) := by
     exact_mod_cast (Nat.mul_div_cancel'
      (Nat.dvd_of_mem_divisors hmem.2)).symm
    rw [hprod]
    ring
lemma zcq0 (Q : ℕ) :
  (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) ≤ 4 := by
 rw [zcp0]
 calc
  (∑ ab ∈ zQ0 Q,
    (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) ≤
    ∑ ab ∈ (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q),
     (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·exact Finset.filter_subset _ _
   ·intro ab hab habNot
    positivity
  _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
   rw [Finset.sum_product]
   calc
    (∑ a ∈ Finset.Icc 1 Q, ∑ b ∈ Finset.Icc 1 Q,
      (1 : ℝ) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) =
      ∑ a ∈ Finset.Icc 1 Q,
       ((1 : ℝ) / (a : ℝ) ^ 2) *
        (∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ) ^ 2) := by
     apply Finset.sum_congr rfl
     intro a ha
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro b hb
     ring
    _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
     rw [← Finset.sum_mul, pow_two]
  _ ≤ 4 := by
   have htail := zcm0 (D := 1) (Q := Q + 1)
    Nat.zero_lt_one (by omega)
   have hsum : (∑ a ∈ Finset.Icc 1 Q,
     (1 : ℝ) / (a : ℝ) ^ 2) ≤ 2 := by
    have hinterval : Finset.Ico 1 (Q + 1) = Finset.Icc 1 Q := by
     ext x
     simp
    rw [hinterval] at htail
    norm_num at htail
    simpa only [one_div] using htail
   have hnonneg : 0 ≤ ∑ a ∈ Finset.Icc 1 Q,
     (1 : ℝ) / (a : ℝ) ^ 2 := by
    apply Finset.sum_nonneg
    intro a ha
    exact div_nonneg zero_le_one (sq_nonneg (a : ℝ))
   nlinarith
lemma zcr0 (Q : ℕ) :
  zN0 Q ≤ 4 := by
 unfold zN0
 calc
  (∑ d ∈ Finset.Icc 1 Q,
    if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) ≤
    ∑ d ∈ Finset.Icc 1 Q,
     (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by
   apply Finset.sum_le_sum
   intro d hd
   by_cases hsq : Squarefree d
   ·rw [if_pos hsq]
    have hinv := zco0 hsq
    have hdNonneg : (0 : ℝ) ≤ 1 / d := by positivity
    calc
     (1 : ℝ) / ((d : ℝ) * Nat.totient d) =
       (1 / (d : ℝ)) * (Nat.totient d : ℝ)⁻¹ := by ring
     _ ≤ (1 / (d : ℝ)) * ((d.divisors.card : ℝ) / d) :=
      mul_le_mul_of_nonneg_left hinv hdNonneg
     _ = (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by ring
   ·rw [if_neg hsq]
    positivity
  _ ≤ 4 := zcq0 Q
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
lemma zcs0
  {n : ℕ} (hn : Squarefree n) :
  (n : ℝ) / (Nat.totient n : ℝ) =
   ∑ a ∈ n.divisors, (Nat.totient a : ℝ)⁻¹ := by
 classical
 have hn0 : n ≠ 0 := hn.ne_zero
 have hterm : ∀ a ∈ n.divisors,
   (Nat.totient a : ℝ)⁻¹ =
    (Nat.totient (n / a) : ℝ) / (Nat.totient n : ℝ) := by
  intro a ha
  have hadvd : a ∣ n := Nat.dvd_of_mem_divisors ha
  have hmul : a * (n / a) = n := Nat.mul_div_cancel' hadvd
  have hcop : Nat.Coprime a (n / a) := by
   apply Nat.coprime_of_squarefree_mul
   rwa [hmul]
  have hphi : Nat.totient n =
    Nat.totient a * Nat.totient (n / a) := by
   calc
    Nat.totient n = Nat.totient (a * (n / a)) :=
     congrArg Nat.totient hmul.symm
    _ = Nat.totient a * Nat.totient (n / a) := Nat.totient_mul hcop
  have hapos : 0 < a := Nat.pos_of_mem_divisors ha
  have hqpos : 0 < n / a := Nat.div_pos
   (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hadvd) hapos
  have hphiA0 : (Nat.totient a : ℝ) ≠ 0 := by
   exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hapos))
  have hphiQ0 : (Nat.totient (n / a) : ℝ) ≠ 0 := by
   exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hqpos))
  rw [hphi]
  push_cast
  field_simp
 rw [Finset.sum_congr rfl hterm]
 rw [← Finset.sum_div]
 have hsum : (∑ a ∈ n.divisors,
   (Nat.totient (n / a) : ℝ)) = (n : ℝ) := by
  exact_mod_cast
   (Nat.sum_div_divisors n Nat.totient).trans (Nat.sum_totient n)
 rw [hsum]
private lemma radical_ratio {n : ℕ} (hn : 0 < n) :
  (n : ℝ) / (n.totient : ℝ) =
   ((UniqueFactorizationMonoid.radical (M := ℕ) n : ℕ) : ℝ) /
    (Nat.totient
     (UniqueFactorizationMonoid.radical (M := ℕ) n) : ℝ) := by
 let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
 have hr : 0 < r := Nat.radical_pos n
 have hphiNQ : (n.totient : ℚ) =
   (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
  Nat.totient_eq_mul_prod_factors n
 have hphiRQ : (r.totient : ℚ) =
   (r : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
  rw [Nat.totient_eq_mul_prod_factors r]
  congr 2
  exact Nat.primeFactors_radical n
 have hphiN : (n.totient : ℝ) =
   (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  simpa using congrArg (Rat.castHom ℝ) hphiNQ
 have hphiR : (r.totient : ℝ) =
   (r : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  simpa using congrArg (Rat.castHom ℝ) hphiRQ
 have hphiN0 : (n.totient : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr hn).ne'
 have hphiR0 : (r.totient : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr hr).ne'
 apply (div_eq_div_iff hphiN0 hphiR0).2
 rw [hphiN, hphiR]
 ring
lemma zct0
  {n : ℕ} (hn : 0 < n) :
  (Nat.totient n : ℝ)⁻¹ =
   ∑ d ∈ n.divisors.filter Squarefree,
    (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
 let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
 have hr : 0 < r := Nat.radical_pos n
 have hratio := radical_ratio hn
 have hfilter : n.divisors.filter Squarefree = r.divisors := by
  ext d
  constructor
  ·intro hd
   have hdf := Finset.mem_filter.mp hd
   have hdn := (Nat.mem_divisors.mp hdf.1).1
   have hdr : d ∣ r :=
    (UniqueFactorizationMonoid.dvd_radical_iff
     hdf.2.isRadical hn.ne').2 hdn
   exact Nat.mem_divisors.mpr ⟨hdr, (Nat.radical_pos n).ne'⟩
  ·intro hd
   have hdr := (Nat.mem_divisors.mp hd).1
   have hsq : Squarefree d :=
    UniqueFactorizationMonoid.squarefree_radical.squarefree_of_dvd hdr
   have hdn : d ∣ n :=
    (UniqueFactorizationMonoid.dvd_radical_iff
     hsq.isRadical hn.ne').1 hdr
   exact Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, hsq⟩
 have hsum := zcs0
  (UniqueFactorizationMonoid.squarefree_radical (a := n))
 have hnR : (0 : ℝ) < n := by exact_mod_cast hn
 calc
  (Nat.totient n : ℝ)⁻¹ =
    (1 / (n : ℝ)) * ((n : ℝ) / Nat.totient n) := by field_simp
  _ = (1 / (n : ℝ)) * ((r : ℝ) / Nat.totient r) := by
   rw [show r = UniqueFactorizationMonoid.radical (M := ℕ) n by rfl]
   rw [hratio]
  _ = (1 / (n : ℝ)) *
    ∑ d ∈ r.divisors, (Nat.totient d : ℝ)⁻¹ := by rw [hsum]
  _ = ∑ d ∈ n.divisors.filter Squarefree,
    (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
   rw [hfilter, Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro d hd
   ring
private def zbz0 (K : ℕ) : Finset ℕ :=
 (Finset.Icc 1 K).filter Squarefree
def zH0 (K : ℕ) : ℝ := by
 classical
 exact ∑ k ∈ Finset.Ioc 0 K, (Nat.totient k : ℝ)⁻¹
lemma zcu0 (K : ℕ) :
  zH0 K ≤
   zN0 K * ((harmonic K : ℚ) : ℝ) := by
 classical
 let S : Finset (Σ _n : ℕ, ℕ) :=
  (Finset.Ioc 0 K).sigma (fun n => n.divisors.filter Squarefree)
 let f : (Σ _n : ℕ, ℕ) → ℕ × ℕ :=
  fun x => (x.2, x.1 / x.2)
 let A : Finset ℕ := zbz0 K
 let B : Finset ℕ := Finset.Icc 1 K
 let g : ℕ × ℕ → ℝ := fun ab =>
  (1 : ℝ) / ((ab.1 : ℝ) * Nat.totient ab.1) * (1 / (ab.2 : ℝ))
 have hinj : Set.InjOn f S := by
  intro x hx y hy hxy
  have hxmem := Finset.mem_sigma.mp hx
  have hymem := Finset.mem_sigma.mp hy
  have hd : x.2 = y.2 := congrArg Prod.fst hxy
  have hprod : x.2 * (x.1 / x.2) = y.2 * (y.1 / y.2) :=
   congrArg (fun z : ℕ × ℕ => z.1 * z.2) hxy
  apply Sigma.ext
  ·calc
    x.1 = x.2 * (x.1 / x.2) :=
     (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
      (Finset.mem_filter.mp hxmem.2).1)).symm
    _ = y.2 * (y.1 / y.2) := hprod
    _ = y.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
     (Finset.mem_filter.mp hymem.2).1)
  ·simp [hd]
 have himage : S.image f ⊆ A ×ˢ B := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hxmem := Finset.mem_sigma.mp hx
  have hn := Finset.mem_Ioc.mp hxmem.1
  have hdmem := Finset.mem_filter.mp hxmem.2
  have hdvd := Nat.dvd_of_mem_divisors hdmem.1
  have hnpos : 0 < x.1 := hn.1
  have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hnpos
  have hdle : x.2 ≤ x.1 := Nat.le_of_dvd hnpos hdvd
  have hmpos : 0 < x.1 / x.2 := Nat.div_pos hdle hdpos
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
   ⟨hdpos, hdle.trans hn.2⟩, hdmem.2⟩, ?_⟩
  exact Finset.mem_Icc.mpr
   ⟨hmpos, (Nat.div_le_self _ _).trans hn.2⟩
 calc
  zH0 K =
    ∑ n ∈ Finset.Ioc 0 K,
     ∑ d ∈ n.divisors.filter Squarefree,
      (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
   unfold zH0
   apply Finset.sum_congr rfl
   intro n hn
   exact zct0 (Finset.mem_Ioc.mp hn).1
  _ = ∑ x ∈ S, (1 : ℝ) / ((x.1 : ℝ) * Nat.totient x.2) := by
   unfold S
   rw [Finset.sum_sigma']
  _ = ∑ x ∈ S, g (f x) := by
   apply Finset.sum_congr rfl
   intro x hx
   have hxmem := Finset.mem_sigma.mp hx
   have hdvd := Nat.dvd_of_mem_divisors
    (Finset.mem_filter.mp hxmem.2).1
   have hprod : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdvd
   have hprodR : (x.1 : ℝ) =
     (x.2 : ℝ) * (x.1 / x.2 : ℕ) := by
    exact_mod_cast hprod.symm
   dsimp [g, f]
   rw [hprodR]
   ring
  _ = ∑ z ∈ S.image f, g z := by
   rw [Finset.sum_image]
   intro a ha b hb hab
   exact hinj ha hb hab
  _ ≤ ∑ z ∈ A ×ˢ B, g z := by
   apply Finset.sum_le_sum_of_subset_of_nonneg himage
   intro z hz hznot
   unfold g
   positivity
  _ = zN0 K * ((harmonic K : ℚ) : ℝ) := by
   unfold A B g zbz0
   rw [Finset.sum_product]
   calc
    (∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
      ∑ m ∈ Finset.Icc 1 K,
       (1 : ℝ) / ((d : ℝ) * Nat.totient d) *
        (1 / (m : ℝ))) =
      ∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
       ((1 : ℝ) / ((d : ℝ) * Nat.totient d)) *
        (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
     apply Finset.sum_congr rfl
     intro d hd
     rw [Finset.mul_sum]
    _ = (∑ d ∈ Finset.Icc 1 K,
       if Squarefree d then
        (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) *
      (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
     rw [← Finset.sum_filter]
     rw [Finset.sum_mul]
    _ = zN0 K * ((harmonic K : ℚ) : ℝ) := by
     rw [show (∑ d ∈ Finset.Icc 1 K,
        if Squarefree d then
         (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) =
       zN0 K by rfl]
     rw [harmonic_eq_sum_Icc]
     norm_num [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
lemma zcv0 (K : ℕ) :
  zH0 K ≤ 4 * ((harmonic K : ℚ) : ℝ) := by
 calc
  zH0 K ≤
    zN0 K * ((harmonic K : ℚ) : ℝ) :=
   zcu0 K
  _ ≤ 4 * ((harmonic K : ℚ) : ℝ) := by
   apply mul_le_mul_of_nonneg_right (zcr0 K)
   rw [harmonic_eq_sum_Icc]
   norm_num [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
   positivity
lemma zcw0
  {K : ℕ} (hK : 0 < K) :
  zH0 K ≤ 4 * (1 + Real.log K) := by
 calc
  zH0 K ≤ 4 * ((harmonic K : ℚ) : ℝ) :=
   zcv0 K
  _ ≤ 4 * (1 + Real.log K) := by
   apply mul_le_mul_of_nonneg_left
   ·have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
    simpa [ne_of_gt hKreal] using harmonic_le_one_add_log K
   ·norm_num
end
end BoundedGaps.Maynard
end
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BoundedGaps.Maynard
noncomputable def zs0
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ r, ∑ s ∈ Finset.univ.erase r,
  u r * star (u s) *
   (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
namespace CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def cosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun r s =>
 if r = s then 0
 else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
def zI0 (x : ι → ℝ) : Matrix ι ι ℂ :=
 Complex.I • cosecantKernel x
def sourceRowSum (x : ι → ℝ) (u : ι → ℂ) (s : ι) : ℂ :=
 ∑ r ∈ Finset.univ.erase s,
  u r * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
omit [Fintype ι] in
lemma zcx0 (x : ι → ℝ) (r : ι) : cosecantKernel x r r = 0 := by
 simp [cosecantKernel]
omit [Fintype ι] in
lemma zbA0 (x : ι → ℝ) (r s : ι) :
  cosecantKernel x s r = -cosecantKernel x r s := by
 by_cases hrs : r = s
 ·subst s
  simp [cosecantKernel]
 ·rw [cosecantKernel, cosecantKernel, if_neg hrs, if_neg (Ne.symm hrs)]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
  norm_cast
omit [Fintype ι] in
lemma zcy0 (x : ι → ℝ) (r s : ι) :
  star (cosecantKernel x r s) = cosecantKernel x r s := by
 by_cases hrs : r = s
 ·subst s
  simp [cosecantKernel]
 ·rw [cosecantKernel, if_neg hrs]
  exact Complex.conj_ofReal _
omit [Fintype ι] in
lemma zbf0 (x : ι → ℝ) :
  (zI0 x).IsHermitian := by
 apply Matrix.IsHermitian.ext
 intro r s
 change star (Complex.I * (cosecantKernel x) s r) =
  Complex.I * (cosecantKernel x) r s
 calc
  star (Complex.I * (cosecantKernel x) s r) =
    star Complex.I * star ((cosecantKernel x) s r) := by rw [star_mul']
  _ = (-Complex.I) * (cosecantKernel x) s r := by
   rw [show star Complex.I = -Complex.I by exact Complex.conj_I,
    zcy0]
  _ = (-Complex.I) * (-(cosecantKernel x) r s) := by
   rw [zbA0]
  _ = Complex.I * (cosecantKernel x) r s := by ring
lemma zbB0 (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
  sourceRowSum x u s = -(cosecantKernel x *ᵥ u) s := by
 have hdiag : (cosecantKernel x) s s * u s = 0 := by
  rw [zcx0, zero_mul]
 have hsum :
   ∑ i ∈ Finset.univ.erase s, (cosecantKernel x) s i * u i =
    ∑ i, (cosecantKernel x) s i * u i :=
  Finset.sum_erase Finset.univ hdiag
 rw [sourceRowSum, mulVec, dotProduct, ← hsum]
 rw [← Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro r hr
 have hrs : r ≠ s := Finset.ne_of_mem_erase hr
 rw [show (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) =
   (cosecantKernel x) r s by simp [cosecantKernel, hrs]]
 rw [zbA0]
 ring
lemma zcz0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (hu : zI0 x *ᵥ u = (μ : ℂ) • u) (s : ι) :
  sourceRowSum x u s = Complex.I * μ * u s := by
 have hs := congr_fun hu s
 rw [zbB0]
 have hs' : Complex.I * (cosecantKernel x *ᵥ u) s = (μ : ℂ) * u s := by
  simpa only [zI0, smul_mulVec, Pi.smul_apply, smul_eq_mul]
   using hs
 calc
  -(cosecantKernel x *ᵥ u) s =
    Complex.I * (Complex.I * (cosecantKernel x *ᵥ u) s) := by
     rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  _ = Complex.I * ((μ : ℂ) * u s) := by rw [hs']
  _ = Complex.I * μ * u s := by ring
lemma zbC0 (a : ι) (f : ι → ℂ) :
  ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
 rw [Finset.sum_ite]
 simp only [Finset.sum_const_zero, zero_add]
 congr 1
 ext b
 simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ]
 constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
lemma zcA0
  (x : ι → ℝ) (u : ι → ℂ) :
  zs0 x u = ∑ s, star (u s) * sourceRowSum x u s := by
 simp_rw [zs0, sourceRowSum, Finset.mul_sum,
  zbC0]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro s hs
 apply Finset.sum_congr rfl
 intro r hr
 by_cases hrs : r = s
 ·subst s
  simp
 ·simp [hrs, Ne.symm hrs]
  ring
end CosecantHilbert
end BoundedGaps.Maynard
end
end
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section SourceCancellation
def zba0 (x : ι → ℝ) (u : ι → ℂ) (r : ι) : ℂ :=
 ∑ s ∈ Finset.univ.erase r,
  star (u s) * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)
def zA0 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ r, ∑ s ∈ Finset.univ.erase r,
  star (u s) * u s *
   (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) ^ 2
def zR0 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ r, ∑ s ∈ Finset.univ.erase r,
  ∑ t ∈ (Finset.univ.erase r).erase s,
   star (u s) * u t *
    (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)
lemma zcB0 (x : ι → ℝ) (u : ι → ℂ) :
  (∑ r, (Complex.normSq (zba0 x u r) : ℂ)) =
   zA0 x u + zR0 x u := by
 rw [zA0, zR0, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro r hr
 rw [← Finset.sum_add_distrib]
 rw [zba0, Complex.normSq_eq_conj_mul_self]
 rw [mul_comm]
 simp only [map_sum, map_mul, Complex.conj_ofReal]
 simp_rw [starRingEnd_apply, star_star]
 rw [Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro s hs
 rw [Finset.mul_sum]
 have hsmem : s ∈ Finset.univ.erase r := hs
 rw [← Finset.sum_erase_add (Finset.univ.erase r)
  (fun t =>
   star (u s) *
    ↑(Real.sin (Real.pi * (x r - x s)))⁻¹ *
    (u t * ↑(Real.sin (Real.pi * (x r - x t)))⁻¹)) hsmem]
 ring_nf
lemma zbl0 (f : ι → ι → ℂ) :
  (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
   ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
 simp_rw [zbC0]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro r hr
 apply Finset.sum_congr rfl
 intro s hs
 by_cases h : r = s
 ·subst s
  simp
 ·simp [h, Ne.symm h]
omit [Fintype ι] in
private lemma zcC0 (S : Finset ι) (a : ι) (f : ι → ℂ) :
  ∑ b ∈ S.erase a, f b = ∑ b ∈ S, if b = a then 0 else f b := by
 rw [Finset.sum_ite]
 simp only [Finset.sum_const_zero, zero_add]
 congr 1
 ext b
 simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
 constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
omit [Fintype ι] in
lemma zcD0 (S : Finset ι) (f : ι → ι → ℂ) :
  (∑ s ∈ S, ∑ r ∈ S.erase s, f s r) =
   ∑ r ∈ S, ∑ s ∈ S.erase r, f s r := by
 simp_rw [zcC0]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro r hr
 apply Finset.sum_congr rfl
 intro s hs
 by_cases h : r = s
 ·subst s
  simp
 ·simp [h, Ne.symm h]
def zc0 (x : ι → ℝ) (r s : ι) : ℝ :=
 Real.cos (Real.pi * (x r - x s)) *
  (Real.sin (Real.pi * (x r - x s)))⁻¹
def zS0 (x : ι → ℝ) : Prop :=
 ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
  (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
   (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    ((zc0 x r s : ℂ) - (zc0 x r t : ℂ))
end SourceCancellation
end BoundedGaps.Maynard.CosecantHilbert
end
end
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section SourceCancellation
private def zbb0 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ r, ∑ s ∈ Finset.univ.erase r,
  ∑ t ∈ (Finset.univ.erase r).erase s,
   star (u s) * u t *
    (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    (zc0 x r s : ℂ)
private def zT0 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ r, ∑ s ∈ Finset.univ.erase r,
  ∑ t ∈ (Finset.univ.erase r).erase s,
   star (u s) * u t *
    (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    (zc0 x r t : ℂ)
lemma zcE0
  (x : ι → ℝ) (u : ι → ℂ) (htrig : zS0 x) :
  zR0 x u =
   zbb0 x u - zT0 x u := by
 rw [zR0, zbb0, zT0,
  ← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro r hr
 rw [← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro s hs
 rw [← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro t ht
 have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
 have htr : t ≠ r := by
  exact (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
 have hts : t ≠ s := Finset.ne_of_mem_erase ht
 have hi := htrig r s t hrs (Ne.symm htr) (Ne.symm hts)
 calc
  star (u s) * u t *
    (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
   (star (u s) * u t) *
    ((((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)) := by ring
  _ = (star (u s) * u t) *
    ((((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    ((zc0 x r s : ℂ) - (zc0 x r t : ℂ))) := by rw [hi]
  _ = star (u s) * u t *
     (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
     (zc0 x r s : ℂ) -
    star (u s) * u t *
     (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
     (zc0 x r t : ℂ) := by ring
omit [Fintype ι] [DecidableEq ι] in
lemma zbm0 (x : ι → ℝ) (r s : ι) :
  zc0 x s r = -zc0 x r s := by
 rw [zc0, zc0]
 rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.cos_neg,
  Real.sin_neg, inv_neg]
 ring
lemma zbD0 (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
  (∑ r ∈ Finset.univ.erase s,
   u r * (((Real.sin (Real.pi * (x s - x r)))⁻¹ : ℝ) : ℂ)) =
   -sourceRowSum x u s := by
 rw [sourceRowSum, ← Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro r hr
 rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
 rw [Complex.ofReal_neg]
 ring
def zU0 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
  star (u s) * u t *
   (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
   (zc0 x r s : ℂ)
def zV0 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
  star (u s) * u t *
   (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
   (zc0 x r t : ℂ)
def zm0 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ s, ∑ r ∈ Finset.univ.erase s,
  star (u s) * u r *
   (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
   (zc0 x r s : ℂ)
def zB0 (x : ι → ℝ) : Matrix ι ι ℂ := fun s r =>
 if s = r then 0
 else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
  (zc0 x r s : ℂ)
omit [Fintype ι] in
lemma zcF0 (x : ι → ℝ) :
  (zB0 x).IsHermitian := by
 apply Matrix.IsHermitian.ext
 intro s r
 by_cases hsr : s = r
 ·subst r
  simp [zB0]
 ·rw [zB0, zB0, if_neg hsr,
   if_neg (Ne.symm hsr)]
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
   zbm0]
  push_cast
  ring
lemma zcG0
  (x : ι → ℝ) (u : ι → ℂ) :
  zm0 x u = star u ⬝ᵥ (zB0 x *ᵥ u) := by
 rw [zm0, dotProduct]
 simp only [Matrix.mulVec, dotProduct]
 apply Finset.sum_congr rfl
 intro s hs
 have hdiag : (zB0 x) s s * u s = 0 := by
  simp [zB0]
 have hsum :
   ∑ r ∈ Finset.univ.erase s, (zB0 x) s r * u r =
    ∑ r, (zB0 x) s r * u r :=
  Finset.sum_erase Finset.univ hdiag
 rw [← hsum, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro r hr
 have hrs : r ≠ s := Finset.ne_of_mem_erase hr
 rw [zB0, if_neg (Ne.symm hrs)]
 rw [Pi.star_apply]
 ring
lemma zcH0 (x : ι → ℝ) (u : ι → ℂ) :
  (zm0 x u).im = 0 := by
 rw [zcG0]
 exact (zcF0 x).im_star_dotProduct_mulVec_self u
lemma zcI0 (x : ι → ℝ) (u : ι → ℂ) :
  zm0 x u =
   ∑ r, ∑ s ∈ Finset.univ.erase r,
    star (u s) * u r *
     (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
     (zc0 x r s : ℂ) := by
 rw [zm0]
 exact zbl0 (fun r s =>
  star (u s) * u r *
   (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
   (zc0 x r s : ℂ))
lemma zcJ0 (x : ι → ℝ) (u : ι → ℂ) :
  zm0 x u =
   ∑ r, ∑ t ∈ Finset.univ.erase r,
    star (u r) * u t *
     (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) *
     (zc0 x r t : ℂ) := by
 rw [zm0]
 apply Finset.sum_congr rfl
 intro r hr
 apply Finset.sum_congr rfl
 intro t ht
 rw [show x t - x r = -(x r - x t) by ring, mul_neg, Real.sin_neg, inv_neg,
  Complex.ofReal_neg, zbm0, Complex.ofReal_neg]
 ring
private lemma zcK0 (x : ι → ℝ) (u : ι → ℂ) :
  zT0 x u =
   ∑ r, ∑ t ∈ Finset.univ.erase r,
    ∑ s ∈ (Finset.univ.erase r).erase t,
     star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (zc0 x r t : ℂ) := by
 rw [zT0]
 apply Finset.sum_congr rfl
 intro r hr
 exact zcD0 (Finset.univ.erase r)
  (fun s t =>
   star (u s) * u t *
    (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    (zc0 x r t : ℂ))
lemma zcL0 (x : ι → ℝ) (u : ι → ℂ) :
  zU0 x u =
   zbb0 x u - zm0 x u := by
 rw [zU0]
 calc
  (∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
   star (u s) * u t *
    (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    (zc0 x r s : ℂ)) =
   ∑ r, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ Finset.univ.erase s,
    star (u s) * u t *
     (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
     (zc0 x r s : ℂ) :=
    zbl0 (fun r s =>
     ∑ t ∈ Finset.univ.erase s,
      star (u s) * u t *
       (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
       (zc0 x r s : ℂ))
  _ = zbb0 x u - zm0 x u := by
   rw [zbb0, zcI0,
    ← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro r hr
   rw [← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro s hs
   have hsr : s ≠ r := Finset.ne_of_mem_erase hs
   have hrmem : r ∈ Finset.univ.erase s := by simp [Ne.symm hsr]
   rw [← Finset.sum_erase_add (Finset.univ.erase s)
    (fun t =>
     star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (zc0 x r s : ℂ)) hrmem]
   rw [Finset.erase_right_comm]
   rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
    Complex.ofReal_neg]
   ring
lemma zcM0 (x : ι → ℝ) (u : ι → ℂ) :
  zV0 x u =
   zT0 x u + zm0 x u := by
 rw [zV0]
 calc
  (∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
   star (u s) * u t *
    (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    (zc0 x r t : ℂ)) =
   ∑ r, ∑ t ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase t,
    star (u s) * u t *
     (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
     (zc0 x r t : ℂ) :=
    zbl0 (fun r t =>
     ∑ s ∈ Finset.univ.erase t,
      star (u s) * u t *
       (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
       (zc0 x r t : ℂ))
  _ = zT0 x u + zm0 x u := by
   rw [zcK0, zcJ0,
    ← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro r hr
   rw [← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro t ht
   have htr : t ≠ r := Finset.ne_of_mem_erase ht
   have hrmem : r ∈ Finset.univ.erase t := by simp [Ne.symm htr]
   rw [← Finset.sum_erase_add (Finset.univ.erase t)
    (fun s =>
     star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (zc0 x r t : ℂ)) hrmem]
   rw [Finset.erase_right_comm]
lemma zcN0
  (x : ι → ℝ) (u : ι → ℂ) (htrig : zS0 x) :
  zR0 x u =
   zU0 x u - zV0 x u +
    2 * zm0 x u := by
 rw [zcE0 x u htrig]
 have h3 := zcL0 x u
 have h4 := zcM0 x u
 linear_combination -h3 + h4
lemma zcO0 (x : ι → ℝ) (u : ι → ℂ) :
  zm0 x u = ((zm0 x u).re : ℂ) := by
 apply Complex.ext
 ·simp
 ·simp [zcH0]
def zbg0 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
 ∑ s, ∑ r ∈ Finset.univ.erase s,
  star (u s) * u s * (zc0 x r s : ℂ)
lemma zcP0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
  zU0 x u =
   (-Complex.I * μ) * zbg0 x u := by
 rw [zU0, zbg0]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro s hs
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro r hr
 rw [show (∑ t ∈ Finset.univ.erase s,
   star (u s) * u t *
    (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    (zc0 x r s : ℂ)) =
   star (u s) *
    (∑ t ∈ Finset.univ.erase s,
     u t * (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) *
    (zc0 x r s : ℂ) by
     rw [Finset.mul_sum, Finset.sum_mul]
     apply Finset.sum_congr rfl
     intro t ht
     ring]
 rw [zbD0, hu]
 ring
lemma zcQ0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
  zV0 x u =
   (-Complex.I * μ) * zbg0 x u := by
 rw [zV0, zbg0]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro t ht
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro r hr
 have hconj :
   (∑ s ∈ Finset.univ.erase t,
    star (u s) *
     (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) =
    -Complex.I * μ * star (u t) := by
  have hstar := congrArg star (hu t)
  rw [sourceRowSum] at hstar
  simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def,
   Complex.conj_I] at hstar
  simpa only [Complex.star_def] using hstar
 rw [show (∑ s ∈ Finset.univ.erase t,
   star (u s) * u t *
    (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
    (zc0 x r t : ℂ)) =
   (∑ s ∈ Finset.univ.erase t,
    star (u s) *
     (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) *
    u t * (zc0 x r t : ℂ) by
     rw [Finset.sum_mul, Finset.sum_mul]
     apply Finset.sum_congr rfl
     intro s hs
     ring]
 rw [hconj]
 ring
lemma zcR0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
  zU0 x u = zV0 x u := by
 rw [zcP0 x u μ hu,
  zcQ0 x u μ hu]
lemma zcS0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (htrig : zS0 x)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
  zR0 x u =
   2 * ((zm0 x u).re : ℂ) := by
 rw [zcN0 x u htrig,
  zcR0 x u μ hu, sub_self, zero_add]
 exact congrArg (fun z : ℂ => 2 * z) (zcO0 x u)
end SourceCancellation
end BoundedGaps.Maynard.CosecantHilbert
end
end
section
open scoped ComplexConjugate
open Finset Matrix
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
section EigenbasisBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
omit [DecidableEq ι] in
lemma zcT0
  (T : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
  (hT : ∀ i, T (b i) = (μ i : ℂ) • b i)
  {C : ℝ} (_hC : 0 ≤ C) (hμ : ∀ i, |μ i| ≤ C) (u : E) :
  ‖inner ℂ u (T u)‖ ≤ C * ‖u‖ ^ 2 := by
 let a : ι → ℂ := fun i => (b.repr u).ofLp i
 have hu : ∑ i, a i • b i = u := b.sum_repr u
 have hTu : T u = ∑ i, ((μ i : ℂ) * a i) • b i := by
  rw [← hu, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, hT]
  simp only [smul_smul]
  ring_nf
 have hinner :
   inner ℂ u (T u) = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
  calc
   inner ℂ u (T u) =
     inner ℂ (∑ i, a i • b i) (∑ i, ((μ i : ℂ) * a i) • b i) := by
      rw [hu, hTu]
   _ = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_smul_left]
    rw [b.orthonormal.inner_right_fintype]
    rw [Complex.star_def]
 have hnorm : ∑ i, ‖a i‖ ^ 2 = ‖u‖ ^ 2 := by
  change (∑ i, ‖(b.repr u).ofLp i‖ ^ 2) = ‖u‖ ^ 2
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (b.repr u)]
  rw [b.repr.norm_map]
 rw [hinner]
 calc
  ‖∑ i, star (a i) * ((μ i : ℂ) * a i)‖ ≤
    ∑ i, ‖star (a i) * ((μ i : ℂ) * a i)‖ := norm_sum_le _ _
  _ ≤ ∑ i, C * ‖a i‖ ^ 2 := by
   apply Finset.sum_le_sum
   intro i hi
   rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
   have ha : 0 ≤ ‖a i‖ := norm_nonneg _
   nlinarith [hμ i]
  _ = C * ∑ i, ‖a i‖ ^ 2 := by rw [Finset.mul_sum]
  _ = C * ‖u‖ ^ 2 := by rw [hnorm]
lemma zcU0
  (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
  {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ i, |hA.eigenvalues i| ≤ C)
  (u : ι → ℂ) :
  ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2 := by
 let U : EuclideanSpace ℂ ι := WithLp.toLp 2 u
 have hbound := zcT0
  (ι := ι) (E := EuclideanSpace ℂ ι) ((Matrix.toLpLin 2 2) A)
  hA.eigenvectorBasis hA.eigenvalues
  (fun i => by
   rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis]
   rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
   exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  hC hμ U
 rw [EuclideanSpace.inner_eq_star_dotProduct] at hbound
 change ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2
 simpa only [U, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
  PiLp.norm_sq_eq_of_L2, dotProduct_comm] using hbound
lemma zcV0
  (x : ι → ℝ) (u : ι → ℂ) :
  zs0 x u =
   Complex.I * (star u ⬝ᵥ (zI0 x *ᵥ u)) := by
 rw [zcA0, dotProduct]
 simp_rw [zbB0]
 rw [zI0, smul_mulVec]
 simp only [Pi.smul_apply, smul_eq_mul]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro s hs
 calc
  star (u s) * -(cosecantKernel x *ᵥ u) s =
    -(star (u s) * (cosecantKernel x *ᵥ u) s) := by ring
  _ = (Complex.I * Complex.I) *
    (star (u s) * (cosecantKernel x *ᵥ u) s) := by
     rw [Complex.I_mul_I]
     ring
  _ = Complex.I *
    (star (u s) * (Complex.I * (cosecantKernel x *ᵥ u) s)) := by ring
lemma zcW0
  (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (heigen : ∀ i,
   (zbf0 x).eigenvalues i ^ 2 ≤ δ⁻¹ ^ 2)
  (u : ι → ℂ) :
  ‖zs0 x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
 have hC : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ).le
 have habs : ∀ i,
   |(zbf0 x).eigenvalues i| ≤ δ⁻¹ := by
  intro i
  rw [← (sq_le_sq₀ (abs_nonneg _) hC)]
  simpa only [sq_abs] using heigen i
 rw [zcV0, norm_mul, Complex.norm_I,
  one_mul]
 exact zcU0
  (zI0 x) (zbf0 x)
  hC habs u
lemma zcX0
  (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hanalytic : ∀ (μ : ℝ) (v : ι → ℂ),
   (∀ s, sourceRowSum x v s = Complex.I * μ * v s) →
   (∑ r, ‖v r‖ ^ 2) = 1 → μ ^ 2 ≤ δ⁻¹ ^ 2)
  (u : ι → ℂ) :
  ‖zs0 x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
 apply zcW0 x hδ
 intro i
 let hH := zbf0 x
 let v : ι → ℂ := (hH.eigenvectorBasis i).ofLp
 have hv : zI0 x *ᵥ v =
   (hH.eigenvalues i : ℂ) • v := by
  have heig := hH.mulVec_eigenvectorBasis i
  change zI0 x *ᵥ (hH.eigenvectorBasis i).ofLp =
   (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp
  rw [heig]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
 apply hanalytic (hH.eigenvalues i) v
 ·exact fun s => zcz0 x v (hH.eigenvalues i) hv s
 ·have hvnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hsquare := PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (hH.eigenvectorBasis i)
  simpa only [v, hvnorm, one_pow] using hsquare.symm
end EigenbasisBound
end BoundedGaps.Maynard.CosecantHilbert
end
end
section
open scoped ComplexConjugate
open Finset
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma zcY0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) (r : ι) :
  zba0 x u r = Complex.I * μ * star (u r) := by
 have hstar := congrArg star (zbD0 x u r)
 simp only [map_sum, map_mul, Complex.conj_ofReal, map_neg, Complex.star_def] at hstar
 rw [hu] at hstar
 simp only [map_mul, Complex.conj_I, Complex.conj_ofReal] at hstar
 rw [zba0]
 change (∑ s ∈ Finset.univ.erase r,
  (starRingEnd ℂ) (u s) *
   (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)) =
  Complex.I * μ * (starRingEnd ℂ) (u r)
 calc
  _ = -(-Complex.I * μ * (starRingEnd ℂ) (u r)) := hstar
  _ = Complex.I * μ * (starRingEnd ℂ) (u r) := by ring
lemma zcZ0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
  (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
  (∑ r, (Complex.normSq (zba0 x u r) : ℂ)) = (μ ^ 2 : ℂ) := by
 have hsquare (r : ι) :
   Complex.normSq (Complex.I * (μ : ℂ) * star (u r)) = μ ^ 2 * ‖u r‖ ^ 2 := by
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
   Complex.normSq_ofReal]
  change 1 * (μ * μ) * Complex.normSq ((starRingEnd ℂ) (u r)) =
   μ ^ 2 * ‖u r‖ ^ 2
  rw [Complex.normSq_conj, Complex.normSq_eq_norm_sq]
  ring
 simp_rw [zcY0 x u μ hu, hsquare]
 have hnormC : (∑ r, (‖u r‖ : ℂ) ^ 2) = 1 := by
  exact_mod_cast hnorm
 push_cast
 rw [← Finset.mul_sum, hnormC]
 norm_num
lemma zda0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (htrig : zS0 x)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
  (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
  (μ ^ 2 : ℂ) = zA0 x u +
   2 * ((zm0 x u).re : ℂ) := by
 rw [← zcZ0 x u μ hu hnorm,
  zcB0,
  zcS0 x u μ htrig hu]
lemma zdb0
  (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
  (htrig : zS0 x)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
  (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
  μ ^ 2 = (zA0 x u).re +
   2 * (zm0 x u).re := by
 have h := congrArg Complex.re
  (zda0 x u μ htrig hu hnorm)
 norm_num [pow_two, Complex.mul_re] at h
 simpa [pow_two] using h
end BoundedGaps.Maynard.CosecantHilbert
end
end
section
open Metric
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
lemma zbn0 (a : ℝ)
  (ha : (a : UnitAddCircle) ≠ 0) :
  Real.sin (Real.pi * a) ≠ 0 := by
 rw [Real.sin_ne_zero_iff]
 intro n hn
 apply ha
 rw [AddCircle.coe_eq_zero_iff]
 refine ⟨n, ?_⟩
 have hna : (n : ℝ) = a := by
  nlinarith [Real.pi_pos]
 simpa [zsmul_eq_mul] using hna
lemma zbh0
  {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
  {r s : ι} (hrs : r ≠ s) :
  ((x r - x s : ℝ) : UnitAddCircle) ≠ 0 := by
 change (x r : UnitAddCircle) - (x s : UnitAddCircle) ≠ 0
 rw [sub_ne_zero]
 intro heq
 have hzero : dist (x r : UnitAddCircle) (x s : UnitAddCircle) = 0 := by
  rw [heq, dist_self]
 linarith [hsep r s hrs]
lemma zdc0
  {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle)) :
  zS0 x := by
 intro r s t hrs hrt hst
 have hrs0 := zbn0 (x r - x s)
  (zbh0 x hδ hsep hrs)
 have hrt0 := zbn0 (x r - x t)
  (zbh0 x hδ hsep hrt)
 have hst0 := zbn0 (x s - x t)
  (zbh0 x hδ hsep hst)
 norm_cast
 dsimp [zc0]
 field_simp
 rw [show Real.pi * (x s - x t) =
  Real.pi * (x r - x t) - Real.pi * (x r - x s) by ring, Real.sin_sub]
 ring
end BoundedGaps.Maynard.CosecantHilbert
end
end
section
open scoped BigOperators
open Set Metric
noncomputable section
private def zj0 (z : UnitAddCircle) : ℝ :=
 AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z
private lemma zbE0 (z : UnitAddCircle) :
  zj0 z ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
 have hz := (AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z).property
 constructor
 ·exact hz.1
 ·dsimp [zj0]
  linarith [hz.2]
private lemma zbo0 (z : UnitAddCircle) :
  (zj0 z : UnitAddCircle) = z := by
 exact AddCircle.coe_equivIco
private lemma zdd0 (z : UnitAddCircle) :
  |zj0 z| ≤ (1 / 2 : ℝ) := by
 rw [abs_le]
 exact ⟨(zbE0 z).1,
  (zbE0 z).2.le⟩
private lemma zde0 (z : UnitAddCircle) :
  ‖z‖ = |zj0 z| := by
 calc
  ‖z‖ = ‖(zj0 z : UnitAddCircle)‖ := by
   rw [zbo0]
  _ = |zj0 z| :=
   (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by
    simpa using zdd0 z)
private lemma zdf0 (a b : UnitAddCircle) :
  dist a b = |zj0 (b - a)| := by
 rw [dist_comm, dist_eq_norm, zde0]
private lemma zdg0
  (a b base : UnitAddCircle) :
  dist a b ≤
   |zj0 (a - base) - zj0 (b - base)| := by
 rw [dist_eq_norm]
 have hcoe :
   ((zj0 (a - base) - zj0 (b - base) : ℝ) :
     UnitAddCircle) = a - b := by
  change (zj0 (a - base) : UnitAddCircle) -
   (zj0 (b - base) : UnitAddCircle) = a - b
  rw [zbo0, zbo0]
  abel
 calc
  ‖a - b‖ =
    ‖((zj0 (a - base) - zj0 (b - base) : ℝ) :
     UnitAddCircle)‖ := by rw [hcoe]
  _ ≤ |zj0 (a - base) - zj0 (b - base)| := by
   change ‖(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
     (zj0 (a - base)) -
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
     (zj0 (b - base))‖ ≤
      |zj0 (a - base) - zj0 (b - base)|
   rw [← map_sub]
   exact QuotientAddGroup.norm_mk_le_norm
private def packingBin {ι : Type*} (y : ι → UnitAddCircle) (i j : ι) (δ : ℝ) : ℕ :=
 ⌊|zj0 (y j - y i)| / δ⌋₊
private def packingKey {ι : Type*} (y : ι → UnitAddCircle) (i : ι) (δ : ℝ)
  (j : {j // j ≠ i}) : ℕ ⊕ ℕ :=
 if 0 ≤ zj0 (y j - y i) then
  Sum.inl (packingBin y i j δ)
 else
  Sum.inr (packingBin y i j δ)
private lemma zdh0 {ι : Type*} [Fintype ι]
  (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
  (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) :
  Function.Injective (packingKey y i δ) := by
 intro a b hab
 by_contra hab'
 have hab_val : (a : ι) ≠ b := fun h => hab' (Subtype.ext h)
 have hsep_ab : δ ≤ dist (y a) (y b) := hsep hab_val
 let ca := zj0 (y a - y i)
 let cb := zj0 (y b - y i)
 have hmetric : dist (y a) (y b) ≤ |ca - cb| := by
  simpa [ca, cb] using zdg0 (y a) (y b) (y i)
 have hfloor_bounds (c : ℝ) :
   ((⌊|c| / δ⌋₊ : ℕ) : ℝ) * δ ≤ |c| ∧
    |c| < (((⌊|c| / δ⌋₊ : ℕ) : ℝ) + 1) * δ := by
  constructor
  ·exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le))
  ·exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|c| / δ))
 by_cases ha : 0 ≤ ca <;> by_cases hb : 0 ≤ cb
 ·have hn : packingBin y i a δ = packingBin y i b δ := by
   simpa [packingKey, ca, cb, ha, hb] using hab
  have hba := hfloor_bounds ca
  have hbb := hfloor_bounds cb
  have hca : |ca| = ca := abs_of_nonneg ha
  have hcb : |cb| = cb := abs_of_nonneg hb
  rw [hca] at hba
  rw [hcb] at hbb
  have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
   exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
    simpa [packingBin, ca, cb] using hn)
  rw [hca, hcb] at hbin
  rw [← hbin] at hbb
  have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
  linarith
 ·exfalso
  simp [packingKey, ca, cb, ha, hb] at hab
 ·exfalso
  simp [packingKey, ca, cb, ha, hb] at hab
 ·have hn : packingBin y i a δ = packingBin y i b δ := by
   simpa [packingKey, ca, cb, ha, hb] using hab
  have hba := hfloor_bounds ca
  have hbb := hfloor_bounds cb
  have hca : |ca| = -ca := abs_of_nonpos (le_of_not_ge ha)
  have hcb : |cb| = -cb := abs_of_nonpos (le_of_not_ge hb)
  rw [hca] at hba
  rw [hcb] at hbb
  have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
   exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
    simpa [packingBin, ca, cb] using hn)
  rw [hca, hcb] at hbin
  rw [← hbin] at hbb
  have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
  linarith
private def zJ0 (δ : ℝ) : ℕ ⊕ ℕ → ℝ :=
 Sum.elim (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
  (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
private lemma zdi0 (n : ℕ) (δ : ℝ) :
  (((n : ℝ) * δ) ^ 2)⁻¹ = (1 / (n : ℝ) ^ 2) / δ ^ 2 := by
 by_cases hn : (n : ℝ) = 0
 ·simp [hn]
 by_cases hδ : δ = 0
 ·simp [hδ]
 field_simp
private lemma zbF0 (δ : ℝ) :
  HasSum (zJ0 δ) (Real.pi ^ 2 / (3 * δ ^ 2)) := by
 have hnat : HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
   ((Real.pi ^ 2 / 6) / δ ^ 2) := hasSum_zeta_two.div_const (δ ^ 2)
 have hsum : HasSum (zJ0 δ)
   ((Real.pi ^ 2 / 6) / δ ^ 2 + (Real.pi ^ 2 / 6) / δ ^ 2) := by
  apply HasSum.sum
  ·change HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
    ((Real.pi ^ 2 / 6) / δ ^ 2)
   exact hnat
  ·change HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
    ((Real.pi ^ 2 / 6) / δ ^ 2)
   exact hnat
 convert hsum using 1
 ring
private lemma zdj0 {ι : Type*} [Fintype ι]
  (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
  (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) (j : {j // j ≠ i}) :
  (dist (y i) (y j) ^ 2)⁻¹ ≤ zJ0 δ (packingKey y i δ j) := by
 let c := zj0 (y j - y i)
 let n := packingBin y i j δ
 have hsep_ij : δ ≤ dist (y i) (y j) := hsep (Ne.symm j.property)
 have hdist_pos : 0 < dist (y i) (y j) := hδ.trans_le hsep_ij
 have hdist : dist (y i) (y j) = |c| := by
  simpa [c] using zdf0 (y i) (y j)
 have hn_le : (n : ℝ) * δ ≤ dist (y i) (y j) := by
  rw [hdist]
  exact (le_div_iff₀ hδ).mp
   (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le) :
    (n : ℝ) ≤ |c| / δ)
 have hratio : 1 ≤ |c| / δ := by
  apply (le_div_iff₀ hδ).2
  simpa [← hdist] using hsep_ij
 have hn_pos : 0 < n := by
  exact Nat.floor_pos.mpr hratio
 have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos (by exact_mod_cast hn_pos) hδ
 have hsquare : ((n : ℝ) * δ) ^ 2 ≤ dist (y i) (y j) ^ 2 :=
  (sq_le_sq₀ hnδ_pos.le (dist_nonneg : 0 ≤ dist (y i) (y j))).2 hn_le
 have hinv : (dist (y i) (y j) ^ 2)⁻¹ ≤ (((n : ℝ) * δ) ^ 2)⁻¹ :=
  inv_anti₀ (sq_pos_of_pos hnδ_pos) hsquare
 rw [zdi0] at hinv
 by_cases hc : 0 ≤ c
 ·simpa [zJ0, packingKey, packingBin, c, n, hc] using hinv
 ·simpa [zJ0, packingKey, packingBin, c, n, hc] using hinv
namespace BoundedGaps.Maynard
lemma zdk0 {ι : Type*} [Fintype ι] [DecidableEq ι]
  (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
  (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) <
   Real.pi ^ 2 / (3 * δ ^ 2) := by
 classical
 have hpair : Pairwise fun j k => δ ≤ dist (y j) (y k) := fun j k hjk => hsep j k hjk
 let J := {j // j ≠ i}
 let f : J → ℝ := fun j => (dist (y i) (y j) ^ 2)⁻¹
 let e : J → ℕ ⊕ ℕ := packingKey y i δ
 let g : ℕ ⊕ ℕ → ℝ := zJ0 δ
 let S : Finset (ℕ ⊕ ℕ) := Finset.univ.image e
 let project : ℕ ⊕ ℕ → ℕ := Sum.elim id id
 let T : Finset ℕ := insert 0 (S.image project)
 obtain ⟨m, hm⟩ := Finset.exists_notMem T
 have hm_zero : m ≠ 0 := by
  intro hm0
  apply hm
  simp [T, hm0]
 let missing : ℕ ⊕ ℕ := Sum.inl m
 have hmissing : missing ∉ S := by
  intro hmem
  apply hm
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  exact ⟨missing, hmem, by simp [project, missing]⟩
 have hmissing_pos : 0 < g missing := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_zero
  simp only [g, missing, zJ0, Sum.elim_inl]
  positivity
 have hsum_le : (∑ j : J, f j) ≤ ∑ j : J, g (e j) := by
  apply Finset.sum_le_sum
  intro j hj
  exact zdj0 y i hδ hpair j
 have hreindex : (∑ j : J, g (e j)) = ∑ k ∈ S, g k := by
  symm
  exact Finset.sum_image (zdh0 y i hδ hpair).injOn
 have hfinite_lt : (∑ k ∈ S, g k) < ∑' k, g k := by
  have hproper : (∑ k ∈ S, g k) < ∑ k ∈ insert missing S, g k := by
   rw [Finset.sum_insert hmissing]
   linarith
  exact hproper.trans_le ((zbF0 δ).summable.sum_le_tsum
   (insert missing S) (by
    intro k hk
    cases k <;>
     simp only [g, zJ0, Sum.elim_inl, Sum.elim_inr] <;> positivity))
 calc
  (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) = ∑ j : J, f j := by
   change (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) =
    ∑ j : {j // j ≠ i}, (dist (y i) (y j) ^ 2)⁻¹
   exact Finset.sum_subtype (p := fun j => j ≠ i)
    (Finset.univ.erase i) (fun j => by simp)
    (fun j => (dist (y i) (y j) ^ 2)⁻¹)
  _ ≤ ∑ j : J, g (e j) := hsum_le
  _ = ∑ k ∈ S, g k := hreindex
  _ < ∑' k, g k := hfinite_lt
  _ = Real.pi ^ 2 / (3 * δ ^ 2) := (zbF0 δ).tsum_eq
lemma zdl0 {ι : Type*} [Fintype ι] [DecidableEq ι]
  (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
  (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) ≤
   Real.pi ^ 2 / (3 * δ ^ 2) :=
 (zdk0 y hδ hsep i).le
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
noncomputable def cosecantPi (x : ℝ) : ℝ :=
 (Real.sin (Real.pi * x))⁻¹
private lemma cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
  Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
 let f : ℝ → ℝ := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y
 have hderiv (y : ℝ) :
   deriv f y = Real.sin y - (y - y ^ 3 / 6) := by
  simp (disch := fun_prop) [f]
  ring
 have hmono : MonotoneOn f (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
  intro y hy
  rw [hderiv]
  exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hy))
 have h := hmono (by simp) ht ht
 norm_num [f] at h
 linarith
private lemma trig_core {t : ℝ} (ht0 : 0 ≤ t)
  (ht : t ≤ Real.pi / 2) :
  t ^ 2 * (1 + 2 * |Real.cos t|) ≤ 3 * Real.sin t ^ 2 := by
 have hcos0 : 0 ≤ Real.cos t :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
   (by linarith [Real.pi_pos]) ht
 rw [abs_of_nonneg hcos0]
 have hcos := cos_le_quartic ht0
 have hsin := Real.sin_ge_sub_cube ht0
 have hsin0 : 0 ≤ Real.sin t :=
  Real.sin_nonneg_of_nonneg_of_le_pi ht0
   (ht.trans (by linarith [Real.pi_pos]))
 have ht_two : t ≤ 2 := by linarith [Real.pi_lt_four]
 have hpoly0 : 0 ≤ t - t ^ 3 / 6 := by
  nlinarith [sq_nonneg t, mul_self_le_mul_self ht0 ht_two]
 have hsq : (t - t ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 := by
  nlinarith
 nlinarith [sq_nonneg t]
private lemma zdm0 (x : ℝ) :
  |Real.sin (Real.pi * x)| =
   Real.sin (Real.pi * ‖(x : UnitAddCircle)‖) := by
 let z : ℝ := x - (round x : ℝ)
 have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
  simp only [z, UnitAddCircle.norm_eq]
 have hzle : |Real.pi * z| ≤ Real.pi := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have := abs_sub_round x
  nlinarith [Real.pi_pos]
 have hlocal : |Real.sin (Real.pi * z)| = Real.sin (Real.pi * |z|) := by
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hzle]
  rw [abs_mul, abs_of_pos Real.pi_pos]
 have hshift := Real.sin_sub_int_mul_pi (Real.pi * x) (round x)
 have habs := congrArg abs hshift
 rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
  simp [z]
  ring] at habs
 have hsign : |((-1 : ℝ) ^ (round x))| = 1 := by
  rw [abs_zpow]
  simp
 rw [abs_mul, hsign, one_mul] at habs
 rw [← habs, hlocal, hzabs]
private lemma zdn0 (x : ℝ) :
  |Real.cos (Real.pi * x)| =
   Real.cos (Real.pi * ‖(x : UnitAddCircle)‖) := by
 let z : ℝ := x - (round x : ℝ)
 have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
  simp only [z, UnitAddCircle.norm_eq]
 have htheta : Real.pi * |z| ≤ Real.pi / 2 := by
  have := abs_sub_round x
  dsimp [z]
  nlinarith [Real.pi_pos]
 have hcos0 : 0 ≤ Real.cos (Real.pi * |z|) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
   (by
    have : 0 ≤ Real.pi * |z| := by positivity
    linarith [Real.pi_pos]) htheta
 have hlocal : |Real.cos (Real.pi * z)| = Real.cos (Real.pi * |z|) := by
  rw [← Real.cos_abs]
  rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hcos0]
 have hshift := Real.cos_sub_int_mul_pi (Real.pi * x) (round x)
 have habs := congrArg abs hshift
 rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
  simp [z]
  ring] at habs
 have hsign : |((-1 : ℝ) ^ (round x))| = 1 := by
  rw [abs_zpow]
  simp
 rw [abs_mul, hsign, one_mul] at habs
 rw [← habs, hlocal, hzabs]
private lemma zdo0
  (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
  cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
   3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
 let d : ℝ := ‖(x : UnitAddCircle)‖
 let t : ℝ := Real.pi * d
 have hd0 : 0 < d := norm_pos_iff.mpr hx
 have hdhalf : d ≤ 1 / 2 := by
  simpa [d] using
   (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
    (x := (x : UnitAddCircle)))
 have ht0 : 0 ≤ t := by positivity
 have ht : t ≤ Real.pi / 2 := by
  dsimp [t]
  nlinarith [Real.pi_pos]
 have hsinpos : 0 < Real.sin t := by
  apply Real.sin_pos_of_pos_of_lt_pi
  ·positivity
  ·linarith [Real.pi_pos]
 have htrig := trig_core ht0 ht
 have hcost0 : 0 ≤ Real.cos t :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
   (by linarith [Real.pi_pos]) ht
 rw [abs_of_nonneg hcost0] at htrig
 have hsinequal : |Real.sin (Real.pi * x)| = Real.sin t := by
  simpa [t, d] using zdm0 x
 have hcosequal : |Real.cos (Real.pi * x)| = Real.cos t := by
  simpa [t, d] using zdn0 x
 have hpi : 0 < Real.pi := Real.pi_pos
 change cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
  3 / (Real.pi ^ 2 * d ^ 2)
 rw [hcosequal]
 simp only [cosecantPi]
 rw [← sq_abs (Real.sin (Real.pi * x))⁻¹, abs_inv, hsinequal]
 rw [inv_pow, inv_mul_eq_div]
 rw [div_le_div_iff₀ (sq_pos_of_pos hsinpos)
  (mul_pos (sq_pos_of_pos hpi) (sq_pos_of_pos hd0))]
 dsimp [t] at htrig
 nlinarith
lemma zdp0
  (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
  cosecantPi x ^ 2 +
    2 * |Real.cot (Real.pi * x) * cosecantPi x| ≤
   3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
 have hfactor := zdo0 x hx
 convert hfactor using 1
 rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
 simp only [cosecantPi]
 rw [abs_mul, abs_mul]
 have habs :
   |(Real.sin (Real.pi * x))⁻¹| * |(Real.sin (Real.pi * x))⁻¹| =
    (Real.sin (Real.pi * x))⁻¹ ^ 2 := by
  rw [← sq, sq_abs]
 rw [mul_assoc, habs]
 ring
end BoundedGaps.Maynard
end
section
open scoped ComplexConjugate
open Finset Metric
noncomputable section
namespace BoundedGaps.Maynard.CosecantHilbert
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma zdq0 (a : ι) (f : ι → ℝ) :
  ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
 rw [Finset.sum_ite]
 simp only [Finset.sum_const_zero, zero_add]
 congr 1
 ext b
 simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ]
 constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩
private lemma zbG0 (f : ι → ι → ℝ) :
  (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
   ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
 simp_rw [zdq0]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro r hr
 apply Finset.sum_congr rfl
 intro s hs
 by_cases h : r = s
 ·subst s
  simp
 ·simp [h, Ne.symm h]
omit [Fintype ι] [DecidableEq ι] in
private lemma zdr0 (x : ι → ℝ) (r s : ι) :
  zc0 x r s = Real.cot (Real.pi * (x r - x s)) := by
 rw [zc0, Real.cot_eq_cos_div_sin, div_eq_mul_inv]
private def zg0 (x : ι → ℝ) (r s : ι) : ℝ :=
 |zc0 x r s * cosecantPi (x r - x s)|
private lemma cosecantPi_neg (a : ℝ) :
  cosecantPi (-a) = -cosecantPi a := by
 rw [cosecantPi, cosecantPi, mul_neg, Real.sin_neg, inv_neg]
omit [Fintype ι] [DecidableEq ι] in
private lemma zds0 (x : ι → ℝ) (r s : ι) :
  zg0 x r s = zg0 x s r := by
 rw [zg0, zg0, zbm0,
  show x s - x r = -(x r - x s) by ring, cosecantPi_neg]
 congr 1
 ring
omit [Fintype ι] [DecidableEq ι] in
private lemma zdt0
  (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
  {r s : ι} (hrs : r ≠ s) :
  cosecantPi (x r - x s) ^ 2 + 2 * zg0 x r s ≤
   3 / (Real.pi ^ 2 *
    dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
 have hpoint := zdp0 (x r - x s)
  (zbh0 x hδ hsep hrs)
 have hnorm : ‖((x r - x s : ℝ) : UnitAddCircle)‖ =
   dist (x r : UnitAddCircle) (x s : UnitAddCircle) := by
  change ‖(x r : UnitAddCircle) - (x s : UnitAddCircle)‖ = _
  rw [dist_eq_norm]
 rw [hnorm] at hpoint
 rw [zg0, zdr0]
 exact hpoint
private lemma zdu0
  (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
  (s : ι) :
  (∑ r ∈ Finset.univ.erase s,
   (cosecantPi (x r - x s) ^ 2 + 2 * zg0 x r s)) ≤
   δ⁻¹ ^ 2 := by
 calc
  (∑ r ∈ Finset.univ.erase s,
   (cosecantPi (x r - x s) ^ 2 + 2 * zg0 x r s)) ≤
    ∑ r ∈ Finset.univ.erase s,
     3 / (Real.pi ^ 2 *
      dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
   apply Finset.sum_le_sum
   intro r hr
   exact zdt0 x hδ hsep (Finset.ne_of_mem_erase hr)
  _ = (3 / Real.pi ^ 2) *
    ∑ r ∈ Finset.univ.erase s,
     (dist (x s : UnitAddCircle) (x r : UnitAddCircle) ^ 2)⁻¹ := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro r hr
   rw [dist_comm (x s : UnitAddCircle) (x r : UnitAddCircle)]
   simp only [div_eq_mul_inv, _root_.mul_inv_rev]
   ring
  _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) := by
   apply mul_le_mul_of_nonneg_left
   ·exact zdl0
     (fun r => (x r : UnitAddCircle)) hδ hsep s
   ·positivity
  _ = δ⁻¹ ^ 2 := by
   field_simp [ne_of_gt Real.pi_pos, hδ.ne']
private lemma zdv0 (x : ι → ℝ) (u : ι → ℂ) :
  (zA0 x u).re =
   ∑ r, ∑ s ∈ Finset.univ.erase r,
    ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
 rw [zA0, Complex.re_sum]
 apply Finset.sum_congr rfl
 intro r hr
 rw [Complex.re_sum]
 apply Finset.sum_congr rfl
 intro s hs
 rw [show star (u s) * u s = (‖u s‖ ^ 2 : ℂ) by
  exact RCLike.conj_mul (u s)]
 rw [cosecantPi]
 norm_cast
private lemma zdw0 (x : ι → ℝ) (u : ι → ℂ) :
  (zm0 x u).re ≤
   ∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ * ‖u r‖ * zg0 x r s := by
 rw [zm0, Complex.re_sum]
 apply Finset.sum_le_sum
 intro s hs
 rw [Complex.re_sum]
 apply Finset.sum_le_sum
 intro r hr
 apply (Complex.re_le_norm _).trans_eq
 simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
 rw [zg0, cosecantPi, zc0, abs_mul]
 simp only [abs_mul]
 ring
private lemma zdx0
  (x : ι → ℝ) (u : ι → ℂ) :
  2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
   ‖u s‖ * ‖u r‖ * zg0 x r s) ≤
   2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * zg0 x r s) := by
 let D := ∑ s, ∑ r ∈ Finset.univ.erase s,
  ‖u s‖ ^ 2 * zg0 x r s
 have hyoung :
   2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ * ‖u r‖ * zg0 x r s) ≤
    ∑ s, ∑ r ∈ Finset.univ.erase s,
     (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * zg0 x r s := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  calc
   2 * (‖u s‖ * ‖u r‖ * zg0 x r s) =
     (2 * ‖u s‖ * ‖u r‖) * zg0 x r s := by ring
   _ ≤ (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * zg0 x r s :=
    mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (abs_nonneg _)
 have hswap :
   (∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u r‖ ^ 2 * zg0 x r s) = D := by
  calc
   (∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u r‖ ^ 2 * zg0 x r s) =
     ∑ r, ∑ s ∈ Finset.univ.erase r,
      ‖u r‖ ^ 2 * zg0 x r s :=
    zbG0
     (fun r s => ‖u r‖ ^ 2 * zg0 x r s)
   _ = D := by
    dsimp [D]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    rw [zds0]
 calc
  2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
   ‖u s‖ * ‖u r‖ * zg0 x r s) ≤
    ∑ s, ∑ r ∈ Finset.univ.erase s,
     (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * zg0 x r s := hyoung
  _ = D + D := by
   simp_rw [add_mul, Finset.sum_add_distrib]
   rw [hswap]
  _ = 2 * D := by ring
  _ = 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * zg0 x r s) := rfl
private lemma zdy0
  (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
  (u : ι → ℂ) (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
  (zA0 x u).re + 2 * (zm0 x u).re ≤
   δ⁻¹ ^ 2 := by
 have hS1 : (zA0 x u).re =
   ∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
  rw [zdv0]
  exact (zbG0
   (fun r s => ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2)).symm
 have hS5 : 2 * (zm0 x u).re ≤
   2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * zg0 x r s) := by
  calc
   2 * (zm0 x u).re ≤
     2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * zg0 x r s) :=
    mul_le_mul_of_nonneg_left (zdw0 x u) (by norm_num)
   _ ≤ 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
     ‖u s‖ ^ 2 * zg0 x r s) :=
    zdx0 x u
 calc
  (zA0 x u).re + 2 * (zm0 x u).re ≤
    (zA0 x u).re +
     2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ ^ 2 * zg0 x r s) :=
   add_le_add_right hS5 _
  _ = ∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 *
     (cosecantPi (x r - x s) ^ 2 + 2 * zg0 x r s) := by
   rw [hS1]
   simp_rw [mul_add, Finset.sum_add_distrib]
   rw [Finset.mul_sum]
   simp_rw [Finset.mul_sum]
   ring_nf
  _ ≤ ∑ s, ‖u s‖ ^ 2 * δ⁻¹ ^ 2 := by
   apply Finset.sum_le_sum
   intro s hs
   calc
    (∑ r ∈ Finset.univ.erase s,
     ‖u s‖ ^ 2 *
      (cosecantPi (x r - x s) ^ 2 + 2 * zg0 x r s)) =
      ‖u s‖ ^ 2 *
       ∑ r ∈ Finset.univ.erase s,
        (cosecantPi (x r - x s) ^ 2 +
         2 * zg0 x r s) := by
     rw [Finset.mul_sum]
    _ ≤ ‖u s‖ ^ 2 * δ⁻¹ ^ 2 :=
     mul_le_mul_of_nonneg_left
      (zdu0 x hδ hsep s)
      (sq_nonneg ‖u s‖)
  _ = δ⁻¹ ^ 2 := by
   rw [← Finset.sum_mul, hnorm, one_mul]
lemma zdz0
  (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
  (u : ι → ℂ) (μ : ℝ)
  (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
  (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
  μ ^ 2 ≤ δ⁻¹ ^ 2 := by
 rw [zdb0 x u μ
  (zdc0 x hδ hsep) hu hnorm]
 exact zdy0 x hδ hsep u hnorm
lemma zdA0
  (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
  (u : ι → ℂ) :
  ‖zs0 x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
 apply zcX0 x hδ
 intro μ v hv hnorm
 exact zdz0 x hδ hsep v μ hv hnorm
end BoundedGaps.Maynard.CosecantHilbert
end
end
section
open scoped BigOperators
open Metric
noncomputable section
namespace BoundedGaps.Maynard
lemma zbH0
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
  (u : ι → ℂ) :
  ‖zs0 x u‖ ≤ δ⁻¹ * ∑ r, ‖u r‖ ^ 2 :=
 CosecantHilbert.zdA0 x hδ hsep u
end BoundedGaps.Maynard
end
end
section
open scoped BigOperators ComplexConjugate
namespace BoundedGaps.Maynard.AdditiveLargeSieve
private lemma zdB0 (s : Finset ι) (a b : ι → ℂ) :
  ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
   (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
 have hnorm :
   ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
  calc
   _ ≤ ∑ i ∈ s, ‖a i * b i‖ := norm_sum_le _ _
   _ = ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by simp_rw [Complex.norm_mul]
 calc
  ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
    (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 := by
   exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i)))).mpr hnorm
  _ ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 :=
   Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)
private lemma zdC0 (z : ℂ) :
  ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
 rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
 rfl
private def transposeSum
  (s : Finset ι) (C : ι → κ → ℂ) (v : ι → ℂ) (n : κ) : ℂ :=
 ∑ r ∈ s, C r n * v r
private def matrixSum
  (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) (r : ι) : ℂ :=
 ∑ n ∈ t, C r n * w n
private lemma energy_nonneg (s : Finset ι) (f : ι → ℂ) :
  0 ≤ ∑ i ∈ s, ‖f i‖ ^ 2 :=
 Finset.sum_nonneg fun i _ => sq_nonneg ‖f i‖
private lemma zdD0
  (s : Finset ι) (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) :
  (((∑ r ∈ s, ‖matrixSum t C w r‖ ^ 2 : ℝ) : ℂ)) =
   ∑ n ∈ t, w n * ∑ r ∈ s, C r n * star (matrixSum t C w r) := by
 calc
  (((∑ r ∈ s, ‖matrixSum t C w r‖ ^ 2 : ℝ) : ℂ)) =
    ∑ r ∈ s, star (matrixSum t C w r) * matrixSum t C w r := by
   rw [Complex.ofReal_sum]
   apply Finset.sum_congr rfl
   intro r _
   exact zdC0 _
  _ = ∑ r ∈ s, ∑ n ∈ t,
     star (matrixSum t C w r) * (C r n * w n) := by
   simp_rw [matrixSum, Finset.mul_sum]
  _ = ∑ n ∈ t, ∑ r ∈ s,
     star (matrixSum t C w r) * (C r n * w n) := by
   rw [Finset.sum_comm]
  _ = ∑ n ∈ t, ∑ r ∈ s,
     w n * (C r n * star (matrixSum t C w r)) := by
   apply Finset.sum_congr rfl
   intro n _
   apply Finset.sum_congr rfl
   intro r _
   ring
  _ = ∑ n ∈ t, w n * ∑ r ∈ s,
     C r n * star (matrixSum t C w r) := by
   simp_rw [Finset.mul_sum]
lemma zdE0
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  (C : ι → κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
  (hdual : ∀ v : ι → ℂ,
   (∑ n, ‖∑ r, C r n * v r‖ ^ 2) ≤
    A * ∑ r, ‖v r‖ ^ 2)
  (w : κ → ℂ) :
  (∑ r, ‖∑ n, C r n * w n‖ ^ 2) ≤
   A * ∑ n, ‖w n‖ ^ 2 := by
 let z : ι → ℂ := matrixSum Finset.univ C w
 let v : ι → ℂ := fun r => star (z r)
 let L : ℝ := ∑ r, ‖z r‖ ^ 2
 let W : ℝ := ∑ n, ‖w n‖ ^ 2
 let R : ℝ := ∑ n, ‖transposeSum Finset.univ C v n‖ ^ 2
 have hL : 0 ≤ L := energy_nonneg Finset.univ z
 have hW : 0 ≤ W := energy_nonneg Finset.univ w
 have hpair : (L : ℂ) = ∑ n, w n * transposeSum Finset.univ C v n := by
  dsimp only [L, v, z, transposeSum]
  rw [zdD0]
 have hcs : L ^ 2 ≤ W * R := by
  calc
   L ^ 2 = ‖(L : ℂ)‖ ^ 2 := by rw [Complex.norm_of_nonneg hL]
   _ = ‖∑ n, w n * transposeSum Finset.univ C v n‖ ^ 2 := by rw [hpair]
   _ ≤ W * R := zdB0 Finset.univ w
    (transposeSum Finset.univ C v)
 have hR : R ≤ A * L := by
  calc
   R ≤ A * ∑ r, ‖v r‖ ^ 2 := by
    dsimp only [R, transposeSum]
    exact hdual v
   _ = A * L := by
    dsimp only [L, v]
    rw [Complex.star_def]
    simp only [Complex.norm_conj]
 have hsq : L ^ 2 ≤ (A * W) * L := by
  calc
   L ^ 2 ≤ W * R := hcs
   _ ≤ W * (A * L) := mul_le_mul_of_nonneg_left hR hW
   _ = (A * W) * L := by ring
 have hmain : L ≤ A * W := by
  rcases hL.eq_or_lt with hLzero | hLpos
  ·rw [← hLzero]
   exact mul_nonneg hA hW
  ·rw [← mul_le_mul_iff_right₀ hLpos]
   simpa only [pow_two, mul_assoc, mul_comm] using hsq
 simpa only [L, W, z, matrixSum] using hmain
end BoundedGaps.Maynard.AdditiveLargeSieve
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
abbrev zC0 (Q : ℕ) :=
 {q : ℕ // q ∈ Finset.Icc 1 Q}
abbrev zy0 (Q : ℕ) :=
 Σ q : zC0 Q, (ZMod q.1)ˣ
noncomputable instance zgL0 (Q : ℕ) :
  Fintype (zy0 Q) := Fintype.ofFinite _
instance zgM0 {Q : ℕ}
  (q : zC0 Q) : NeZero q.1 := ⟨by
 have hq := q.2
 simp only [Finset.mem_Icc] at hq
 omega⟩
noncomputable def ze0 {Q : ℕ}
  (x : zy0 Q) : UnitAddCircle :=
 ZMod.toAddCircle (x.2 : ZMod x.1.1)
noncomputable def zq0 : AddChar UnitAddCircle ℂ :=
 Circle.coeHom.compAddChar AddCircle.toCircle_addChar
lemma zdF0
  {Q : ℕ} (x : zy0 Q) (n : ℕ) :
  zq0 (n • ze0 x) =
   ZMod.stdAddChar ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
 calc
  zq0 (n • ze0 x) =
    zq0 (ze0 x) ^ n :=
   AddChar.map_nsmul_eq_pow _ _ _
  _ = ZMod.stdAddChar (x.2 : ZMod x.1.1) ^ n := by
   rfl
  _ = ZMod.stdAddChar (n • (x.2 : ZMod x.1.1)) := by
   rw [AddChar.map_nsmul_eq_pow]
  _ = ZMod.stdAddChar
    ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
   congr 1
   simp [nsmul_eq_mul, mul_comm]
private lemma zbI0 {q : ℕ} [NeZero q]
  (u : (ZMod q)ˣ) :
  addOrderOf (u : ZMod q) = q := by
 rw [← ZMod.natCast_zmod_val (u : ZMod q)]
 rw [ZMod.addOrderOf_coe (u : ZMod q).val (NeZero.ne q)]
 have hu := ZMod.val_coe_unit_coprime u
 rw [Nat.gcd_comm, hu.gcd_eq_one, Nat.div_one]
lemma zbi0 {Q : ℕ}
  (x : zy0 Q) :
  addOrderOf (ze0 x) = x.1.1 := by
 apply Nat.dvd_antisymm
 ·rw [← zbI0 x.2]
  exact addOrderOf_map_dvd ZMod.toAddCircle (x.2 : ZMod x.1.1)
 ·rw [← zbI0 x.2,
   addOrderOf_dvd_iff_nsmul_eq_zero]
  apply ZMod.toAddCircle_injective x.1.1
  rw [AddMonoidHom.map_nsmul, map_zero]
  rw [show ZMod.toAddCircle (x.2 : ZMod x.1.1) =
   ze0 x by rfl]
  rw [addOrderOf_nsmul_eq_zero]
lemma zdG0 {Q : ℕ} :
  Function.Injective
   (ze0 : zy0 Q → UnitAddCircle) := by
 intro x y hxy
 have hq : x.1.1 = y.1.1 := by
  rw [← zbi0 x,
   ← zbi0 y, hxy]
 rcases x with ⟨q, u⟩
 rcases y with ⟨r, v⟩
 have hqr : q = r := Subtype.ext hq
 subst r
 have huv : u = v := by
  apply Units.ext
  apply ZMod.toAddCircle_injective q.1
  exact hxy
 subst v
 exact Sigma.ext_iff.mpr ⟨rfl, HEq.rfl⟩
lemma zdH0
  {Q : ℕ} {x y : zy0 Q} (hxy : x ≠ y) :
  (1 : ℝ) / (Q : ℝ) ^ 2 ≤
   dist (ze0 x) (ze0 y) := by
 have hxq := x.1.2
 have hyq := y.1.2
 simp only [Finset.mem_Icc] at hxq hyq
 have hQ : 0 < Q := by omega
 have hxzero : x.1.1 • ze0 x = 0 := by
  rw [← zbi0 x, addOrderOf_nsmul_eq_zero]
 have hyzero : y.1.1 • ze0 y = 0 := by
  rw [← zbi0 y, addOrderOf_nsmul_eq_zero]
 have hproduct :
   (x.1.1 * y.1.1) •
     (ze0 x - ze0 y) = 0 := by
  rw [nsmul_sub]
  rw [mul_nsmul, hxzero, nsmul_zero]
  rw [mul_comm, mul_nsmul, hyzero, nsmul_zero, sub_zero]
 have hproduct_pos : 0 < x.1.1 * y.1.1 := Nat.mul_pos hxq.1 hyq.1
 have hfinite :
   IsOfFinAddOrder (ze0 x - ze0 y) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr
   ⟨x.1.1 * y.1.1, hproduct_pos, hproduct⟩
 have hdiff : ze0 x - ze0 y ≠ 0 :=
  sub_ne_zero.mpr (zdG0.ne hxy)
 have horder :
   addOrderOf (ze0 x - ze0 y) ≤
    x.1.1 * y.1.1 :=
  addOrderOf_le_of_nsmul_eq_zero hproduct_pos hproduct
 have hunit :
   (1 : ℝ) ≤
    (addOrderOf
     (ze0 x - ze0 y) : ℝ) *
     ‖ze0 x - ze0 y‖ := by
  simpa [nsmul_eq_mul] using
   AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
 rw [dist_eq_norm]
 rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hQ))]
 calc
  (1 : ℝ) ≤
    (addOrderOf
     (ze0 x - ze0 y) : ℝ) *
     ‖ze0 x - ze0 y‖ := hunit
  _ ≤ ((x.1.1 * y.1.1 : ℕ) : ℝ) *
     ‖ze0 x - ze0 y‖ := by
   gcongr
  _ ≤ (Q : ℝ) ^ 2 *
     ‖ze0 x - ze0 y‖ := by
   apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
   norm_cast
   nlinarith
  _ = ‖ze0 x - ze0 y‖ *
     (Q : ℝ) ^ 2 := by ring
end
end BoundedGaps.Maynard
end
section
open scoped BigOperators
noncomputable section
namespace BoundedGaps.Maynard.AdditiveLargeSieve
private noncomputable def phase_m14 (x : ℝ) : ℂ :=
 Complex.exp (2 * Real.pi * Complex.I * x)
private lemma phase_nat_mul (x : ℝ) (n : ℕ) :
  phase_m14 ((n : ℝ) * x) = phase_m14 x ^ n := by
 rw [phase_m14, phase_m14, ← Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
private lemma phase_add (x y : ℝ) :
  phase_m14 (x + y) = phase_m14 x * phase_m14 y := by
 rw [phase_m14, phase_m14, phase_m14, ← Complex.exp_add]
 congr 1
 push_cast
 ring
private lemma sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero_m14 (t : ℝ)
  (ht : (t : UnitAddCircle) ≠ 0) :
  Real.sin (Real.pi * t) ≠ 0 := by
 rw [Real.sin_ne_zero_iff]
 intro n hn
 apply ht
 rw [AddCircle.coe_eq_zero_iff]
 refine ⟨n, ?_⟩
 have hnt : (n : ℝ) = t := by
  nlinarith [Real.pi_pos]
 simpa [zsmul_eq_mul] using hnt
private lemma zbJ0 (t : ℝ) :
  (1 - phase_m14 t) * Complex.I =
   2 * phase_m14 (t / 2) * (Real.sin (Real.pi * t) : ℂ) := by
 rw [show phase_m14 t = phase_m14 (t / 2 + t / 2) by congr 1; ring,
  phase_add]
 simp only [phase_m14]
 have hhalf : Complex.exp (2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ)) =
   Complex.exp (Real.pi * Complex.I * t) := by
  congr 1
  push_cast
  ring
 rw [hhalf]
 rw [Complex.ofReal_sin]
 rw [show ((Real.pi * t : ℝ) : ℂ) =
   (Real.pi : ℂ) * (t : ℂ) by push_cast; rfl]
 change (1 - Complex.exp (Real.pi * Complex.I * t) *
   Complex.exp (Real.pi * Complex.I * t)) * Complex.I =
  2 * Complex.exp (Real.pi * Complex.I * t) *
   (Complex.sin (Real.pi * t) : ℂ)
 rw [Complex.sin]
 have hcancel :
   Complex.exp (Real.pi * Complex.I * t) *
     Complex.exp (-(Real.pi * Complex.I * t)) = 1 := by
  rw [← Complex.exp_add]
  simp
 ring_nf
 rw [show Complex.I * Complex.exp (Real.pi * Complex.I * t) *
   Complex.exp (-(Real.pi * Complex.I * t)) = Complex.I by
    rw [mul_assoc, hcancel, mul_one]]
private lemma zdI0 (n : ℕ) (t : ℝ) :
  BoundedGaps.Maynard.zq0
    (n • (t : UnitAddCircle)) = phase_m14 ((n : ℝ) * t) := by
 rw [AddChar.map_nsmul_eq_pow, phase_nat_mul]
 congr 1
 rw [BoundedGaps.Maynard.zq0]
 change ((AddCircle.toCircle (t : UnitAddCircle) : Circle) : ℂ) = phase_m14 t
 rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
 simp only [phase_m14]
 congr 1
 push_cast
 ring
private lemma zbK0 (t : ℝ)
  (ht : (t : UnitAddCircle) ≠ 0) : phase_m14 t ≠ 1 := by
 intro hphase
 have hzero : (1 - phase_m14 t) * Complex.I = 0 := by rw [hphase]; ring
 have hzero' :
   2 * phase_m14 (t / 2) * (Real.sin (Real.pi * t) : ℂ) = 0 := by
  rw [← zbJ0]
  exact hzero
 have hsinC : (Real.sin (Real.pi * t) : ℂ) = 0 :=
  (mul_eq_zero.mp hzero').resolve_left
   (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
 exact sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero_m14 t ht
  (Complex.ofReal_eq_zero.mp hsinC)
private lemma zdJ0
  {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m0 N : ℕ) :
  (∑ n ∈ Finset.Ioc m0 (m0 + N), f n) =
   ∑ k ∈ Finset.range N, f (m0 + k + 1) := by
 induction N with
 | zero => simp
 | succ N ih =>
   rw [show m0 + (N + 1) = (m0 + N) + 1 by omega,
    Finset.sum_Ioc_succ_top (by omega) f, ih, Finset.sum_range_succ]
private lemma sum_phase_Ioc (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0)
  (m0 N : ℕ) :
  (∑ n ∈ Finset.Ioc m0 (m0 + N),
   phase_m14 ((n : ℝ) * t)) =
   phase_m14 (((m0 : ℝ) + 1) * t) *
    ((1 - phase_m14 ((N : ℝ) * t)) / (1 - phase_m14 t)) := by
 rw [zdJ0]
 have hterm (k : ℕ) :
   phase_m14 (((m0 + k + 1 : ℕ) : ℝ) * t) =
    phase_m14 (((m0 : ℝ) + 1) * t) * phase_m14 t ^ k := by
  have harg : (((m0 + k + 1 : ℕ) : ℝ) * t) =
    (((m0 : ℝ) + 1) * t) + ((k : ℝ) * t) := by
   push_cast
   ring
  rw [harg, phase_add, phase_nat_mul]
 simp_rw [hterm]
 rw [← Finset.mul_sum, geom_sum_eq
  (zbK0 t ht)]
 rw [phase_nat_mul]
 congr 1
 rw [show phase_m14 t - 1 = -(1 - phase_m14 t) by ring, div_neg]
 ring
private lemma zbL0 (a t : ℝ) :
  phase_m14 ((a + 1) * t) =
   phase_m14 ((a + 1 / 2) * t) * phase_m14 (t / 2) := by
 rw [show (a + 1) * t = (a + 1 / 2) * t + t / 2 by ring,
  phase_add]
private lemma zdK0 (a t : ℝ) (N : ℕ) :
  phase_m14 ((a + 1) * t) * phase_m14 ((N : ℝ) * t) =
   phase_m14 (((a + (N : ℝ)) + 1) * t) := by
 rw [← phase_add]
 congr 1
 ring
private lemma zdL0 {H Z s : ℂ}
  (hden : (1 - Z) * Complex.I = 2 * H * s)
  (hZ : Z ≠ 1) (hs : s ≠ 0) :
  H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ := by
 field_simp [sub_ne_zero.mpr hZ, hs]
 calc
  H * 2 * s = 2 * H * s := by ring
  _ = (1 - Z) * Complex.I := hden.symm
lemma zdM0
  (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
  (∑ n ∈ Finset.Ioc m0 (m0 + N),
   BoundedGaps.Maynard.zq0 (n • (t : UnitAddCircle))) =
   Complex.I / 2 *
    (Complex.exp (2 * Real.pi * Complex.I *
     (((m0 : ℝ) + 1 / 2) * t)) -
     Complex.exp (2 * Real.pi * Complex.I *
     ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
    (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
 calc
  (∑ n ∈ Finset.Ioc m0 (m0 + N),
    BoundedGaps.Maynard.zq0
     (n • (t : UnitAddCircle))) =
    ∑ n ∈ Finset.Ioc m0 (m0 + N), phase_m14 ((n : ℝ) * t) := by
   apply Finset.sum_congr rfl
   intro n hn
   exact zdI0 n t
  _ = phase_m14 (((m0 : ℝ) + 1) * t) *
    ((1 - phase_m14 ((N : ℝ) * t)) / (1 - phase_m14 t)) :=
   sum_phase_Ioc t ht m0 N
  _ = Complex.I / 2 *
    (Complex.exp (2 * Real.pi * Complex.I *
     (((m0 : ℝ) + 1 / 2) * t)) -
     Complex.exp (2 * Real.pi * Complex.I *
     ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
    (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
   let A : ℂ := phase_m14 (((m0 : ℝ) + 1 / 2) * t)
   let B : ℂ := phase_m14 ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)
   let H : ℂ := phase_m14 (t / 2)
   let Z : ℂ := phase_m14 t
   let s : ℂ := (Real.sin (Real.pi * t) : ℂ)
   have hstart : phase_m14 (((m0 : ℝ) + 1) * t) = A * H := by
    dsimp [A, H]
    exact zbL0 (m0 : ℝ) t
   have hend : phase_m14 (((m0 : ℝ) + 1) * t) *
     phase_m14 ((N : ℝ) * t) = B * H := by
    have h₁ := zdK0 (m0 : ℝ) t N
    have h₂ := zbL0 (((m0 + N : ℕ) : ℝ)) t
    dsimp [B, H]
    calc
     _ = phase_m14 (((m0 : ℝ) + (N : ℝ) + 1) * t) := h₁
     _ = phase_m14 ((((m0 + N : ℕ) : ℝ) + 1) * t) := by
      congr 1
      push_cast
      ring
     _ = _ := h₂
   have hnum : phase_m14 (((m0 : ℝ) + 1) * t) *
     (1 - phase_m14 ((N : ℝ) * t)) = (A - B) * H := by
    calc
     _ = phase_m14 (((m0 : ℝ) + 1) * t) -
       phase_m14 (((m0 : ℝ) + 1) * t) * phase_m14 ((N : ℝ) * t) := by ring
     _ = A * H - phase_m14 (((m0 : ℝ) + 1) * t) *
       phase_m14 ((N : ℝ) * t) := by rw [hstart]
     _ = A * H - B * H := by rw [hend]
     _ = (A - B) * H := by ring
   have hden : (1 - Z) * Complex.I = 2 * H * s := by
    dsimp [Z, H, s]
    exact zbJ0 t
   have hratio : H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ :=
    zdL0 hden
     (zbK0 t ht)
     (Complex.ofReal_ne_zero.mpr
      (sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero_m14 t ht))
   dsimp [A, B, H, Z, s] at hnum hratio ⊢
   calc
    phase_m14 (((m0 : ℝ) + 1) * t) *
      ((1 - phase_m14 ((N : ℝ) * t)) / (1 - phase_m14 t)) =
      (phase_m14 (((m0 : ℝ) + 1) * t) *
       (1 - phase_m14 ((N : ℝ) * t))) * (1 - phase_m14 t)⁻¹ := by
        rw [div_eq_mul_inv]
        ring
    _ = ((phase_m14 (((m0 : ℝ) + 1 / 2) * t) -
       phase_m14 ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
       phase_m14 (t / 2)) * (1 - phase_m14 t)⁻¹ := by rw [hnum]
    _ = (Complex.I / 2) *
       (phase_m14 (((m0 : ℝ) + 1 / 2) * t) -
        phase_m14 ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
       (Real.sin (Real.pi * t) : ℂ)⁻¹ := by
        rw [show ((phase_m14 (((m0 : ℝ) + 1 / 2) * t) -
          phase_m14 ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
          phase_m14 (t / 2)) * (1 - phase_m14 t)⁻¹ =
         (phase_m14 (((m0 : ℝ) + 1 / 2) * t) -
          phase_m14 ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
          (phase_m14 (t / 2) * (1 - phase_m14 t)⁻¹) by ring]
        rw [hratio]
        ring
    _ = _ := by
     simp only [phase_m14]
     push_cast
     ring
end BoundedGaps.Maynard.AdditiveLargeSieve
end
end
section
open scoped BigOperators ComplexConjugate
open Metric
namespace BoundedGaps.Maynard
noncomputable section
open AdditiveLargeSieve
private noncomputable def phase_m15 (x : ℝ) : ℂ :=
 Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
private def lift (x : UnitAddCircle) : ℝ :=
 AddCircle.equivIco 1 (0 : ℝ) x
private lemma coe_lift (x : UnitAddCircle) : (lift x : UnitAddCircle) = x := by
 exact AddCircle.coe_equivIco
private lemma phase_norm (x : ℝ) : ‖phase_m15 x‖ = 1 := by
 rw [phase_m15]
 exact Complex.norm_exp_ofReal_mul_I _
private lemma char_coe_phase (x : ℝ) (n : ℕ) :
  zq0 (n • (x : UnitAddCircle)) = phase_m15 ((n : ℝ) * x) := by
 unfold zq0 phase_m15
 change Circle.coeHom (AddCircle.toCircle (n • (x : UnitAddCircle))) = _
 rw [AddCircle.toCircle_nsmul, map_pow, AddCircle.toCircle_apply_mk]
 rw [show Circle.coeHom (Circle.exp (2 * Real.pi / 1 * x)) =
   Complex.exp ((2 * Real.pi / 1 * x : ℝ) * Complex.I) by rfl]
 rw [← Complex.exp_nat_mul]
 congr 1
 push_cast
 ring_nf
private lemma zdN0 (x : UnitAddCircle) (n : ℕ) :
  zq0 (n • x) = phase_m15 ((n : ℝ) * lift x) := by
 calc
  zq0 (n • x) =
    zq0 (n • (lift x : UnitAddCircle)) := by
   rw [coe_lift]
  _ = phase_m15 ((n : ℝ) * lift x) := char_coe_phase (lift x) n
private lemma zbp0 (a x y : ℝ) :
  phase_m15 (a * (x - y)) = phase_m15 (a * x) * star (phase_m15 (a * y)) := by
 unfold phase_m15
 simp only [Complex.star_def]
 rw [← Complex.exp_conj, ← Complex.exp_add]
 congr 1
 push_cast
 simp [Complex.conj_ofReal, Complex.conj_I]
 rw [show (starRingEnd ℂ) (2 : ℂ) = 2 by
  rw [map_ofNat]]
 ring_nf
private lemma zdO0
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
  (((∑ n ∈ S, ‖∑ r, phase_m15 ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
   ∑ r, ∑ s,
    v r * star (v s) *
     ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s)) := by
 calc
  (((∑ n ∈ S, ‖∑ r, phase_m15 ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
    ∑ n ∈ S,
     (∑ r, phase_m15 ((n : ℝ) * y r) * v r) *
      star (∑ s, phase_m15 ((n : ℝ) * y s) * v s) := by
   rw [Complex.ofReal_sum]
   apply Finset.sum_congr rfl
   intro n _
   rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
   rw [Complex.star_def]
   ring
  _ = ∑ n ∈ S, ∑ r, ∑ s,
     (phase_m15 ((n : ℝ) * y r) * v r) *
      star (phase_m15 ((n : ℝ) * y s) * v s) := by
   simp only [Complex.star_def, map_sum, star_mul]
   simp_rw [Finset.mul_sum, Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro n _
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro r _
   apply Finset.sum_congr rfl
   intro s _
   simp only [map_mul]
   ring
  _ = ∑ r, ∑ s,
     v r * star (v s) *
      ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s)) := by
   simp only [Complex.star_def]
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro r _
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro s _
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro n _
   simp only [map_mul]
   have hphase := zbp0 (n : ℝ) (y r) (y s)
   simp only [Complex.star_def] at hphase
   calc
    phase_m15 ((n : ℝ) * y r) * v r *
      ((starRingEnd ℂ) (phase_m15 ((n : ℝ) * y s)) *
       (starRingEnd ℂ) (v s)) =
      (phase_m15 ((n : ℝ) * y r) *
       (starRingEnd ℂ) (phase_m15 ((n : ℝ) * y s))) *
       (v r * (starRingEnd ℂ) (v s)) := by ring
    _ = phase_m15 ((n : ℝ) * (y r - y s)) *
       (v r * (starRingEnd ℂ) (v s)) := by rw [← hphase]
    _ = v r * (starRingEnd ℂ) (v s) *
       phase_m15 ((n : ℝ) * (y r - y s)) := by ring
private lemma sum_phase_diag (S : Finset ℕ) (y : ℝ) :
  ∑ n ∈ S, phase_m15 ((n : ℝ) * (y - y)) = (S.card : ℂ) := by
 simp [phase_m15]
private lemma zdP0
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
  (((∑ n ∈ S, ‖∑ r, phase_m15 ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
   ((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) +
    ∑ r, ∑ s ∈ Finset.univ.erase r,
     v r * star (v s) *
      ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s)) := by
 rw [zdO0 S y v]
 calc
  (∑ r, ∑ s,
    v r * star (v s) *
     ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s))) =
    ∑ r, (v r * star (v r) *
      ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y r)) +
     ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
       ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s))) := by
   apply Finset.sum_congr rfl
   intro r _
   rw [add_comm]
   exact (Finset.sum_erase_add Finset.univ
    (fun s => v r * star (v s) *
     ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s)))
    (Finset.mem_univ r)).symm
  _ = ∑ r, (((S.card : ℝ) * ‖v r‖ ^ 2 : ℝ) : ℂ) +
     ∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
       ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s)) := by
   rw [Finset.sum_add_distrib]
   apply congrArg (fun z : ℂ => z + _)
   apply Finset.sum_congr rfl
   intro r _
   rw [sum_phase_diag]
   simp only [Complex.star_def, RCLike.mul_conj]
   push_cast
   exact mul_comm _ _
  _ = (((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) +
     ∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
       ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s)) := by
   congr 1
   push_cast
   rw [Finset.mul_sum]
private lemma zdQ0
  (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
  (∑ n ∈ Finset.Ioc m0 (m0 + N), phase_m15 ((n : ℝ) * t)) =
   Complex.I / 2 *
    (phase_m15 (((m0 : ℝ) + 1 / 2) * t) -
     phase_m15 ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
    (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
 calc
  (∑ n ∈ Finset.Ioc m0 (m0 + N), phase_m15 ((n : ℝ) * t)) =
    ∑ n ∈ Finset.Ioc m0 (m0 + N),
     zq0 (n • (t : UnitAddCircle)) := by
   apply Finset.sum_congr rfl
   intro n _
   exact (char_coe_phase t n).symm
  _ = Complex.I / 2 *
    (Complex.exp (2 * Real.pi * Complex.I *
     (((m0 : ℝ) + 1 / 2) * t)) -
     Complex.exp (2 * Real.pi * Complex.I *
     ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
    (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) :=
   zdM0 t ht m0 N
  _ = _ := by
   simp only [phase_m15]
   congr 3 <;> push_cast <;> ring_nf
private lemma zdR0
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (y : ι → ℝ) (v : ι → ℂ)
  (hneq : ∀ r s, r ≠ s →
   ((y r - y s : ℝ) : UnitAddCircle) ≠ 0)
  (m0 N : ℕ) :
  (∑ r, ∑ s ∈ Finset.univ.erase r,
   v r * star (v s) *
    ∑ n ∈ Finset.Ioc m0 (m0 + N),
     phase_m15 ((n : ℝ) * (y r - y s))) =
   Complex.I / 2 *
    (zs0 y
      (fun r => v r * phase_m15 (((m0 : ℝ) + 1 / 2) * y r)) -
     zs0 y
      (fun r => v r *
       phase_m15 ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r))) := by
 rw [zs0, zs0]
 rw [← Finset.sum_sub_distrib, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro r _
 rw [← Finset.sum_sub_distrib, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro s hs
 have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
 rw [zdQ0 (y r - y s) (hneq r s hrs)]
 rw [zbp0, zbp0]
 simp only [star_mul']
 ring
private lemma zbM0
  {ι : Type*} [Fintype ι]
  (a : ℝ) (y : ι → ℝ) (v : ι → ℂ) :
  (∑ r, ‖v r * phase_m15 (a * y r)‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
 apply Finset.sum_congr rfl
 intro r _
 rw [Complex.norm_mul, phase_norm, mul_one]
private lemma zdS0
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
  (v : ι → ℂ) (m0 N : ℕ) :
  ‖∑ r, ∑ s ∈ Finset.univ.erase r,
   v r * star (v s) *
    ∑ n ∈ Finset.Ioc m0 (m0 + N),
     phase_m15 ((n : ℝ) * (y r - y s))‖ ≤
   δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by
 have hneq : ∀ r s, r ≠ s →
   ((y r - y s : ℝ) : UnitAddCircle) ≠ 0 := by
  intro r s hrs
  change (y r : UnitAddCircle) - (y s : UnitAddCircle) ≠ 0
  exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))
 rw [zdR0 y v hneq m0 N]
 let u₀ : ι → ℂ :=
  fun r => v r * phase_m15 (((m0 : ℝ) + 1 / 2) * y r)
 let u₁ : ι → ℂ :=
  fun r => v r * phase_m15 ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r)
 have h₀ := zbH0 y hδ hsep u₀
 have h₁ := zbH0 y hδ hsep u₁
 have he₀ : (∑ r, ‖u₀ r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
  exact zbM0 _ y v
 have he₁ : (∑ r, ‖u₁ r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
  exact zbM0 _ y v
 calc
  ‖Complex.I / 2 *
    (zs0 y u₀ - zs0 y u₁)‖ =
    (1 / 2 : ℝ) *
     ‖zs0 y u₀ - zs0 y u₁‖ := by
   rw [Complex.norm_mul, norm_div, Complex.norm_I]
   norm_num
  _ ≤ (1 / 2 : ℝ) *
    (‖zs0 y u₀‖ +
     ‖zs0 y u₁‖) := by
   exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
  _ ≤ (1 / 2 : ℝ) *
    (δ⁻¹ * ∑ r, ‖v r‖ ^ 2 + δ⁻¹ * ∑ r, ‖v r‖ ^ 2) := by
   gcongr
   ·simpa only [he₀] using h₀
   ·simpa only [he₁] using h₁
  _ = δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by ring
private lemma zdT0
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s →
   δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
  (m0 N : ℕ) (v : ι → ℂ) :
  (∑ n ∈ Finset.Ioc m0 (m0 + N),
   ‖∑ r, phase_m15 ((n : ℝ) * y r) * v r‖ ^ 2) ≤
   ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
 let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
 let E : ℝ := ∑ r, ‖v r‖ ^ 2
 let O : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
  v r * star (v s) *
   ∑ n ∈ S, phase_m15 ((n : ℝ) * (y r - y s))
 have hexpand :
   (((∑ n ∈ S, ‖∑ r, phase_m15 ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
    ((S.card : ℝ) * E : ℝ) + O := by
  exact zdP0 S y v
 have hre := congrArg Complex.re hexpand
 have hre' :
   (∑ n ∈ S, ‖∑ r, phase_m15 ((n : ℝ) * y r) * v r‖ ^ 2) =
    (S.card : ℝ) * E + O.re := by
  simpa only [Complex.add_re, Complex.ofReal_re] using hre
 have hcard : (S.card : ℝ) = N := by
  dsimp only [S]
  rw [Nat.card_Ioc]
  norm_num
 have hO : ‖O‖ ≤ δ⁻¹ * E := by
  exact zdS0 y hδ hsep v m0 N
 calc
  (∑ n ∈ Finset.Ioc m0 (m0 + N),
    ‖∑ r, phase_m15 ((n : ℝ) * y r) * v r‖ ^ 2) =
    (N : ℝ) * E + O.re := by rw [hre', hcard]
  _ ≤ (N : ℝ) * E + ‖O‖ :=
   add_le_add_right (Complex.re_le_norm O) _
  _ ≤ (N : ℝ) * E + δ⁻¹ * E :=
   add_le_add_right hO _
  _ = ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
   dsimp only [E]
   ring
lemma zdU0
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (x : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
  (hsep : ∀ r s, r ≠ s → δ ≤ dist (x r) (x s))
  (m0 N : ℕ) (c : ℕ → ℂ) :
  (∑ r, ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
   c n * zq0 (n • x r)‖ ^ 2) ≤
   ((N : ℝ) + δ⁻¹) *
    ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
 classical
 let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
 let y : ι → ℝ := fun r => lift (x r)
 let C : ι → {n : ℕ // n ∈ S} → ℂ :=
  fun r n => zq0 (n.1 • x r)
 let w : {n : ℕ // n ∈ S} → ℂ := fun n => c n.1
 have hsep' : ∀ r s, r ≠ s →
   δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle) := by
  intro r s hrs
  simpa only [y, coe_lift] using hsep r s hrs
 have hA : 0 ≤ (N : ℝ) + δ⁻¹ :=
  add_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr hδ.le)
 have hdual : ∀ v : ι → ℂ,
   (∑ n : {n : ℕ // n ∈ S}, ‖∑ r, C r n * v r‖ ^ 2) ≤
    ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
  intro v
  dsimp only [C]
  rw [Finset.sum_coe_sort S
   (fun n : ℕ => ‖∑ r, zq0 (n • x r) * v r‖ ^ 2)]
  simpa only [S, y, zdN0] using
   zdT0 y hδ hsep' m0 N v
 have htranspose := zdE0 C hA hdual w
 dsimp only [C, w] at htranspose
 have hinner (r : ι) :
   (∑ n : {n : ℕ // n ∈ S},
    zq0 (n.1 • x r) * c n.1) =
    ∑ n ∈ S, zq0 (n • x r) * c n :=
  Finset.sum_coe_sort S
   (fun n : ℕ => zq0 (n • x r) * c n)
 simp_rw [hinner] at htranspose
 rw [Finset.sum_coe_sort S (fun n : ℕ => ‖c n‖ ^ 2)] at htranspose
 simpa only [S, mul_comm] using htranspose
end
end BoundedGaps.Maynard
end
section
open scoped BigOperators
noncomputable section
namespace BoundedGaps.Maynard
lemma zdV0
  (Q m0 N : ℕ) (c : ℕ → ℂ) :
  (∑ z : zy0 Q,
   ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
    c n * ZMod.stdAddChar
     ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2) ≤
   ((N : ℝ) + (Q : ℝ) ^ 2) *
    ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
 classical
 by_cases hQ : Q = 0
 ·subst Q
  simp [zy0, zC0]
  positivity
 ·have hQpos : (0 : ℝ) < Q := by
   exact_mod_cast Nat.pos_of_ne_zero hQ
  have hdelta : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 :=
   div_pos zero_lt_one (sq_pos_of_pos hQpos)
  have hlarge := zdU0
   (x := ze0)
   (δ := (1 : ℝ) / (Q : ℝ) ^ 2) hdelta
   (fun r s hrs => zdH0 hrs)
   m0 N c
  simp_rw [zdF0] at hlarge
  simpa only [inv_div, div_one] using hlarge
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
abbrev za0 (d : ℕ) :=
 {ψ : DirichletCharacter ℂ d // ψ.IsPrimitive}
abbrev zG0 (q d : ℕ) :=
 {χ : DirichletCharacter ℂ q // χ.conductor = d}
noncomputable instance zgN0 (d : ℕ) :
  Fintype (za0 d) := Fintype.ofFinite _
noncomputable instance zgO0 (q d : ℕ) :
  Fintype (zG0 q d) := Fintype.ofFinite _
lemma zbq0
  {q : ℕ} (hq : 0 < q) :
  Fintype.card (za0 q) ≤ q.totient := by
 let : NeZero q := ⟨hq.ne'⟩
 calc
  Fintype.card (za0 q) ≤
    Fintype.card (DirichletCharacter ℂ q) :=
   Fintype.card_subtype_le _
  _ = Nat.card (DirichletCharacter ℂ q) :=
   Nat.card_eq_fintype_card.symm
  _ = q.totient :=
   DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
noncomputable def zbN0
  {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
  za0 d ≃ zG0 q d := by
 letI : NeZero q := ⟨by omega⟩
 let f : za0 d → zG0 q d := fun ψ ↦
  ⟨DirichletCharacter.changeLevel hd ψ.1, by
   rw [DirichletCharacter.conductor_changeLevel ψ.1 hd]
   exact (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2⟩
 have hf_injective : Function.Injective f := by
  intro ψ ψ' h
  apply Subtype.ext
  apply DirichletCharacter.changeLevel_injective hd
  exact congrArg Subtype.val h
 have hf_surjective : Function.Surjective f := by
  intro χ
  rcases χ with ⟨χ, hχ⟩
  subst d
  refine ⟨⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, ?_⟩
  apply Subtype.ext
  exact χ.changeLevel_primitiveCharacter
 exact Equiv.ofBijective f ⟨hf_injective, hf_surjective⟩
lemma zdW0
  {q d : ℕ} (hq : 0 < q) (hd : d ∣ q)
  {M : Type*} [AddCommMonoid M]
  (F : DirichletCharacter ℂ q → M) :
  (∑ χ : zG0 q d, F χ.1) =
   ∑ ψ : za0 d,
    F (DirichletCharacter.changeLevel hd ψ.1) := by
 let : NeZero q := ⟨by omega⟩
 apply Fintype.sum_equiv (zbN0 hq hd).symm
   (fun χ : zG0 q d ↦ F χ.1)
   (fun ψ : za0 d ↦
    F (DirichletCharacter.changeLevel hd ψ.1))
 intro χ
 have hχ := (zbN0 hq hd).apply_symm_apply χ
 exact (congrArg (fun z : zG0 q d ↦ F z.1) hχ).symm
noncomputable def zbO0 {q : ℕ} (hq : 0 < q)
  (χ : DirichletCharacter ℂ q) : q.divisors :=
 ⟨χ.conductor, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩⟩
noncomputable def zdX0 {q : ℕ} (hq : 0 < q)
  (d : q.divisors) :
  {χ : DirichletCharacter ℂ q // zbO0 hq χ = d} ≃
   zG0 q d.1 where
 toFun χ := ⟨χ.1, congrArg Subtype.val χ.2⟩
 invFun χ := ⟨χ.1, Subtype.ext χ.2⟩
 left_inv χ := by
  apply Subtype.ext
  rfl
 right_inv χ := by
  apply Subtype.ext
  rfl
lemma zdY0
  {q : ℕ} (hq : 0 < q)
  {M : Type*} [AddCommMonoid M]
  (F : DirichletCharacter ℂ q → M) :
  (∑ χ : DirichletCharacter ℂ q, F χ) =
   ∑ d : q.divisors,
    ∑ χ : zG0 q d.1, F χ.1 := by
 let g := zbO0 hq
 have hfiber := Fintype.sum_fiberwise g F
 rw [← hfiber]
 apply Fintype.sum_congr
 intro d
 exact Fintype.sum_equiv (zdX0 hq d)
  (fun χ : {χ : DirichletCharacter ℂ q // g χ = d} ↦ F χ.1)
  (fun χ : zG0 q d.1 ↦ F χ.1)
  (fun χ ↦ rfl)
lemma zdZ0
  {q : ℕ} (hq : 0 < q)
  {M : Type*} [AddCommMonoid M]
  (F : DirichletCharacter ℂ q → M) :
  (∑ χ : DirichletCharacter ℂ q, F χ) =
   ∑ d : q.divisors,
    ∑ ψ : za0 d.1,
     F (DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors d.2) ψ.1) := by
 rw [zdY0 hq F]
 apply Fintype.sum_congr
 intro d
 exact zdW0 hq
  (Nat.dvd_of_mem_divisors d.2) F
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
noncomputable def zu0
  {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
  (χ : DirichletCharacter ℂ q) : ℂ :=
 ∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) * b a
private lemma zea0
  {q : ℕ} (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
  star (χ⁻¹ (a : ZMod q)) = χ (a : ZMod q) := by
 rw [MulChar.star_apply']
 simp
private lemma zeb0
  {q : ℕ} (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
  χ ((a : ZMod q)⁻¹) = (χ (a : ZMod q))⁻¹ := by
 rw [show ((a : ZMod q)⁻¹) = (a⁻¹ : (ZMod q)ˣ) by
  exact ZMod.inv_coe_unit a]
 rw [← MulChar.coe_toUnitHom χ, ← MulChar.coe_toUnitHom χ]
 simp
private lemma zec0
  {q : ℕ} [NeZero q] (a c : (ZMod q)ˣ) :
  (∑ χ : DirichletCharacter ℂ q,
   star (χ⁻¹ (a : ZMod q)) * χ⁻¹ (c : ZMod q)) =
   if a = c then (q.totient : ℂ) else 0 := by
 simp_rw [zea0]
 simp_rw [MulChar.inv_apply_eq_inv']
 calc
  (∑ χ : DirichletCharacter ℂ q,
    χ (a : ZMod q) * (χ (c : ZMod q))⁻¹) =
    ∑ χ : DirichletCharacter ℂ q,
     χ ((c : ZMod q)⁻¹) * χ (a : ZMod q) := by
   apply Finset.sum_congr rfl
   intro χ _hχ
   rw [zeb0]
   ring
  _ = if (c : ZMod q) = (a : ZMod q) then (q.totient : ℂ) else 0 :=
   DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit (a : ZMod q)
  _ = if a = c then (q.totient : ℂ) else 0 := by
   congr 1
   exact propext (by
    simpa [eq_comm] using (Units.val_inj : (a : ZMod q) = c ↔ a = c))
private lemma zed0
  {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
  (χ : DirichletCharacter ℂ q) :
  star (zu0 b χ) =
   ∑ a : (ZMod q)ˣ, star (b a) * star (χ⁻¹ (a : ZMod q)) := by
 unfold zu0
 calc
  star (∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) * b a) =
    ∑ a : (ZMod q)ˣ, star (χ⁻¹ (a : ZMod q) * b a) := by
   exact map_sum (starRingEnd ℂ) _ Finset.univ
  _ = ∑ a : (ZMod q)ˣ,
    star (b a) * star (χ⁻¹ (a : ZMod q)) := by
   apply Finset.sum_congr rfl
   intro a _ha
   rw [star_mul]
lemma zee0
  {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
  (∑ χ : DirichletCharacter ℂ q,
   ‖zu0 b χ‖ ^ 2) =
   (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
 have hcomplex :
   (∑ χ : DirichletCharacter ℂ q,
    star (zu0 b χ) *
     zu0 b χ) =
    (q.totient : ℂ) * ∑ a : (ZMod q)ˣ, star (b a) * b a := by
  simp_rw [zed0]
  unfold zu0
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
   (∑ χ : DirichletCharacter ℂ q,
     ∑ a : (ZMod q)ˣ,
      ∑ c : (ZMod q)ˣ,
       (star (b a) * star (χ⁻¹ (a : ZMod q))) *
        (χ⁻¹ (c : ZMod q) * b c)) =
     ∑ a : (ZMod q)ˣ,
      ∑ c : (ZMod q)ˣ,
       ∑ χ : DirichletCharacter ℂ q,
        (star (b a) * star (χ⁻¹ (a : ZMod q))) *
         (χ⁻¹ (c : ZMod q) * b c) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _ha
    rw [Finset.sum_comm]
   _ = ∑ a : (ZMod q)ˣ,
     ∑ c : (ZMod q)ˣ,
      (star (b a) * b c) *
       ∑ χ : DirichletCharacter ℂ q,
        star (χ⁻¹ (a : ZMod q)) * χ⁻¹ (c : ZMod q) := by
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro c _hc
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _hχ
    ring
   _ = ∑ a : (ZMod q)ˣ,
     ∑ c : (ZMod q)ˣ,
      (star (b a) * b c) *
       (if a = c then (q.totient : ℂ) else 0) := by
    simp_rw [zec0]
   _ = ∑ a : (ZMod q)ˣ,
     (q.totient : ℂ) * (star (b a) * b a) := by
    apply Finset.sum_congr rfl
    intro a _ha
    simp
    ring
 rw [Complex.star_def] at hcomplex
 simp_rw [← Complex.normSq_eq_conj_mul_self,
  Complex.normSq_eq_norm_sq] at hcomplex
 exact_mod_cast hcomplex
private lemma zef0
  {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
  (∑ ψ : za0 q,
   ‖zu0 b ψ.1‖ ^ 2) ≤
   ∑ χ : DirichletCharacter ℂ q,
    ‖zu0 b χ‖ ^ 2 := by
 classical
 rw [← Finset.sum_subtype
  (Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive))
  (by simp) (fun χ ↦ ‖zu0 b χ‖ ^ 2)]
 exact Finset.sum_le_sum_of_subset_of_nonneg
  (Finset.filter_subset _ _) (by intros; positivity)
lemma zeg0
  {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
  (∑ ψ : za0 q,
   ‖zu0 b ψ.1‖ ^ 2) ≤
   (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
 rw [← zee0]
 exact zef0 b
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
open AddChar Finset
private lemma zeh0 {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
  (∑ k : ZMod q, star (ZMod.dft f k) * ZMod.dft f k) =
   (q : ℂ) * ∑ j : ZMod q, star (f j) * f j := by
 classical
 have hstar (x : ZMod q) :
   star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  simpa only [Complex.star_def] using
   (AddChar.map_neg_eq_conj ZMod.stdAddChar x).symm
 simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul]
 simp_rw [hstar]
 simp only [neg_neg]
 simp_rw [Finset.sum_mul, Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 rw [Finset.sum_comm]
 have hsummand (i k : ZMod q) :
   star (f j) * ZMod.stdAddChar (j * k) *
     (ZMod.stdAddChar (-(i * k)) * f i) =
    (star (f j) * f i) * ZMod.stdAddChar (k * (j - i)) := by
  calc
   _ = (star (f j) * f i) *
     (ZMod.stdAddChar (j * k) * ZMod.stdAddChar (-(i * k))) := by ring
   _ = (star (f j) * f i) *
     ZMod.stdAddChar (j * k + -(i * k)) := by rw [map_add_eq_mul]
   _ = _ := by
    rw [show j * k + -(i * k) = k * (j - i) by ring]
 simp_rw [hsummand, ← Finset.mul_sum]
 simp_rw [AddChar.sum_mulShift (ψ := ZMod.stdAddChar) _
  (ZMod.isPrimitive_stdAddChar q)]
 simp only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero,
  mul_ite, mul_zero]
 simp [eq_comm]
 ring
lemma zei0 {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
  (∑ k : ZMod q, ‖ZMod.dft f k‖ ^ 2) =
   (q : ℝ) * ∑ j : ZMod q, ‖f j‖ ^ 2 := by
 have h := zeh0 f
 rw [Complex.star_def] at h
 simp_rw [← Complex.normSq_eq_conj_mul_self,
  Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
lemma zbP0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) :
  (∑ j : ZMod q, ‖χ j‖ ^ 2) = (Nat.totient q : ℝ) := by
 classical
 calc
  (∑ j : ZMod q, ‖χ j‖ ^ 2) =
    ∑ j : ZMod q, if IsUnit j then 1 else 0 := by
   apply Finset.sum_congr rfl
   intro j _
   by_cases hj : IsUnit j
   ·have hnorm : ‖χ j‖ = 1 := by
     rw [← hj.unit_spec]
     exact χ.unit_norm_eq_one hj.unit
    simp [hj, hnorm]
   ·simp [hj, χ.map_nonunit hj]
  _ = (((Finset.univ : Finset (ZMod q)).filter IsUnit).card : ℝ) := by
   simp
  _ = ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) := by
   congr 1
   calc
    ((Finset.univ : Finset (ZMod q)).filter IsUnit).card =
      (Finset.univ.map ⟨((↑) : (ZMod q)ˣ → ZMod q),
       Units.val_injective⟩).card := by
     congr 1
     ext j
     simp [IsUnit]
    _ = Fintype.card (ZMod q)ˣ := by simp
  _ = (Nat.totient q : ℝ) := by rw [ZMod.card_units_eq_totient]
lemma zej0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
  ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
 have hmassNeg :
   (∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2) = (Nat.totient q : ℝ) := by
  calc
   _ = ∑ k : ZMod q, ‖χ⁻¹ k‖ ^ 2 :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun k ↦ ‖χ⁻¹ k‖ ^ 2)
   _ = (Nat.totient q : ℝ) := zbP0 χ⁻¹
 have hparseval := zei0 (f := fun j ↦ χ j)
 simp_rw [hχ.fourierTransform_eq_inv_mul_gaussSum, norm_mul, mul_pow] at hparseval
 rw [← Finset.sum_mul, hmassNeg,
  zbP0 χ] at hparseval
 have htotient : (Nat.totient q : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr
   (Nat.pos_of_ne_zero (NeZero.ne q))))
 have hsquare : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
  apply mul_left_cancel₀ htotient
  calc
   (Nat.totient q : ℝ) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
     (q : ℝ) * Nat.totient q := hparseval
   _ = (Nat.totient q : ℝ) * q := by ring
 nlinarith [Real.sq_sqrt (Nat.cast_nonneg q),
  norm_nonneg (gaussSum χ ZMod.stdAddChar), Real.sqrt_nonneg (q : ℝ)]
lemma zek0 {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (n : ZMod q) :
  (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n)) =
   χ n * gaussSum χ⁻¹ ZMod.stdAddChar := by
 have hχinv : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
  exact hχ
 have hfourier := hχinv.fourierTransform_eq_inv_mul_gaussSum (-n)
 simpa only [ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg, inv_inv,
  mul_comm] using hfourier
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
private lemma zel0
  {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ZMod q) :
  (∑ u : (ZMod q)ˣ,
   χ⁻¹ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * n)) =
   ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n) := by
 classical
 let : Fintype (IsUnit.submonoid (ZMod q)) := Fintype.ofFinite _
 calc
  (∑ u : (ZMod q)ˣ,
    χ⁻¹ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * n)) =
    ∑ a : IsUnit.submonoid (ZMod q),
     χ⁻¹ (a : ZMod q) * ZMod.stdAddChar ((a : ZMod q) * n) := by
   apply Fintype.sum_equiv
    (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := ZMod q)).toEquiv
   intro u
   rfl
  _ = ∑ a ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
    χ⁻¹ a * ZMod.stdAddChar (a * n) := by
   exact (Finset.sum_subtype
    (p := IsUnit) ((Finset.univ : Finset (ZMod q)).filter IsUnit)
    (by simp) (fun a ↦ χ⁻¹ a * ZMod.stdAddChar (a * n))).symm
  _ = ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n) := by
   apply Finset.sum_filter_of_ne
   intro a _ha hterm
   by_contra ha
   simp [MulChar.map_nonunit χ⁻¹ ha] at hterm
lemma zem0
  {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ)
  (ψ : za0 q) :
  zu0
    (fun u ↦ ∑ n ∈ s,
     c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) ψ.1 =
   gaussSum ψ.1⁻¹ ZMod.stdAddChar *
    ∑ n ∈ s, c n * ψ.1 n := by
 unfold zu0
 calc
  (∑ u : (ZMod q)ˣ,
    ψ.1⁻¹ (u : ZMod q) *
     ∑ n ∈ s,
      c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) =
    ∑ u : (ZMod q)ˣ,
     ∑ n ∈ s,
      ψ.1⁻¹ (u : ZMod q) *
       (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
   apply Finset.sum_congr rfl
   intro u _hu
   rw [Finset.mul_sum]
  _ = ∑ n ∈ s,
    ∑ u : (ZMod q)ˣ,
     ψ.1⁻¹ (u : ZMod q) *
      (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
   rw [Finset.sum_comm]
  _ = ∑ n ∈ s, c n *
    ∑ u : (ZMod q)ˣ,
     ψ.1⁻¹ (u : ZMod q) *
      ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) := by
   apply Finset.sum_congr rfl
   intro n _hn
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro u _hu
   ring
  _ = ∑ n ∈ s, c n *
    (ψ.1 (n : ZMod q) * gaussSum ψ.1⁻¹ ZMod.stdAddChar) := by
   apply Finset.sum_congr rfl
   intro n _hn
   rw [zel0]
   rw [zek0 (χ := ψ.1) ψ.2 (n : ZMod q)]
  _ = gaussSum ψ.1⁻¹ ZMod.stdAddChar *
    ∑ n ∈ s, c n * ψ.1 n := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro n _hn
   ring
lemma zen0
  {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ) :
  (q : ℝ) / (q.totient : ℝ) *
    ∑ ψ : za0 q,
     ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 ≤
   ∑ u : (ZMod q)ˣ,
    ‖∑ n ∈ s,
     c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))‖ ^ 2 := by
 let b : (ZMod q)ˣ → ℂ := fun u ↦
  ∑ n ∈ s, c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))
 have hphi : (0 : ℝ) < q.totient := by
  exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
 have htransform (ψ : za0 q) :
   ‖zu0 b ψ.1‖ ^ 2 =
    (q : ℝ) * ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
  have hψinv : ψ.1⁻¹.IsPrimitive := by
   rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
   exact ψ.2
  rw [zem0]
  rw [norm_mul, mul_pow,
   zej0 ψ.1⁻¹ hψinv]
  rw [Real.sq_sqrt (Nat.cast_nonneg q)]
 have hsum :
   (∑ ψ : za0 q,
    ‖zu0 b ψ.1‖ ^ 2) =
    (q : ℝ) *
     ∑ ψ : za0 q,
      ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
  simp_rw [htransform, Finset.mul_sum]
 have hparseval := zeg0 b
 rw [div_mul_eq_mul_div, div_le_iff₀ hphi]
 calc
  (q : ℝ) *
    ∑ ψ : za0 q,
     ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 =
    ∑ ψ : za0 q,
     ‖zu0 b ψ.1‖ ^ 2 := hsum.symm
  _ ≤ (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2 := hparseval
  _ = (∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2) * (q.totient : ℝ) := by ring
end
end BoundedGaps.Maynard
end
section
open scoped BigOperators
noncomputable section
namespace BoundedGaps.Maynard
private lemma zeo0 (Q : ℕ) :
  Finset.Icc 1 Q = Finset.Ioc 0 Q := by
 ext q
 simp
 omega
private lemma zep0
  (Q : ℕ) (f : ℕ → ℝ) :
  (∑ q : zC0 Q, f q.1) =
   ∑ q ∈ Finset.Ioc 0 Q, f q := by
 calc
  (∑ q : zC0 Q, f q.1) =
    ∑ q ∈ Finset.Icc 1 Q, f q :=
   (Finset.sum_subtype (p := fun q => q ∈ Finset.Icc 1 Q)
    (Finset.Icc 1 Q) (by simp) f).symm
  _ = ∑ q ∈ Finset.Ioc 0 Q, f q := by rw [zeo0]
private lemma zeq0
  (Q : ℕ) (f : zy0 Q → ℝ) :
  (∑ q : zC0 Q, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩) =
   ∑ z : zy0 Q, f z := by
 rw [← Finset.sum_sigma]
 apply Finset.sum_congr
 ·ext z
  simp
 ·intro z _hz
  rfl
lemma zer0
  (Q m0 N : ℕ) (c : ℕ → ℂ) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (Nat.totient q : ℝ) *
    ∑ psi : za0 q,
     ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
      c n * psi.1 n‖ ^ 2) ≤
   ((N : ℝ) + (Q : ℝ) ^ 2) *
    ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
 classical
 have hfixed :
   (∑ q : zC0 Q,
    (q.1 : ℝ) / (Nat.totient q.1 : ℝ) *
     ∑ psi : za0 q.1,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
       c n * psi.1 n‖ ^ 2) ≤
    ∑ q : zC0 Q,
     ∑ u : (ZMod q.1)ˣ,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
       c n * ZMod.stdAddChar
        ((u : ZMod q.1) * (n : ZMod q.1))‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro q _hq
  exact zen0
   (q := q.1) (Finset.Ioc m0 (m0 + N)) c
 calc
  (∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (Nat.totient q : ℝ) *
     ∑ psi : za0 q,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
       c n * psi.1 n‖ ^ 2) =
    ∑ q : zC0 Q,
     (q.1 : ℝ) / (Nat.totient q.1 : ℝ) *
      ∑ psi : za0 q.1,
       ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
        c n * psi.1 n‖ ^ 2 :=
   (zep0 Q fun q =>
    (q : ℝ) / (Nat.totient q : ℝ) *
     ∑ psi : za0 q,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
       c n * psi.1 n‖ ^ 2).symm
  _ ≤ ∑ q : zC0 Q,
     ∑ u : (ZMod q.1)ˣ,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
       c n * ZMod.stdAddChar
        ((u : ZMod q.1) * (n : ZMod q.1))‖ ^ 2 := hfixed
  _ = ∑ z : zy0 Q,
     ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
      c n * ZMod.stdAddChar
       ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2 := by
   exact zeq0 Q fun z =>
    ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
     c n * ZMod.stdAddChar
      ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2
  _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) *
     ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 :=
   zdV0 Q m0 N c
private lemma zes0
  (s t : Finset ℕ) (hst : s ⊆ t) (c f : ℕ → ℂ) :
  (∑ n ∈ t, (if n ∈ s then c n else 0) * f n) =
   ∑ n ∈ s, c n * f n := by
 calc
  (∑ n ∈ t, (if n ∈ s then c n else 0) * f n) =
    ∑ n ∈ s, (if n ∈ s then c n else 0) * f n := by
   symm
   apply Finset.sum_subset hst
   intro n _hnt hns
   simp [hns]
  _ = ∑ n ∈ s, c n * f n := by
   apply Finset.sum_congr rfl
   intro n hns
   simp [hns]
private lemma zet0
  (s t : Finset ℕ) (hst : s ⊆ t) (c : ℕ → ℂ) :
  (∑ n ∈ t, ‖if n ∈ s then c n else 0‖ ^ 2) =
   ∑ n ∈ s, ‖c n‖ ^ 2 := by
 calc
  (∑ n ∈ t, ‖if n ∈ s then c n else 0‖ ^ 2) =
    ∑ n ∈ s, ‖if n ∈ s then c n else 0‖ ^ 2 := by
   symm
   apply Finset.sum_subset hst
   intro n _hnt hns
   simp [hns]
  _ = ∑ n ∈ s, ‖c n‖ ^ 2 := by
   apply Finset.sum_congr rfl
   intro n hns
   simp [hns]
lemma zbQ0
  (Q m0 N : ℕ) (s : Finset ℕ)
  (hs : s ⊆ Finset.Ioc m0 (m0 + N)) (c : ℕ → ℂ) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (Nat.totient q : ℝ) *
    ∑ psi : za0 q,
     ‖∑ n ∈ s, c n * psi.1 n‖ ^ 2) ≤
   ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
 classical
 let d : ℕ → ℂ := fun n => if n ∈ s then c n else 0
 have htwist (q : ℕ) (psi : za0 q) :
   (∑ n ∈ Finset.Ioc m0 (m0 + N), d n * psi.1 n) =
    ∑ n ∈ s, c n * psi.1 n := by
  simpa only [d] using zes0 s
   (Finset.Ioc m0 (m0 + N)) hs c (fun n => psi.1 n)
 have henergy :
   (∑ n ∈ Finset.Ioc m0 (m0 + N), ‖d n‖ ^ 2) =
    ∑ n ∈ s, ‖c n‖ ^ 2 := by
  simpa only [d] using zet0 s
   (Finset.Ioc m0 (m0 + N)) hs c
 have hlarge := zer0 Q m0 N d
 simp_rw [htwist] at hlarge
 rw [henergy] at hlarge
 exact hlarge
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
private lemma zeu0
  (Q : ℕ)
  (A B : (q : ℕ) → za0 q → ℂ) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    ∑ psi : za0 q, ‖A q psi * B q psi‖) ≤
   Real.sqrt
     (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
       ∑ psi : za0 q, ‖A q psi‖ ^ 2) *
    Real.sqrt
     (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
       ∑ psi : za0 q, ‖B q psi‖ ^ 2) := by
 classical
 let indices : Finset (Σ q : ℕ, za0 q) :=
  (Finset.Ioc 0 Q).sigma fun q => (Finset.univ : Finset (za0 q))
 let weight : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ)
 let f : (Σ q : ℕ, za0 q) → ℝ := fun z =>
  Real.sqrt (weight z.1) * ‖A z.1 z.2‖
 let g : (Σ q : ℕ, za0 q) → ℝ := fun z =>
  Real.sqrt (weight z.1) * ‖B z.1 z.2‖
 have hweight (q : ℕ) (hq : q ∈ Finset.Ioc 0 Q) : 0 ≤ weight q := by
  have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
  have hphi : 0 < (q.totient : ℝ) := by
   exact_mod_cast Nat.totient_pos.mpr hqpos
  exact div_nonneg (Nat.cast_nonneg q) hphi.le
 have hleft :
   (∑ z ∈ indices, f z ^ 2) =
    ∑ q ∈ Finset.Ioc 0 Q,
     weight q * ∑ psi : za0 q, ‖A q psi‖ ^ 2 := by
  rw [show (∑ z ∈ indices, f z ^ 2) =
    ∑ q ∈ Finset.Ioc 0 Q,
     ∑ psi : za0 q, f ⟨q, psi⟩ ^ 2 by
   simpa only [indices] using
    Finset.sum_sigma (Finset.Ioc 0 Q)
     (fun q => (Finset.univ : Finset (za0 q)))
     (fun z => f z ^ 2)]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro psi _hpsi
  simp only [f, mul_pow, Real.sq_sqrt (hweight q hq)]
 have hright :
   (∑ z ∈ indices, g z ^ 2) =
    ∑ q ∈ Finset.Ioc 0 Q,
     weight q * ∑ psi : za0 q, ‖B q psi‖ ^ 2 := by
  rw [show (∑ z ∈ indices, g z ^ 2) =
    ∑ q ∈ Finset.Ioc 0 Q,
     ∑ psi : za0 q, g ⟨q, psi⟩ ^ 2 by
   simpa only [indices] using
    Finset.sum_sigma (Finset.Ioc 0 Q)
     (fun q => (Finset.univ : Finset (za0 q)))
     (fun z => g z ^ 2)]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro psi _hpsi
  simp only [g, mul_pow, Real.sq_sqrt (hweight q hq)]
 calc
  (∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
     ∑ psi : za0 q, ‖A q psi * B q psi‖) =
    ∑ z ∈ indices, f z * g z := by
   rw [show (∑ z ∈ indices, f z * g z) =
     ∑ q ∈ Finset.Ioc 0 Q,
      ∑ psi : za0 q, f ⟨q, psi⟩ * g ⟨q, psi⟩ by
    simpa only [indices] using
     Finset.sum_sigma (Finset.Ioc 0 Q)
      (fun q => (Finset.univ : Finset (za0 q)))
      (fun z => f z * g z)]
   apply Finset.sum_congr rfl
   intro q hq
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro psi _hpsi
   rw [norm_mul]
   simp only [f, g]
   change weight q * (‖A q psi‖ * ‖B q psi‖) =
    (Real.sqrt (weight q) * ‖A q psi‖) *
     (Real.sqrt (weight q) * ‖B q psi‖)
   calc
    weight q * (‖A q psi‖ * ‖B q psi‖) =
      Real.sqrt (weight q) ^ 2 * (‖A q psi‖ * ‖B q psi‖) := by
     rw [Real.sq_sqrt (hweight q hq)]
    _ = (Real.sqrt (weight q) * ‖A q psi‖) *
      (Real.sqrt (weight q) * ‖B q psi‖) := by ring
  _ ≤ Real.sqrt (∑ z ∈ indices, f z ^ 2) *
    Real.sqrt (∑ z ∈ indices, g z ^ 2) :=
   Real.sum_mul_le_sqrt_mul_sqrt indices f g
  _ = Real.sqrt
     (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
       ∑ psi : za0 q, ‖A q psi‖ ^ 2) *
    Real.sqrt
     (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
       ∑ psi : za0 q, ‖B q psi‖ ^ 2) := by
   rw [hleft, hright]
private lemma zev0
  (q : ℕ) (psi : za0 q)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ) :
  (∑ m ∈ sm, ∑ n ∈ sn, a m * b n * psi.1 (m * n)) =
   (∑ m ∈ sm, a m * psi.1 m) * (∑ n ∈ sn, b n * psi.1 n) := by
 rw [Finset.sum_mul_sum]
 apply Finset.sum_congr rfl
 intro m _hm
 apply Finset.sum_congr rfl
 intro n _hn
 rw [map_mul]
 ring
lemma zew0
  (Q m0 M n0 N : ℕ) (sm sn : Finset ℕ)
  (hm : sm ⊆ Finset.Ioc m0 (m0 + M))
  (hn : sn ⊆ Finset.Ioc n0 (n0 + N))
  (a b : ℕ → ℂ) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    ∑ psi : za0 q,
     ‖∑ m ∈ sm, ∑ n ∈ sn,
      a m * b n * psi.1 (m * n)‖) ≤
   Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
 let A : (q : ℕ) → za0 q → ℂ := fun q psi =>
  ∑ m ∈ sm, a m * psi.1 m
 let B : (q : ℕ) → za0 q → ℂ := fun q psi =>
  ∑ n ∈ sn, b n * psi.1 n
 have hcauchy := zeu0 Q A B
 have hA := zbQ0
  Q m0 M sm hm a
 have hB := zbQ0
  Q n0 N sn hn b
 calc
  (∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
     ∑ psi : za0 q,
      ‖∑ m ∈ sm, ∑ n ∈ sn,
       a m * b n * psi.1 (m * n)‖) =
    ∑ q ∈ Finset.Ioc 0 Q,
     (q : ℝ) / (q.totient : ℝ) *
      ∑ psi : za0 q, ‖A q psi * B q psi‖ := by
   apply Finset.sum_congr rfl
   intro q _hq
   congr 1
   apply Finset.sum_congr rfl
   intro psi _hpsi
   rw [zev0]
  _ ≤ Real.sqrt
     (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
       ∑ psi : za0 q, ‖A q psi‖ ^ 2) *
    Real.sqrt
     (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
       ∑ psi : za0 q, ‖B q psi‖ ^ 2) := hcauchy
  _ ≤ Real.sqrt
     (((M : ℝ) + (Q : ℝ) ^ 2) * ∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt
     (((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ sn, ‖b n‖ ^ 2) := by
   exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  _ = Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
   rw [Real.sqrt_mul (by positivity : 0 ≤ (M : ℝ) + (Q : ℝ) ^ 2),
    Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) + (Q : ℝ) ^ 2)]
   ring
end
end BoundedGaps.Maynard
end
section
open MeasureTheory Set
open scoped Interval
namespace BoundedGaps.Maynard
noncomputable section
private def zt0 (u t : ℝ) : ℝ :=
 Real.exp (-u * t) * Real.sin u
private def zx0 (X t : ℝ) : ℝ :=
 Real.exp (-X * t) * (Real.cos X + t * Real.sin X) / (1 + t ^ 2)
private lemma zex0 (X t : ℝ) :
  |Real.cos X + t * Real.sin X| ≤ Real.sqrt (1 + t ^ 2) := by
 apply Real.abs_le_sqrt
 nlinarith [sq_nonneg (t * Real.cos X - Real.sin X), Real.cos_sq_add_sin_sq X]
private lemma zbR0 (X t : ℝ) :
  ‖zx0 X t‖ ≤ Real.exp (-X * t) := by
 have hden : 0 < 1 + t ^ 2 := by positivity
 have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 := by
  rw [Real.sqrt_le_left hden.le]
  nlinarith [sq_nonneg t]
 rw [zx0, Real.norm_eq_abs, abs_div, abs_mul,
  abs_of_pos (Real.exp_pos _), abs_of_pos hden]
 calc
  Real.exp (-X * t) * |Real.cos X + t * Real.sin X| / (1 + t ^ 2)
    ≤ Real.exp (-X * t) * Real.sqrt (1 + t ^ 2) / (1 + t ^ 2) := by
     gcongr
     exact zex0 X t
  _ ≤ Real.exp (-X * t) * (1 + t ^ 2) / (1 + t ^ 2) := by gcongr
  _ = Real.exp (-X * t) := by field_simp
private lemma zbS0 {X : ℝ} (hX : 0 < X) :
  IntegrableOn (zx0 X) (Ioi 0) := by
 refine (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0).mono' ?_ ?_
 ·unfold zx0
  exact ((by fun_prop : Continuous fun t : ℝ ↦
    Real.exp (-X * t) * (Real.cos X + t * Real.sin X)).div
   (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2)
   (fun t ↦ by positivity)).aestronglyMeasurable
 filter_upwards with t
 exact zbR0 X t
private lemma zey0 {u : ℝ} (hu : 0 < u) :
  ∫ t in Ioi 0, zt0 u t = Real.sinc u := by
 unfold zt0
 rw [integral_mul_const, integral_exp_mul_Ioi (a := -u) (by linarith)]
 rw [Real.sinc_of_ne_zero hu.ne']
 simp
 field_simp
private lemma zez0 {u : ℝ} (hu : 0 < u) :
  ∫ t in Ioi 0, ‖zt0 u t‖ ≤ 1 := by
 calc
  ∫ t in Ioi 0, ‖zt0 u t‖ =
    (∫ t in Ioi 0, Real.exp (-u * t)) * |Real.sin u| := by
     unfold zt0
     simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
     rw [integral_mul_const]
  _ = |Real.sin u| / u := by
   rw [integral_exp_mul_Ioi (a := -u) (by linarith)]
   simp
   field_simp
  _ ≤ 1 := by
   rw [div_le_one hu]
   simpa [abs_of_pos hu] using (Real.abs_sin_le_abs : |Real.sin u| ≤ |u|)
private lemma zeA0 (X : ℝ) :
  Integrable (Function.uncurry zt0)
   ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
 have hmeas : AEStronglyMeasurable (Function.uncurry zt0)
   ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
  unfold zt0 Function.uncurry
  fun_prop
 rw [integrable_prod_iff hmeas]
 constructor
 ·filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu0 : 0 < u := hu.1
  simpa [zt0] using
   (integrableOn_exp_mul_Ioi (a := -u) (by linarith) 0).mul_const (Real.sin u)
 ·refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
   hmeas.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact zez0 hu.1
private lemma zeB0 (t u : ℝ) :
  HasDerivAt
   (fun v : ℝ ↦
    -Real.exp (-v * t) * (Real.cos v + t * Real.sin v) / (1 + t ^ 2))
   (zt0 u t) u := by
 have hden : 1 + t ^ 2 ≠ 0 := by positivity
 have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * t))
   (-t * Real.exp (-u * t)) u := by
  simpa only [Pi.neg_apply, id_eq, mul_neg, neg_mul, one_mul, mul_one, mul_comm] using
   ((hasDerivAt_id u).neg.mul_const t).exp
 have htrig : HasDerivAt (fun v : ℝ ↦ Real.cos v + t * Real.sin v)
   (-Real.sin u + t * Real.cos u) u :=
  (Real.hasDerivAt_cos u).add ((Real.hasDerivAt_sin u).const_mul t)
 have hvalue :
   -((-t * Real.exp (-u * t)) * (Real.cos u + t * Real.sin u) +
     Real.exp (-u * t) * (-Real.sin u + t * Real.cos u)) / (1 + t ^ 2) =
    zt0 u t := by
  unfold zt0
  field_simp [hden]
  ring_nf
 exact (by
  simpa only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, neg_mul] using
   ((hexp.mul htrig).neg.div_const (1 + t ^ 2)).congr_deriv hvalue)
private lemma zeC0 (X t : ℝ) :
  ∫ u in (0 : ℝ)..X, zt0 u t =
   (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2) := by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
  (fun u _ ↦ zeB0 t u)
  (Continuous.intervalIntegrable (by unfold zt0; fun_prop) 0 X)]
 simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul]
 ring
private lemma zeD0 {X : ℝ} (hX : 0 < X) :
  ∫ u in (0 : ℝ)..X, Real.sinc u =
   Real.pi / 2 - ∫ t in Ioi 0, zx0 X t := by
 have hprod := zeA0 X
 have hprod' : Integrable (Function.uncurry zt0)
   ((volume.restrict (uIoc 0 X)).prod (volume.restrict (Ioi 0))) := by
  simpa [uIoc_of_le hX.le] using hprod
 have hswap := MeasureTheory.intervalIntegral_integral_swap hprod'
 have hleft :
   (∫ u in (0 : ℝ)..X, ∫ t in Ioi 0, zt0 u t) =
    ∫ u in (0 : ℝ)..X, Real.sinc u := by
  apply intervalIntegral.integral_congr_Ioo_of_le hX.le
  intro u hu
  exact zey0 hu.1
 have hright :
   (∫ t in Ioi 0, ∫ u in (0 : ℝ)..X, zt0 u t) =
    Real.pi / 2 - ∫ t in Ioi 0, zx0 X t := by
  simp_rw [zeC0]
  have hbase : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
   integrable_inv_one_add_sq.integrableOn
  have hrem := zbS0 hX
  rw [show (fun t : ℝ ↦
     (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2)) =
    (fun t ↦ (1 + t ^ 2)⁻¹ - zx0 X t) by
     funext t
     rw [zx0]
     ring]
  rw [integral_sub hbase hrem, integral_Ioi_inv_one_add_sq]
  simp
 rw [← hleft, hswap, hright]
lemma zbT0
  {X : ℝ} (hX : 0 < X) :
  |(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2| ≤ X ^ (-1 : ℤ) := by
 rw [zeD0 hX]
 have hrem := zbS0 hX
 calc
  |(Real.pi / 2 - ∫ t in Ioi 0, zx0 X t) - Real.pi / 2| =
    |∫ t in Ioi 0, zx0 X t| := by ring_nf; simp
  _ ≤ ∫ t in Ioi 0, ‖zx0 X t‖ :=
   by
    simpa only [Real.norm_eq_abs] using
     (norm_integral_le_integral_norm
      (zx0 X) (μ := volume.restrict (Ioi 0)))
  _ ≤ ∫ t in Ioi 0, Real.exp (-X * t) := by
   exact integral_mono_ae hrem.norm
    (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0)
    (ae_of_all _ fun t ↦ zbR0 X t)
  _ = X ^ (-1 : ℤ) := by
   rw [integral_exp_mul_Ioi (a := -X) (by linarith)]
   simp [zpow_neg]
lemma zeE0
  {X : ℝ} (hX : X ≠ 0) :
  |(∫ u in (0 : ℝ)..X, Real.sinc u) -
   Real.sign X * (Real.pi / 2)| ≤ |X| ^ (-1 : ℤ) := by
 rcases lt_or_gt_of_ne hX with hXneg | hXpos
 ·have h := zbT0 (X := -X) (by linarith)
  have hneg : (∫ u in (0 : ℝ)..(-X), Real.sinc u) =
    -(∫ u in (0 : ℝ)..X, Real.sinc u) := by
   calc
    (∫ u in (0 : ℝ)..(-X), Real.sinc u) =
      ∫ u in (0 : ℝ)..(-X), Real.sinc (-u) := by
       apply intervalIntegral.integral_congr
       intro u _
       exact (Real.sinc_neg u).symm
    _ = ∫ u in X..(0 : ℝ), Real.sinc u := by
     simpa using (intervalIntegral.integral_comp_neg Real.sinc
      (a := (0 : ℝ)) (b := -X))
    _ = -(∫ u in (0 : ℝ)..X, Real.sinc u) :=
     intervalIntegral.integral_symm 0 X
  rw [hneg] at h
  have habs :
    |-(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2| =
     |(∫ u in (0 : ℝ)..X, Real.sinc u) + Real.pi / 2| := by
   rw [show -(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2 =
    -((∫ u in (0 : ℝ)..X, Real.sinc u) + Real.pi / 2) by ring, abs_neg]
  rw [habs] at h
  simpa [Real.sign_of_neg hXneg, abs_of_neg hXneg, zpow_neg] using h
 ·simpa [Real.sign_of_pos hXpos, abs_of_pos hXpos] using
   zbT0 hXpos
lemma zbr0
  {T Y : ℝ} (hT : 0 < T) (hY : Y ≠ 0) :
  |(∫ t in (0 : ℝ)..T, Y * Real.sinc (Y * t)) -
   Real.sign Y * (Real.pi / 2)| ≤ (T * |Y|) ^ (-1 : ℤ) := by
 have hTY : T * Y ≠ 0 := mul_ne_zero hT.ne' hY
 have h := zeE0 hTY
 have hsign : Real.sign (T * Y) = Real.sign Y := by
  rcases lt_or_gt_of_ne hY with hYneg | hYpos
  ·rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hT hYneg), Real.sign_of_neg hYneg]
  ·rw [Real.sign_of_pos (mul_pos hT hYpos), Real.sign_of_pos hYpos]
 have hsub : (∫ t in (0 : ℝ)..T, Y * Real.sinc (Y * t)) =
   ∫ u in (0 : ℝ)..(T * Y), Real.sinc u := by
  rw [intervalIntegral.integral_const_mul]
  have hchange := intervalIntegral.mul_integral_comp_mul_left (f := Real.sinc) Y
   (a := (0 : ℝ)) (b := T)
  simp only [mul_zero, mul_comm] at hchange
  exact hchange
 rw [← hsub] at h
 simpa [hsign, abs_mul, abs_of_pos hT, mul_assoc,
  mul_comm, mul_left_comm] using h
end
end BoundedGaps.Maynard
end
section
open MeasureTheory Set
open scoped Interval
namespace BoundedGaps.Maynard
noncomputable section
noncomputable def zh0 (alpha beta t : ℝ) : ℂ :=
 Complex.exp (-Complex.I * ((t * alpha : ℝ) : ℂ)) *
  ((beta * Real.sinc (beta * t) : ℝ) : ℂ)
private def zO0 (alpha beta t : ℝ) : ℝ :=
 (beta + alpha) * Real.sinc ((beta + alpha) * t) +
  (beta - alpha) * Real.sinc ((beta - alpha) * t)
private lemma zbU0 (x : ℝ) :
  -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
 push_cast
 ring_nf
private lemma zeF0 (x t : ℝ) :
  x * Real.sinc (x * t) =
   if t = 0 then x else Real.sin (x * t) / t := by
 by_cases ht : t = 0
 ·simp [ht]
 by_cases hx : x = 0
 ·simp [hx, ht]
 rw [if_neg ht, Real.sinc_of_ne_zero (mul_ne_zero hx ht)]
 field_simp
private lemma zeG0 (alpha beta t : ℝ) :
  zh0 alpha beta t +
    zh0 alpha beta (-t) =
   (zO0 alpha beta t : ℂ) := by
 rw [zh0, zh0,
  zO0]
 rw [zbU0, zbU0]
 simp only [neg_mul, mul_neg, neg_neg, Complex.exp_ofReal_mul_I, Real.cos_neg,
  Real.sin_neg, Real.sinc_neg]
 simp_rw [zeF0]
 by_cases ht : t = 0
 ·simp [ht]
 simp only [if_neg ht]
 apply Complex.ext
 ·simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
   Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
   mul_one, add_zero]
  field_simp [ht]
  calc
   Real.cos (t * alpha) * Real.sin (t * beta) * (1 + 1) =
     2 * Real.sin (t * beta) * Real.cos (t * alpha) := by ring_nf
   _ = Real.sin (t * beta - t * alpha) +
     Real.sin (t * beta + t * alpha) :=
    Real.two_mul_sin_mul_cos _ _
   _ = Real.sin (t * (beta + alpha)) +
     Real.sin (t * (beta - alpha)) := by
    rw [add_comm]
    congr 1 <;> ring_nf
 ·simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
   Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
   add_zero]
  ring_nf
private lemma zeH0 (alpha beta : ℝ) :
  Continuous (zh0 alpha beta) := by
 unfold zh0
 fun_prop
private lemma zbj0 (alpha beta T : ℝ) :
  (∫ t in (0 : ℝ)..T, zO0 alpha beta t) =
   (∫ t in (0 : ℝ)..T,
    (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
   ∫ t in (0 : ℝ)..T,
    (beta - alpha) * Real.sinc ((beta - alpha) * t) := by
 unfold zO0
 rw [intervalIntegral.integral_add]
 ·exact (by fun_prop : Continuous fun t : ℝ ↦
   (beta + alpha) * Real.sinc ((beta + alpha) * t)).intervalIntegrable _ _
 ·exact (by fun_prop : Continuous fun t : ℝ ↦
   (beta - alpha) * Real.sinc ((beta - alpha) * t)).intervalIntegrable _ _
lemma zeI0 (alpha beta T : ℝ) :
  (∫ t in -T..T, zh0 alpha beta t) =
   Complex.ofReal
    ((∫ t in 0..T,
      (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
     ∫ t in 0..T,
      (beta - alpha) * Real.sinc ((beta - alpha) * t)) := by
 have hcontinuous := zeH0 alpha beta
 have hneg : IntervalIntegrable (zh0 alpha beta)
   volume (-T) 0 := hcontinuous.intervalIntegrable _ _
 have hpos : IntervalIntegrable (zh0 alpha beta)
   volume 0 T := hcontinuous.intervalIntegrable _ _
 have hcomp : IntervalIntegrable
   (fun t : ℝ ↦ zh0 alpha beta (-t)) volume 0 T :=
  (by fun_prop : Continuous fun t : ℝ ↦
   zh0 alpha beta (-t)).intervalIntegrable _ _
 calc
  (∫ t in -T..T, zh0 alpha beta t) =
    (∫ t in -T..(0 : ℝ), zh0 alpha beta t) +
     ∫ t in (0 : ℝ)..T, zh0 alpha beta t :=
   (intervalIntegral.integral_add_adjacent_intervals hneg hpos).symm
  _ = (∫ t in (0 : ℝ)..T, zh0 alpha beta (-t)) +
     ∫ t in (0 : ℝ)..T, zh0 alpha beta t := by
   rw [intervalIntegral.integral_comp_neg]
   simp
  _ = ∫ t in (0 : ℝ)..T,
     (zh0 alpha beta (-t) +
      zh0 alpha beta t) := by
   rw [intervalIntegral.integral_add hcomp hpos]
  _ = ∫ t in (0 : ℝ)..T,
     (zh0 alpha beta t +
      zh0 alpha beta (-t)) := by
   apply intervalIntegral.integral_congr
   intro t _
   exact add_comm _ _
  _ = ∫ t in (0 : ℝ)..T, (zO0 alpha beta t : ℂ) := by
   apply intervalIntegral.integral_congr
   intro t _
   exact zeG0 alpha beta t
  _ = (∫ t in (0 : ℝ)..T, zO0 alpha beta t : ℝ) :=
   intervalIntegral.integral_ofReal
  _ = Complex.ofReal
    ((∫ t in 0..T,
      (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
     ∫ t in 0..T,
      (beta - alpha) * Real.sinc ((beta - alpha) * t)) := by
   exact congrArg Complex.ofReal
    (zbj0 alpha beta T)
private lemma zeJ0
  {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
  (hT : 0 < T) (hne : alpha ≠ beta) :
  (T * |beta + alpha|) ^ (-1 : ℤ) ≤
   (T * |alpha - beta|) ^ (-1 : ℤ) := by
 have hsum : 0 < |beta + alpha| :=
  abs_pos.mpr (ne_of_gt (add_pos_of_pos_of_nonneg hbeta halpha))
 have hdiff : 0 < |alpha - beta| :=
  abs_pos.mpr (sub_ne_zero.mpr hne)
 have habs : |alpha - beta| ≤ |beta + alpha| := by
  calc
   |alpha - beta| ≤ |alpha| + |beta| := abs_sub alpha beta
   _ = alpha + beta := by
    rw [abs_of_nonneg halpha, abs_of_pos hbeta]
   _ = |beta + alpha| := by
    rw [abs_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)]
    ring_nf
 rw [zpow_neg_one, zpow_neg_one]
 exact (inv_le_inv₀ (mul_pos hT hsum) (mul_pos hT hdiff)).2
  (mul_le_mul_of_nonneg_left habs hT.le)
private lemma zeK0
  {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
  (hT : 0 < T) (hne : alpha ≠ beta) :
  |(∫ t in (0 : ℝ)..T, zO0 alpha beta t) -
    (if alpha < beta then Real.pi else 0)| ≤
   2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
 have hsum_ne : beta + alpha ≠ 0 :=
  ne_of_gt (add_pos_of_pos_of_nonneg hbeta halpha)
 have hsum := zbr0 hT hsum_ne
 have hcompare :=
  zeJ0 halpha hbeta hT hne
 have hsame :
   (T * |beta - alpha|) ^ (-1 : ℤ) =
    (T * |alpha - beta|) ^ (-1 : ℤ) := by
  rw [abs_sub_comm]
 rcases lt_or_gt_of_ne hne with hlt | hgt
 ·have hdiff_ne : beta - alpha ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hdiff :=
   zbr0 hT hdiff_ne
  rw [Real.sign_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)] at hsum
  rw [Real.sign_of_pos (sub_pos.mpr hlt)] at hdiff
  rw [if_pos hlt, zbj0]
  calc
   |((∫ t in (0 : ℝ)..T,
      (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
     ∫ t in (0 : ℝ)..T,
      (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi| =
     |((∫ t in (0 : ℝ)..T,
       (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2) +
      ((∫ t in (0 : ℝ)..T,
       (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi / 2)| := by
    ring_nf
   _ ≤ |(∫ t in (0 : ℝ)..T,
       (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2| +
      |(∫ t in (0 : ℝ)..T,
       (beta - alpha) * Real.sinc ((beta - alpha) * t)) - Real.pi / 2| :=
    abs_add_le _ _
   _ ≤ (T * |beta + alpha|) ^ (-1 : ℤ) +
      (T * |beta - alpha|) ^ (-1 : ℤ) :=
    add_le_add (by simpa only [one_mul] using hsum)
     (by simpa only [one_mul] using hdiff)
   _ ≤ (T * |alpha - beta|) ^ (-1 : ℤ) +
      (T * |alpha - beta|) ^ (-1 : ℤ) :=
    add_le_add hcompare hsame.le
   _ = 2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
    ring_nf
 ·have hdiff_ne : beta - alpha ≠ 0 := sub_ne_zero.mpr hgt.ne
  have hdiff :=
   zbr0 hT hdiff_ne
  rw [Real.sign_of_pos (add_pos_of_pos_of_nonneg hbeta halpha)] at hsum
  rw [Real.sign_of_neg (sub_neg.mpr hgt)] at hdiff
  rw [if_neg (not_lt_of_ge hgt.le), zbj0,
   sub_zero]
  calc
   |(∫ t in (0 : ℝ)..T,
      (beta + alpha) * Real.sinc ((beta + alpha) * t)) +
     ∫ t in (0 : ℝ)..T,
      (beta - alpha) * Real.sinc ((beta - alpha) * t)| =
     |((∫ t in (0 : ℝ)..T,
       (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2) +
      ((∫ t in (0 : ℝ)..T,
       (beta - alpha) * Real.sinc ((beta - alpha) * t)) + Real.pi / 2)| := by
    ring_nf
   _ ≤ |(∫ t in (0 : ℝ)..T,
       (beta + alpha) * Real.sinc ((beta + alpha) * t)) - Real.pi / 2| +
      |(∫ t in (0 : ℝ)..T,
       (beta - alpha) * Real.sinc ((beta - alpha) * t)) + Real.pi / 2| :=
    abs_add_le _ _
   _ ≤ (T * |beta + alpha|) ^ (-1 : ℤ) +
      (T * |beta - alpha|) ^ (-1 : ℤ) :=
    add_le_add (by simpa only [one_mul] using hsum)
     (by simpa only [neg_mul, one_mul, sub_neg_eq_add] using hdiff)
   _ ≤ (T * |alpha - beta|) ^ (-1 : ℤ) +
      (T * |alpha - beta|) ^ (-1 : ℤ) :=
    add_le_add hcompare hsame.le
   _ = 2 * (T * |alpha - beta|) ^ (-1 : ℤ) := by
    ring_nf
lemma zeL0
  {alpha beta T : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
  (hT : 0 < T) (hne : alpha ≠ beta) :
  ‖(∫ t in -T..T, zh0 alpha beta t) -
   (if alpha < beta then (Real.pi : ℂ) else 0)‖ ≤
   2 / (T * |alpha - beta|) := by
 rw [zeI0]
 rw [← zbj0]
 have hstep : (if alpha < beta then (Real.pi : ℂ) else 0) =
   ((if alpha < beta then Real.pi else 0 : ℝ) : ℂ) := by
  by_cases h : alpha < beta <;> simp [h]
 rw [hstep, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
 simpa [
  div_eq_mul_inv, zpow_neg_one] using
  zeK0 halpha hbeta hT hne
end
end BoundedGaps.Maynard
end
section
open MeasureTheory
open scoped Interval
namespace BoundedGaps.Maynard
lemma zeM0
  {r k : ℕ} {L : ℝ} (hr : 0 < r) (hk : 0 < k) (hL : 0 < L)
  (hrL : (r : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L) :
  Real.log (4 / 3 : ℝ) / L ≤
   |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))| := by
 let y : ℝ := (k : ℝ) + 1 / 2
 have hrR : 0 < (r : ℝ) := by positivity
 have hy : 0 < y := by
  dsimp [y]
  positivity
 have hrone : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
 have hLone : (1 : ℝ) ≤ L := hrone.trans hrL
 have hlog_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  norm_num at h ⊢
  exact h
 have hbase : Real.log (4 / 3 : ℝ) / L ≤ 1 / (2 * L + 1) := by
  calc
   Real.log (4 / 3 : ℝ) / L ≤ (1 / 3 : ℝ) / L :=
    div_le_div_of_nonneg_right hlog_le hL.le
   _ = 1 / (3 * L) := by
    field_simp [hL.ne']
   _ ≤ 1 / (2 * L + 1) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
 apply hbase.trans
 by_cases hrk : r ≤ k
 ·have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  have hry : (r : ℝ) < y := by
   dsimp [y]
   nlinarith
  have hloglt : Real.log (r : ℝ) < Real.log y :=
   Real.log_lt_log hrR hry
  have hratio : 0 < y / (r : ℝ) := div_pos hy hrR
  have hloglower := Real.one_sub_inv_le_log_of_pos hratio
  rw [Real.log_div hy.ne' hrR.ne'] at hloglower
  have hgap : (1 / 2 : ℝ) ≤ y - (r : ℝ) := by
   dsimp [y]
   nlinarith
  have hyL : y ≤ L + 1 / 2 := by
   dsimp [y]
   nlinarith
  have hone : 1 / (2 * L + 1) ≤ (1 / 2 : ℝ) / y := by
   rw [div_le_div_iff₀ (by positivity) hy]
   nlinarith
  have hinv : 1 - (y / (r : ℝ))⁻¹ = (y - (r : ℝ)) / y := by
   field_simp [hy.ne', hrR.ne']
  rw [hinv] at hloglower
  have hhalf : (1 / 2 : ℝ) / y ≤ (y - (r : ℝ)) / y :=
   div_le_div_of_nonneg_right hgap hy.le
  rw [Real.log_div hrR.ne' hy.ne', abs_of_neg (sub_neg.mpr hloglt)]
  simpa only [neg_sub] using hone.trans (hhalf.trans hloglower)
 ·have hkr : k < r := lt_of_not_ge hrk
  have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr hkr
  have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
  have hyr : y < (r : ℝ) := by
   dsimp [y]
   norm_num at hk1rR ⊢
   nlinarith
  have hloglt : Real.log y < Real.log (r : ℝ) :=
   Real.log_lt_log hy hyr
  have hratio : 0 < (r : ℝ) / y := div_pos hrR hy
  have hloglower := Real.one_sub_inv_le_log_of_pos hratio
  rw [Real.log_div hrR.ne' hy.ne'] at hloglower
  have hgap : (1 / 2 : ℝ) ≤ (r : ℝ) - y := by
   dsimp [y]
   norm_num at hk1rR ⊢
   nlinarith
  have hone : 1 / (2 * L + 1) ≤ (1 / 2 : ℝ) / (r : ℝ) := by
   rw [div_le_div_iff₀ (by positivity) hrR]
   nlinarith
  have hinv : 1 - ((r : ℝ) / y)⁻¹ = ((r : ℝ) - y) / (r : ℝ) := by
   field_simp [hy.ne', hrR.ne']
  rw [hinv] at hloglower
  have hhalf : (1 / 2 : ℝ) / (r : ℝ) ≤
    ((r : ℝ) - y) / (r : ℝ) :=
   div_le_div_of_nonneg_right hgap hrR.le
  rw [Real.log_div hrR.ne' hy.ne', abs_of_pos (sub_pos.mpr hloglt)]
  exact hone.trans (hhalf.trans hloglower)
lemma zeN0
  {k : ℕ} {L : ℝ} (hk : 0 < k) (hL : 0 < L)
  (hkL : (k : ℝ) ≤ L) :
  Real.log ((k : ℝ) + 1 / 2) ≤ Real.log (2 * L) := by
 have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
 have hLone : (1 : ℝ) ≤ L := hkone.trans hkL
 apply Real.log_le_log (by positivity)
 nlinarith
lemma zeO0
  {r k : ℕ} {T : ℝ} (hr : 0 < r) (hk : 0 < k) (hT : 0 < T) :
  ‖(∫ t in -T..T,
    zh0 (Real.log (r : ℝ))
     (Real.log ((k : ℝ) + 1 / 2)) t) -
   (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
   2 / (T * |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))|) := by
 let y : ℝ := (k : ℝ) + 1 / 2
 have hrR : 0 < (r : ℝ) := by positivity
 have hy : 0 < y := by
  dsimp [y]
  positivity
 have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
 have hyone : 1 < y := by
  dsimp [y]
  nlinarith
 have halpha : 0 ≤ Real.log (r : ℝ) := by
  apply Real.log_nonneg
  exact_mod_cast hr
 have hbeta : 0 < Real.log y := Real.log_pos hyone
 have hcutoff : (r : ℝ) < y ↔ r ≤ k := by
  constructor
  ·intro hry
   by_contra hrk
   have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr (lt_of_not_ge hrk)
   have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
   dsimp [y] at hry
   norm_num at hk1rR
   nlinarith
  ·intro hrk
   have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
   dsimp [y]
   nlinarith
 have hlogcutoff : Real.log (r : ℝ) < Real.log y ↔ r ≤ k :=
  (Real.log_lt_log_iff hrR hy).trans hcutoff
 have hry_ne : (r : ℝ) ≠ y := by
  by_cases hrk : r ≤ k
  ·exact ne_of_lt (hcutoff.mpr hrk)
  ·have hk1r : k + 1 ≤ r := Nat.succ_le_iff.mpr (lt_of_not_ge hrk)
   have hk1rR : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk1r
   dsimp [y]
   norm_num at hk1rR ⊢
   nlinarith
 have hlog_ne : Real.log (r : ℝ) ≠ Real.log y := by
  intro h
  apply hry_ne
  exact Real.log_injOn_pos (Set.mem_Ioi.2 hrR) (Set.mem_Ioi.2 hy) h
 have hkernel := zeL0
  halpha hbeta hT hlog_ne
 rw [← Real.log_div hrR.ne' hy.ne'] at hkernel
 dsimp [y] at hlogcutoff hkernel ⊢
 simpa only [hlogcutoff] using hkernel
lemma zeP0
  {r k : ℕ} {L T : ℝ}
  (hr : 0 < r) (hk : 0 < k) (hL : 0 < L)
  (hrL : (r : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T) :
  ‖(∫ t in -T..T,
    zh0 (Real.log (r : ℝ))
     (Real.log ((k : ℝ) + 1 / 2)) t) -
   (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
   2 * L / (T * Real.log (4 / 3 : ℝ)) := by
 have hexact :=
  zeO0 hr hk hT
 have hsep := zeM0
  hr hk hL hrL hkL
 have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
 have hsmall : 0 < Real.log (4 / 3 : ℝ) / L := div_pos hlog hL
 calc
  ‖(∫ t in -T..T,
    zh0 (Real.log (r : ℝ))
     (Real.log ((k : ℝ) + 1 / 2)) t) -
   (if r ≤ k then (Real.pi : ℂ) else 0)‖ ≤
    2 / (T * |Real.log ((r : ℝ) / ((k : ℝ) + 1 / 2))|) := hexact
  _ ≤ 2 / (T * (Real.log (4 / 3 : ℝ) / L)) :=
   div_le_div_of_nonneg_left (by positivity) (mul_pos hT hsmall)
    (mul_le_mul_of_nonneg_left hsep hT.le)
  _ = 2 * L / (T * Real.log (4 / 3 : ℝ)) := by
   field_simp [hT.ne', hlog.ne', hL.ne']
end BoundedGaps.Maynard
end
section
open MeasureTheory
namespace BoundedGaps.Maynard
noncomputable section
noncomputable def perronEnvelope (B t : ℝ) : ℝ :=
 if B = 0 then 0 else (max |t| B⁻¹)⁻¹
lemma zeQ0 {B : ℝ} (hB : 0 ≤ B) :
  perronEnvelope B 0 = B := by
 by_cases hB0 : B = 0
 ·simp [perronEnvelope, hB0]
 ·have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  rw [perronEnvelope, if_neg hB0, abs_zero,
   max_eq_right (inv_nonneg.mpr hBpos.le), inv_inv]
lemma zeR0 {B t : ℝ} (hB : 0 ≤ B) (ht : t ≠ 0) :
  perronEnvelope B t = min |t|⁻¹ B := by
 by_cases hB0 : B = 0
 ·simp [perronEnvelope, hB0, inv_nonneg]
 have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
 rw [perronEnvelope, if_neg hB0]
 rcases le_total |t| B⁻¹ with h | h
 ·rw [max_eq_right h, inv_inv, min_eq_right]
  exact (le_inv_comm₀ hBpos (abs_pos.mpr ht)).2 h
 ·rw [max_eq_left h, min_eq_left]
  exact (inv_le_comm₀ (abs_pos.mpr ht) hBpos).2 h
lemma zbc0 {B : ℝ} (hB : 0 ≤ B) :
  Continuous (perronEnvelope B) := by
 by_cases hB0 : B = 0
 ·subst B
  unfold perronEnvelope
  simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
 have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
 change Continuous (fun t => if B = 0 then 0 else (max |t| B⁻¹)⁻¹)
 simp only [if_neg hB0]
 apply Continuous.inv₀ (continuous_abs.max continuous_const)
 intro t
 exact ne_of_gt ((inv_pos.mpr hBpos).trans_le (le_max_right _ _))
private lemma zeS0 (beta t : ℝ) (hbeta : 0 ≤ beta) :
  |beta * Real.sinc (beta * t)| ≤ beta := by
 rw [abs_mul, abs_of_nonneg hbeta]
 exact mul_le_of_le_one_right hbeta (Real.abs_sinc_le_one _)
private lemma zeT0 (beta t : ℝ) (ht : t ≠ 0) :
  |beta * Real.sinc (beta * t)| ≤ |t|⁻¹ := by
 by_cases hb : beta = 0
 ·simp [hb, abs_nonneg]
 rw [Real.sinc_of_ne_zero (mul_ne_zero hb ht)]
 have hrewrite : beta * (Real.sin (beta * t) / (beta * t)) =
   Real.sin (beta * t) / t := by
  field_simp
 rw [hrewrite, abs_div, div_eq_mul_inv]
 exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg t))
  (Real.abs_sin_le_one _)
lemma zeU0
  {beta B : ℝ} (hbeta : 0 ≤ beta) (hbetaB : beta ≤ B) (t : ℝ) :
  |beta * Real.sinc (beta * t)| ≤ perronEnvelope B t := by
 have hB : 0 ≤ B := hbeta.trans hbetaB
 by_cases ht : t = 0
 ·subst t
  rw [zeQ0 hB]
  simpa [abs_of_nonneg hbeta] using hbetaB
 rw [zeR0 hB ht]
 exact le_min (zeT0 beta t ht)
  ((zeS0 beta t hbeta).trans hbetaB)
end
end BoundedGaps.Maynard
end
section
open MeasureTheory
open scoped Interval BigOperators
namespace BoundedGaps.Maynard
noncomputable section
lemma zeV0
  {ι : Type*} (s : Finset ι) (r : ι → ℕ) (c : ι → ℂ)
  {k : ℕ} {L T : ℝ}
  (hr : ∀ i ∈ s, 0 < r i) (hk : 0 < k) (hL : 0 < L)
  (hrL : ∀ i ∈ s, (r i : ℝ) ≤ L) (hkL : (k : ℝ) ≤ L)
  (hT : 0 < T) :
  ‖(∫ t in -T..T, ∑ i ∈ s,
    c i * zh0 (Real.log (r i : ℝ))
     (Real.log ((k : ℝ) + 1 / 2)) t) -
   ∑ i ∈ s, c i * (if r i ≤ k then (Real.pi : ℂ) else 0)‖ ≤
   (2 * L / (T * Real.log (4 / 3 : ℝ))) *
    ∑ i ∈ s, ‖c i‖ := by
 have hint (i : ι) (hi : i ∈ s) :
   IntervalIntegrable
    (fun t : ℝ => c i *
     zh0 (Real.log (r i : ℝ))
      (Real.log ((k : ℝ) + 1 / 2)) t) volume (-T) T := by
  apply Continuous.intervalIntegrable
  unfold zh0
  fun_prop
 rw [intervalIntegral.integral_finsetSum hint]
 simp_rw [intervalIntegral.integral_const_mul]
 rw [← Finset.sum_sub_distrib]
 calc
  ‖∑ i ∈ s,
    (c i * (∫ t in -T..T,
     zh0 (Real.log (r i : ℝ))
      (Real.log ((k : ℝ) + 1 / 2)) t) -
     c i * (if r i ≤ k then (Real.pi : ℂ) else 0))‖ ≤
    ∑ i ∈ s,
     ‖c i‖ * (2 * L / (T * Real.log (4 / 3 : ℝ))) := by
   apply norm_sum_le_of_le
   intro i hi
   rw [← mul_sub, norm_mul]
   exact mul_le_mul_of_nonneg_left
    (zeP0
     (hr i hi) hk hL (hrL i hi) hkL hT)
    (norm_nonneg _)
  _ = (2 * L / (T * Real.log (4 / 3 : ℝ))) *
    ∑ i ∈ s, ‖c i‖ := by
   rw [← Finset.sum_mul]
   ring
noncomputable def natLogTwist (n : ℕ) (t : ℝ) : ℂ :=
 Complex.exp (-Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))
lemma zeW0 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
  natLogTwist (m * n) t = natLogTwist m t * natLogTwist n t := by
 unfold natLogTwist
 rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add]
 rw [← Complex.exp_add]
 congr 1
 push_cast
 ring
@[simp] theorem zeX0 (n : ℕ) (t : ℝ) :
  ‖natLogTwist n t‖ = 1 := by
 unfold natLogTwist
 have hphase : -Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ) =
   ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring
 rw [hphase, Complex.norm_exp_ofReal_mul_I]
lemma zeY0
  (q : ℕ) (χ : DirichletCharacter ℂ q)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ)
  {k : ℕ} {L T : ℝ}
  (hk : 0 < k) (hL : 0 < L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T)
  (hmPos : ∀ m ∈ sm, 0 < m)
  (hnPos : ∀ n ∈ sn, 0 < n)
  (hprod : ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ L) :
  ‖(∫ t in -T..T,
    ((Real.log ((k : ℝ) + 1 / 2) *
     Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
     (∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n))) -
   (Real.pi : ℂ) *
    (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
     a m * b n * χ (m * n))‖ ≤
   2 * L / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
 classical
 let s := sm ×ˢ sn
 let r : ℕ × ℕ → ℕ := fun x => x.1 * x.2
 let c : ℕ × ℕ → ℂ := fun x => a x.1 * b x.2 * χ (x.1 * x.2)
 have hr : ∀ x ∈ s, 0 < r x := by
  intro x hx
  rw [Finset.mem_product] at hx
  exact Nat.mul_pos (hmPos x.1 hx.1) (hnPos x.2 hx.2)
 have hrL : ∀ x ∈ s, (r x : ℝ) ≤ L := by
  intro x hx
  rw [Finset.mem_product] at hx
  exact hprod x.1 hx.1 x.2 hx.2
 have hagg := zeV0
  s r c hr hk hL hrL hkL hT
 have hintegrand (t : ℝ) :
   (∑ x ∈ s, c x *
    zh0 (Real.log (r x : ℝ))
     (Real.log ((k : ℝ) + 1 / 2)) t) =
    ((Real.log ((k : ℝ) + 1 / 2) *
     Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
     (∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)) := by
  rw [Finset.sum_product]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hmm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hnn
  simp only [c, r, zh0]
  change (a m * b n * χ (m * n)) *
    (natLogTwist (m * n) t *
     ((Real.log ((k : ℝ) + 1 / 2) *
      Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ)) = _
  rw [zeW0 (hmPos m hmm) (hnPos n hnn)]
  ring
 have hcutoff :
   (∑ x ∈ s, c x * (if r x ≤ k then (Real.pi : ℂ) else 0)) =
    (Real.pi : ℂ) *
     (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
      a m * b n * χ (m * n)) := by
  rw [Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _hmm
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hnn
  by_cases hmn : m * n ≤ k <;> simp [r, c, hmn]
  ring
 have hcoeff :
   (∑ x ∈ s, ‖c x‖) ≤
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro m _hmm
  apply Finset.sum_le_sum
  intro n _hnn
  simp only [c, norm_mul]
  calc
   ‖a m‖ * ‖b n‖ * ‖χ (m * n)‖ ≤ ‖a m‖ * ‖b n‖ * 1 :=
    mul_le_mul_of_nonneg_left (χ.norm_le_one _)
     (mul_nonneg (norm_nonneg _) (norm_nonneg _))
   _ = ‖a m‖ * ‖b n‖ := mul_one _
 have herror : 0 ≤ 2 * L / (T * Real.log (4 / 3 : ℝ)) := by positivity
 rw [intervalIntegral.integral_congr (fun t _ => hintegrand t), hcutoff] at hagg
 calc
  ‖(∫ t in -T..T,
    ((Real.log ((k : ℝ) + 1 / 2) *
     Real.sinc (Real.log ((k : ℝ) + 1 / 2) * t) : ℝ) : ℂ) *
     (∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n))) -
   (Real.pi : ℂ) *
    (∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
     a m * b n * χ (m * n))‖ ≤
    2 * L / (T * Real.log (4 / 3 : ℝ)) * ∑ x ∈ s, ‖c x‖ := hagg
  _ ≤ 2 * L / (T * Real.log (4 / 3 : ℝ)) *
    ((∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)) :=
   mul_le_mul_of_nonneg_left hcoeff herror
  _ = 2 * L / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by ring
lemma zeZ0
  (q : ℕ) (χ : DirichletCharacter ℂ q)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ)
  {k : ℕ} {L T : ℝ}
  (hk : 0 < k) (hL : 0 < L) (hkL : (k : ℝ) ≤ L) (hT : 0 < T)
  (hmPos : ∀ m ∈ sm, 0 < m)
  (hnPos : ∀ n ∈ sn, 0 < n)
  (hprod : ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ L) :
  Real.pi *
    ‖∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
     a m * b n * χ (m * n)‖ ≤
   (∫ t in -T..T,
    perronEnvelope (Real.log (2 * L)) t *
     ‖∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)‖) +
   2 * L / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
 classical
 let beta : ℝ := Real.log ((k : ℝ) + 1 / 2)
 let B : ℝ := Real.log (2 * L)
 let rect : ℝ → ℂ := fun t =>
  ∑ m ∈ sm, ∑ n ∈ sn,
   (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)
 let cutoff : ℂ :=
  ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
   a m * b n * χ (m * n)
 let error : ℝ := 2 * L / (T * Real.log (4 / 3 : ℝ)) *
  (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)
 have hbeta : 0 < beta := by
  apply Real.log_pos
  have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith
 have hbetaB : beta ≤ B :=
  zeN0 hk hL hkL
 have hB : 0 ≤ B := hbeta.le.trans hbetaB
 have hraw :
   ‖(∫ t in -T..T,
     ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t) -
    (Real.pi : ℂ) * cutoff‖ ≤ error := by
  simpa only [beta, rect, cutoff, error] using
   zeY0
    q χ sm sn a b hk hL hkL hT hmPos hnPos hprod
 have hrect : Continuous rect := by
  dsimp only [rect, natLogTwist]
  fun_prop
 have hbound : IntervalIntegrable
   (fun t => perronEnvelope B t * ‖rect t‖) volume (-T) T :=
  ((zbc0 hB).mul hrect.norm).intervalIntegrable _ _
 have hintegral :
   ‖∫ t in -T..T,
    ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t‖ ≤
    ∫ t in -T..T, perronEnvelope B t * ‖rect t‖ := by
  apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ hbound
  filter_upwards with t ht
  have hkernel := zeU0 hbeta.le hbetaB t
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul] using
   mul_le_mul_of_nonneg_right hkernel (norm_nonneg (rect t))
 let I : ℂ := ∫ t in -T..T,
  ((beta * Real.sinc (beta * t) : ℝ) : ℂ) * rect t
 have htriangle : ‖(Real.pi : ℂ) * cutoff‖ ≤
   ‖I‖ + ‖I - (Real.pi : ℂ) * cutoff‖ := by
  simpa only [sub_sub_cancel] using
   norm_sub_le I (I - (Real.pi : ℂ) * cutoff)
 calc
  Real.pi * ‖∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
    a m * b n * χ (m * n)‖ = ‖(Real.pi : ℂ) * cutoff‖ := by
   rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  _ ≤ ‖I‖ + ‖I - (Real.pi : ℂ) * cutoff‖ := htriangle
  _ ≤ (∫ t in -T..T, perronEnvelope B t * ‖rect t‖) + error :=
   add_le_add (by simpa only [I] using hintegral)
    (by simpa only [I] using hraw)
  _ = (∫ t in -T..T,
    perronEnvelope (Real.log (2 * L)) t *
     ‖∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) * χ (m * n)‖) +
    2 * L / (T * Real.log (4 / 3 : ℝ)) *
     (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
   rfl
end
end BoundedGaps.Maynard
end
section
open MeasureTheory
open scoped Interval BigOperators
namespace BoundedGaps.Maynard
noncomputable section
def zK0
  (k q : ℕ) (χ : DirichletCharacter ℂ q)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
 ∑ m ∈ sm, ∑ n ∈ sn.filter (fun n => m * n ≤ k),
  a m * b n * χ (m * n)
noncomputable def zn0
  (K q : ℕ) (χ : DirichletCharacter ℂ q)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ) : ℝ :=
 if hK : 1 ≤ K then
  (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK)
   (fun k => ‖zK0 k q χ sm sn a b‖)
 else 0
lemma zfa0
  (K q : ℕ) (χ : DirichletCharacter ℂ q)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ) :
  0 ≤ zn0 K q χ sm sn a b := by
 unfold zn0
 split_ifs with hK
 ·exact (norm_nonneg _).trans
   (Finset.le_sup'
    (fun k => ‖zK0 k q χ sm sn a b‖)
    (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩))
 ·exact le_rfl
lemma zfb0
  {K q : ℕ} (hK : 0 < K) (χ : DirichletCharacter ℂ q)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
  (hmPos : ∀ m ∈ sm, 0 < m)
  (hnPos : ∀ n ∈ sn, 0 < n)
  (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
  Real.pi * zn0 K q χ sm sn a b ≤
   (∫ t in -T..T,
    perronEnvelope (Real.log (2 * (K : ℝ))) t *
     ‖∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) * (b n * natLogTwist n t) *
       χ (m * n)‖) +
   2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
 let s := Finset.Icc 1 K
 let f : ℕ → ℝ := fun k => ‖zK0 k q χ sm sn a b‖
 have hKone : 1 ≤ K := hK
 have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hKone⟩⟩
 obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hs f
 have hkBounds := Finset.mem_Icc.mp hk
 have hkKReal : (k : ℝ) ≤ (K : ℝ) := by
  exact_mod_cast hkBounds.2
 have hprodReal :
   ∀ m ∈ sm, ∀ n ∈ sn, ((m * n : ℕ) : ℝ) ≤ (K : ℝ) := by
  intro m hm n hn
  exact_mod_cast hprod m hm n hn
 have hfixed :=
  zeZ0
   q χ sm sn a b hkBounds.1 (by positivity) hkKReal hT
    hmPos hnPos hprodReal
 rw [zn0, dif_pos hKone]
 change Real.pi * s.sup' hs f ≤ _
 rw [hmax]
 simpa only [f, zK0] using hfixed
end
end BoundedGaps.Maynard
end
section
open MeasureTheory
open scoped Interval BigOperators
namespace BoundedGaps.Maynard
noncomputable section
lemma zfc0 (Q : ℕ) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    (Fintype.card (za0 q) : ℝ)) ≤ (Q : ℝ) ^ 2 := by
 calc
  (∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
     (Fintype.card (za0 q) : ℝ)) ≤
    ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) := by
   apply Finset.sum_le_sum
   intro q hq
   have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
   have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
   calc
    (q : ℝ) / (q.totient : ℝ) *
      (Fintype.card (za0 q) : ℝ) ≤
      (q : ℝ) / (q.totient : ℝ) * (q.totient : ℝ) := by
     gcongr
     exact_mod_cast zbq0 hqpos
    _ = (q : ℝ) := by field_simp
  _ ≤ ∑ _q ∈ Finset.Ioc 0 Q, (Q : ℝ) := by
   apply Finset.sum_le_sum
   intro q hq
   exact_mod_cast (Finset.mem_Ioc.mp hq).2
  _ = (Q : ℝ) ^ 2 := by
   simp [Nat.card_Ioc]
   ring
lemma zfd0
  {K : ℕ} (hK : 0 < K) (Q : ℕ)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
  (hmPos : ∀ m ∈ sm, 0 < m)
  (hnPos : ∀ n ∈ sn, 0 < n)
  (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
  Real.pi *
    (∑ q ∈ Finset.Ioc 0 Q,
     (q : ℝ) / (q.totient : ℝ) *
      ∑ ψ : za0 q,
       zn0 K q ψ.1 sm sn a b) ≤
   (∫ t in -T..T,
    perronEnvelope (Real.log (2 * (K : ℝ))) t *
     ∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
       ∑ ψ : za0 q,
        ‖∑ m ∈ sm, ∑ n ∈ sn,
         (a m * natLogTwist m t) *
          (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
   (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)) * (Q : ℝ) ^ 2 := by
 let weight : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ)
 let rect : (q : ℕ) → za0 q → ℝ → ℂ :=
  fun _q ψ t => ∑ m ∈ sm, ∑ n ∈ sn,
   (a m * natLogTwist m t) * (b n * natLogTwist n t) * ψ.1 (m * n)
 let envelope : ℝ → ℝ := perronEnvelope (Real.log (2 * (K : ℝ)))
 let f : (q : ℕ) → za0 q → ℝ → ℝ :=
  fun q ψ t => envelope t * ‖rect q ψ t‖
 let error : ℝ := 2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) *
  (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖)
 have hB : 0 ≤ Real.log (2 * (K : ℝ)) := by
  apply Real.log_nonneg
  have hKone : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  nlinarith
 have hrect (q : ℕ) (ψ : za0 q) :
   Continuous (rect q ψ) := by
  dsimp only [rect, natLogTwist]
  fun_prop
 have hf (q : ℕ) (ψ : za0 q) : Continuous (f q ψ) := by
  exact (zbc0 hB).mul (hrect q ψ).norm
 have hweight {q : ℕ} (hq : q ∈ Finset.Ioc 0 Q) : 0 ≤ weight q := by
  have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
  have hphi : 0 < (q.totient : ℝ) := by
   exact_mod_cast Nat.totient_pos.mpr hqpos
  exact div_nonneg (Nat.cast_nonneg q) hphi.le
 have hfixed (q : ℕ) (_hq : q ∈ Finset.Ioc 0 Q)
   (ψ : za0 q) :
   Real.pi * zn0 K q ψ.1 sm sn a b ≤
    (∫ t in -T..T, f q ψ t) + error := by
  simpa only [f, envelope, rect, error] using
   zfb0
    hK ψ.1 sm sn a b hT hmPos hnPos hprod
 have hsum :
   (∑ q ∈ Finset.Ioc 0 Q, weight q *
    ∑ ψ : za0 q,
     Real.pi * zn0 K q ψ.1 sm sn a b) ≤
   ∑ q ∈ Finset.Ioc 0 Q, weight q *
    ∑ ψ : za0 q,
     ((∫ t in -T..T, f q ψ t) + error) := by
  apply Finset.sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left _ (hweight hq)
  apply Finset.sum_le_sum
  intro ψ _hψ
  exact hfixed q hq ψ
 have hinterchange :
   (∑ q ∈ Finset.Ioc 0 Q, weight q *
    ∑ ψ : za0 q, ∫ t in -T..T, f q ψ t) =
   ∫ t in -T..T,
    ∑ q ∈ Finset.Ioc 0 Q, weight q *
     ∑ ψ : za0 q, f q ψ t := by
  symm
  rw [intervalIntegral.integral_finsetSum]
  ·apply Finset.sum_congr rfl
   intro q _hq
   rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum]
   intro ψ _hψ
   exact (hf q ψ).intervalIntegrable _ _
  ·intro q _hq
   have hsumContinuous : Continuous (fun t =>
     ∑ ψ : za0 q, f q ψ t) :=
    continuous_finsetSum Finset.univ (fun ψ _hψ => hf q ψ)
   exact (continuous_const.mul hsumContinuous).intervalIntegrable _ _
 have hmass :
   (∑ q ∈ Finset.Ioc 0 Q, weight q *
    (Fintype.card (za0 q) : ℝ)) ≤ (Q : ℝ) ^ 2 := by
  simpa only [weight] using zfc0 Q
 have herror : 0 ≤ error := by
  dsimp only [error]
  positivity
 calc
  Real.pi *
    (∑ q ∈ Finset.Ioc 0 Q, weight q *
     ∑ ψ : za0 q,
      zn0 K q ψ.1 sm sn a b) =
    ∑ q ∈ Finset.Ioc 0 Q, weight q *
     ∑ ψ : za0 q,
      Real.pi * zn0 K q ψ.1 sm sn a b := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro q _hq
   calc
    Real.pi * (weight q *
      ∑ ψ : za0 q,
       zn0 K q ψ.1 sm sn a b) =
      weight q * (Real.pi *
       ∑ ψ : za0 q,
        zn0 K q ψ.1 sm sn a b) := by
     ring
    _ = weight q *
      ∑ ψ : za0 q,
       Real.pi * zn0 K q ψ.1 sm sn a b := by
     rw [Finset.mul_sum]
  _ ≤ ∑ q ∈ Finset.Ioc 0 Q, weight q *
     ∑ ψ : za0 q,
      ((∫ t in -T..T, f q ψ t) + error) := hsum
  _ = (∑ q ∈ Finset.Ioc 0 Q, weight q *
     ∑ ψ : za0 q, ∫ t in -T..T, f q ψ t) +
    error * (∑ q ∈ Finset.Ioc 0 Q, weight q *
     (Fintype.card (za0 q) : ℝ)) := by
   simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_add]
   rw [Finset.sum_add_distrib]
   congr 1
   calc
    (∑ q ∈ Finset.Ioc 0 Q,
      weight q * ((Fintype.card (za0 q) : ℝ) * error)) =
      ∑ q ∈ Finset.Ioc 0 Q,
       (weight q * (Fintype.card (za0 q) : ℝ)) * error := by
     apply Finset.sum_congr rfl
     intro q _hq
     ring
    _ = (∑ q ∈ Finset.Ioc 0 Q,
       weight q * (Fintype.card (za0 q) : ℝ)) * error := by
     rw [Finset.sum_mul]
    _ = error * (∑ q ∈ Finset.Ioc 0 Q,
       weight q * (Fintype.card (za0 q) : ℝ)) := by ring
  _ = (∫ t in -T..T,
     ∑ q ∈ Finset.Ioc 0 Q, weight q *
      ∑ ψ : za0 q, f q ψ t) +
    error * (∑ q ∈ Finset.Ioc 0 Q, weight q *
     (Fintype.card (za0 q) : ℝ)) := by
   rw [hinterchange]
  _ ≤ (∫ t in -T..T,
     ∑ q ∈ Finset.Ioc 0 Q, weight q *
      ∑ ψ : za0 q, f q ψ t) +
    error * (Q : ℝ) ^ 2 := by gcongr
  _ = _ := by
   dsimp only [weight, error]
   congr 1
   apply intervalIntegral.integral_congr
   intro t _ht
   dsimp only [f, envelope, rect]
   simp_rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro q _hq
   apply Finset.sum_congr rfl
   intro ψ _hψ
   ring
lemma zfe0
  {K : ℕ} (hK : 0 < K) (Q : ℕ)
  (sm sn : Finset ℕ) (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
  (hmPos : ∀ m ∈ sm, 0 < m)
  (hnPos : ∀ n ∈ sn, 0 < n)
  (hprod : ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ K) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    ∑ ψ : za0 q,
     zn0 K q ψ.1 sm sn a b) ≤
   1 / Real.pi *
    (∫ t in -T..T,
     perronEnvelope (Real.log (2 * (K : ℝ))) t *
      ∑ q ∈ Finset.Ioc 0 Q,
       (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : za0 q,
         ‖∑ m ∈ sm, ∑ n ∈ sn,
          (a m * natLogTwist m t) *
           (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
   2 * (K : ℝ) * (Q : ℝ) ^ 2 /
     (Real.pi * Real.log (4 / 3 : ℝ) * T) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
 let S : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
  (q : ℝ) / (q.totient : ℝ) *
   ∑ ψ : za0 q,
    zn0 K q ψ.1 sm sn a b
 let I : ℝ := ∫ t in -T..T,
  perronEnvelope (Real.log (2 * (K : ℝ))) t *
   ∑ q ∈ Finset.Ioc 0 Q,
    (q : ℝ) / (q.totient : ℝ) *
     ∑ ψ : za0 q,
      ‖∑ m ∈ sm, ∑ n ∈ sn,
       (a m * natLogTwist m t) *
        (b n * natLogTwist n t) * ψ.1 (m * n)‖
 let A : ℝ := ∑ m ∈ sm, ‖a m‖
 let B : ℝ := ∑ n ∈ sn, ‖b n‖
 have hraw : Real.pi * S ≤
   I + (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) * A * B) *
    (Q : ℝ) ^ 2 := by
  simpa only [S, I, A, B] using
   zfd0
    hK Q sm sn a b hT hmPos hnPos hprod
 calc
  S ≤ (I + (2 * (K : ℝ) / (T * Real.log (4 / 3 : ℝ)) * A * B) *
    (Q : ℝ) ^ 2) / Real.pi := by
   rw [le_div_iff₀ Real.pi_pos]
   simpa only [mul_comm] using hraw
  _ = 1 / Real.pi * I +
    2 * (K : ℝ) * (Q : ℝ) ^ 2 /
      (Real.pi * Real.log (4 / 3 : ℝ) * T) * A * B := by
   have hlog : Real.log (4 / 3 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num)).ne'
   field_simp [Real.pi_ne_zero, hT.ne', hlog]
  _ = _ := by rfl
lemma zff0
  (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
  (sm sn : Finset ℕ)
  (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
  (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
  (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    ∑ ψ : za0 q,
     zn0
      ((m0 + M) * (n0 + N)) q ψ.1 sm sn a b) ≤
   1 / Real.pi *
    (∫ t in -T..T,
     perronEnvelope
       (Real.log (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) t *
      ∑ q ∈ Finset.Ioc 0 Q,
       (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : za0 q,
         ‖∑ m ∈ sm, ∑ n ∈ sn,
          (a m * natLogTwist m t) *
           (b n * natLogTwist n t) * ψ.1 (m * n)‖) +
   2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ) * (Q : ℝ) ^ 2 /
     (Real.pi * Real.log (4 / 3 : ℝ) * T) *
    (∑ m ∈ sm, ‖a m‖) * (∑ n ∈ sn, ‖b n‖) := by
 have hmUpperPos : 0 < m0 + M := by omega
 have hnUpperPos : 0 < n0 + N := by omega
 have hK : 0 < (m0 + M) * (n0 + N) :=
  Nat.mul_pos hmUpperPos hnUpperPos
 have hmPos : ∀ m ∈ sm, 0 < m := by
  intro m hm
  have hmBounds := Finset.mem_Ioc.mp (hsm hm)
  omega
 have hnPos : ∀ n ∈ sn, 0 < n := by
  intro n hn
  have hnBounds := Finset.mem_Ioc.mp (hsn hn)
  omega
 have hprod :
   ∀ m ∈ sm, ∀ n ∈ sn, m * n ≤ (m0 + M) * (n0 + N) := by
  intro m hm n hn
  exact Nat.mul_le_mul
   (Finset.mem_Ioc.mp (hsm hm)).2
   (Finset.mem_Ioc.mp (hsn hn)).2
 exact zfe0
  hK Q sm sn a b hT hmPos hnPos hprod
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
def zW0 (q : ℕ) : Finset ℕ :=
 (Finset.range q).filter (Nat.Coprime · q)
lemma zbV0 {q : ℕ} (hq : 0 < q) :
  (zW0 q).Nonempty := by
 by_cases hq1 : q = 1
 ·subst q
  simp [zW0]
 ·have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have h1q : 1 < q :=
   Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
  refine ⟨1, ?_⟩
  simp [zW0, h1q]
def primeCountUpTo (x q a : ℕ) : ℕ :=
 ((Finset.range (x + 1)).filter
  (fun n => n.Prime ∧ n % q = a % q)).card
def zbW0 (x : ℕ) : ℕ :=
 Nat.primeCounting x
noncomputable def zX0 (x q a : ℕ) : ℝ :=
 |(primeCountUpTo x q a : ℝ) -
  (zbW0 x : ℝ) / (Nat.totient q : ℝ)|
noncomputable def zD0 (x q : ℕ) : ℝ :=
 if hq : 0 < q then
  (zW0 q).sup' (zbV0 hq)
   (zX0 x q)
 else 0
noncomputable def modulusCutoff (θ : ℝ) (x : ℕ) : ℕ :=
 ⌊Real.rpow (x : ℝ) θ⌋₊
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.vonMangoldt
noncomputable def zY0 (q a n : ℕ) : ℂ :=
 ∑ χ : DirichletCharacter ℂ q,
  χ (a : ZMod q)⁻¹ * χ (n : ZMod q)
lemma zfg0
  {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
  zY0 q a n =
   if (a : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0 := by
 unfold zY0
 have hunit : IsUnit (a : ZMod q) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ha
 simpa using
  (DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit (n : ZMod q))
lemma zfh0
  {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
  zY0 q a n =
   if a % q = n % q then (q.totient : ℂ) else 0 := by
 rw [zfg0 ha]
 congr 1
 simpa using (ZMod.natCast_eq_natCast_iff' a n q)
lemma zfi0
  {q a n : ℕ} [NeZero q] (ha : Nat.Coprime a q) :
  (q.totient : ℂ)⁻¹ * zY0 q a n =
   if a % q = n % q then 1 else 0 := by
 rw [zfh0 ha]
 split_ifs
 ·rw [inv_mul_cancel₀]
  norm_num [Nat.totient_pos.mpr q.pos_of_neZero, NeZero.ne q]
 ·simp
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
def dyadicBlock (alpha : ℕ) : Finset ℕ :=
 Finset.Ioc (2 ^ alpha) (2 ^ (alpha + 1))
def zl0 (X : ℕ) : Finset ℕ :=
 Finset.range (Nat.log 2 X + 1)
lemma zbX0
  {t alpha : ℕ} (ht : 2 ≤ t) :
  t ∈ dyadicBlock alpha ↔ Nat.log 2 (t - 1) = alpha := by
 rw [dyadicBlock, Finset.mem_Ioc]
 constructor
 ·intro hblock
  apply Nat.log_eq_of_pow_le_of_lt_pow
  ·omega
  ·omega
 ·intro hlog
  have htPred : t - 1 ≠ 0 := by omega
  have hlower := Nat.pow_log_le_self 2 htPred
  have hupper := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (t - 1)
  rw [hlog] at hlower hupper
  constructor
  ·omega
  ·simpa only [Nat.succ_eq_add_one] using (show t ≤ 2 ^ alpha.succ by omega)
lemma zbs0
  {A : Type*} [AddCommMonoid A] {X : ℕ}
  (s : Finset ℕ) (hs : ∀ t ∈ s, 2 ≤ t ∧ t ≤ X)
  (f : ℕ → A) :
  (∑ t ∈ s, f t) =
   ∑ alpha ∈ zl0 X,
    ∑ t ∈ s.filter (fun t ↦ t ∈ dyadicBlock alpha), f t := by
 let exponent : ℕ → ℕ := fun t ↦ Nat.log 2 (t - 1)
 have hmaps : ∀ t ∈ s, exponent t ∈ zl0 X := by
  intro t ht
  rw [zl0, Finset.mem_range]
  have htX := (hs t ht).2
  have hlog : Nat.log 2 (t - 1) ≤ Nat.log 2 X :=
   Nat.log_mono_right (by omega)
  exact Nat.lt_succ_of_le hlog
 have hfiber (alpha : ℕ) :
   s.filter (fun t ↦ t ∈ dyadicBlock alpha) =
    s.filter (fun t ↦ exponent t = alpha) := by
  ext t
  simp only [Finset.mem_filter]
  constructor
  ·rintro ⟨ht, hblock⟩
   exact ⟨ht, (zbX0 (hs t ht).1).mp hblock⟩
  ·rintro ⟨ht, hlog⟩
   exact ⟨ht, (zbX0 (hs t ht).1).mpr hlog⟩
 symm
 calc
  (∑ alpha ∈ zl0 X,
    ∑ t ∈ s.filter (fun t ↦ t ∈ dyadicBlock alpha), f t) =
    ∑ alpha ∈ zl0 X,
     ∑ t ∈ s.filter (fun t ↦ exponent t = alpha), f t := by
   apply Finset.sum_congr rfl
   intro alpha _halpha
   rw [hfiber]
  _ = ∑ t ∈ s, f t :=
   Finset.sum_fiberwise_of_maps_to hmaps f
lemma zfj0
  {X : ℕ} (hX : 0 < X) :
  ((zl0 X).card : ℝ) ≤
   Real.log (2 * (X : ℝ)) / Real.log 2 := by
 have hpowNat : 2 ^ (Nat.log 2 X + 1) ≤ 2 * X := by
  calc
   2 ^ (Nat.log 2 X + 1) = 2 ^ Nat.log 2 X * 2 := by rw [pow_succ]
   _ ≤ X * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hX.ne')
   _ = 2 * X := Nat.mul_comm X 2
 have hpowReal :
   (2 : ℝ) ^ (Nat.log 2 X + 1) ≤ 2 * (X : ℝ) := by
  exact_mod_cast hpowNat
 have hlog := Real.log_le_log
  (pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 2 X + 1)) hpowReal
 rw [Real.log_pow] at hlog
 rw [zl0, Finset.card_range]
 exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog
end BoundedGaps.Maynard
end
section
open MeasureTheory
open scoped Interval
namespace BoundedGaps.Maynard
noncomputable section
lemma zfk0 (B t : ℝ) :
  0 ≤ perronEnvelope B t := by
 simp only [perronEnvelope]
 split_ifs
 ·positivity
 ·exact inv_nonneg.mpr (le_max_of_le_left (abs_nonneg t))
lemma zfl0
  {B T : ℝ} (hB : 0 < B) (hT : 0 < T) (hBT : 1 ≤ T * B) :
  (∫ t in -T..T, perronEnvelope B t) =
   2 * Real.log (Real.exp 1 * T * B) := by
 have hinvT : B⁻¹ ≤ T := (inv_le_iff_one_le_mul₀ hB).2 hBT
 have hcont : Continuous (perronEnvelope B) := zbc0 hB.le
 have hzeroInv : (∫ t in 0..B⁻¹, perronEnvelope B t) = 1 := by
  rw [intervalIntegral.integral_congr (f := perronEnvelope B)
   (g := fun _ ↦ B)]
  ·simp [hB.ne']
  ·intro t ht
   rw [Set.uIcc_of_le (inv_nonneg.mpr hB.le)] at ht
   rw [perronEnvelope, if_neg hB.ne', abs_of_nonneg ht.1,
    max_eq_right ht.2, inv_inv]
 have hinvTop : (∫ t in B⁻¹..T, perronEnvelope B t) =
   Real.log (T * B) := by
  rw [intervalIntegral.integral_congr (f := perronEnvelope B)
   (g := fun t ↦ t⁻¹)]
  ·rw [integral_inv_of_pos (inv_pos.mpr hB) hT]
   congr 1
   field_simp
  ·intro t ht
   rw [Set.uIcc_of_le hinvT] at ht
   have ht0 : 0 ≤ t := (inv_pos.mpr hB).le.trans ht.1
   rw [perronEnvelope, if_neg hB.ne', abs_of_nonneg ht0,
    max_eq_left ht.1]
 have hzeroTop : (∫ t in 0..T, perronEnvelope B t) =
   1 + Real.log (T * B) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
   (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
   hzeroInv, hinvTop]
 have hneg : (∫ t in -T..0, perronEnvelope B t) =
   ∫ t in 0..T, perronEnvelope B t := by
  calc
   (∫ t in -T..0, perronEnvelope B t) =
     ∫ t in 0..T, perronEnvelope B (-t) := by
      symm
      have h := intervalIntegral.integral_comp_neg
       (a := 0) (b := T) (f := perronEnvelope B)
      rw [neg_zero] at h
      exact h
   _ = ∫ t in 0..T, perronEnvelope B t := by
    apply intervalIntegral.integral_congr
    intro t _ht
    simp [perronEnvelope]
 rw [← intervalIntegral.integral_add_adjacent_intervals
   (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
  hneg, hzeroTop]
 have hTB : T * B ≠ 0 := mul_ne_zero hT.ne' hB.ne'
 rw [show Real.exp 1 * T * B = Real.exp 1 * (T * B) by ring,
  Real.log_mul (Real.exp_ne_zero 1) hTB, Real.log_exp]
 ring
end
end BoundedGaps.Maynard
end
section
open MeasureTheory
open scoped Interval BigOperators
namespace BoundedGaps.Maynard
noncomputable section
lemma zfm0
  (Q m0 M n0 N : ℕ) (sm sn : Finset ℕ)
  (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
  (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
  (a b : ℕ → ℂ) (t : ℝ) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    ∑ psi : za0 q,
     ‖∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) *
       (b n * natLogTwist n t) * psi.1 (m * n)‖) ≤
   Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
 simpa only [norm_mul, zeX0, mul_one] using
  zew0
   Q m0 M n0 N sm sn hsm hsn
    (fun m ↦ a m * natLogTwist m t)
    (fun n ↦ b n * natLogTwist n t)
private lemma zfn0
  {α : Type*} (s : Finset α) (a : α → ℂ) :
  (∑ x ∈ s, ‖a x‖) ≤
   Real.sqrt (s.card : ℝ) * Real.sqrt (∑ x ∈ s, ‖a x‖ ^ 2) := by
 have h := Real.sum_mul_le_sqrt_mul_sqrt s
  (fun x ↦ ‖a x‖) (fun _x ↦ (1 : ℝ))
 simpa only [mul_one, one_pow, Finset.sum_const_zero, Finset.sum_const,
  nsmul_eq_mul, mul_comm] using h
private lemma zbY0
  {m0 M : ℕ} (s : Finset ℕ)
  (hs : s ⊆ Finset.Ioc m0 (m0 + M)) (a : ℕ → ℂ) :
  (∑ x ∈ s, ‖a x‖) ≤
   Real.sqrt (M : ℝ) * Real.sqrt (∑ x ∈ s, ‖a x‖ ^ 2) := by
 have hcardNat : s.card ≤ M := by
  have h := Finset.card_le_card hs
  simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using h
 have hcardReal : (s.card : ℝ) ≤ (M : ℝ) := by
  exact_mod_cast hcardNat
 exact (zfn0 s a).trans
  (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcardReal)
   (Real.sqrt_nonneg _))
private lemma zfo0
  (M N Q : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hQ : 0 ≤ Q) :
  Q ^ 2 ≤ Real.sqrt (M + Q ^ 2) * Real.sqrt (N + Q ^ 2) := by
 have hQM : Q ≤ Real.sqrt (M + Q ^ 2) := by
  rw [Real.le_sqrt hQ (by positivity)]
  linarith
 have hQN : Q ≤ Real.sqrt (N + Q ^ 2) := by
  rw [Real.le_sqrt hQ (by positivity)]
  linarith
 simpa only [pow_two] using
  mul_le_mul hQM hQN hQ (Real.sqrt_nonneg _)
private lemma zfp0
  (m0 M n0 N : ℕ) :
  Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) ≤
   Real.sqrt (((m0 + M) * (n0 + N) : ℕ) : ℝ) := by
 rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
 apply Real.sqrt_le_sqrt
 norm_cast
 exact Nat.mul_le_mul (by omega) (by omega)
noncomputable def zb0 : ℝ :=
 2 / Real.pi *
  (2 + Real.log (Real.log 2 / Real.log (4 / 3 : ℝ))) /
   Real.log 2
noncomputable def zr0 (P : ℝ) : ℝ :=
 P * Real.sqrt P / Real.log (4 / 3 : ℝ)
lemma zbt0
  {P : ℝ} (hP : 1 ≤ P) :
  0 < zr0 P := by
 unfold zr0
 positivity
lemma zfq0
  {P : ℝ} (hP : 1 ≤ P) :
  1 ≤ zr0 P * Real.log (2 * P) := by
 have hc : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
 have hsqrt : 1 ≤ Real.sqrt P := Real.one_le_sqrt.mpr hP
 have hscale : 1 ≤ P * Real.sqrt P := by
  simpa using mul_le_mul hP hsqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
 have harg : (4 / 3 : ℝ) ≤ 2 * P := by nlinarith
 have hlog : Real.log (4 / 3 : ℝ) ≤ Real.log (2 * P) :=
  Real.log_le_log (by norm_num) harg
 have hratio : 1 ≤ Real.log (2 * P) / Real.log (4 / 3 : ℝ) :=
  (le_div_iff₀ hc).2 (by simpa using hlog)
 unfold zr0
 calc
  P * Real.sqrt P / Real.log (4 / 3 : ℝ) * Real.log (2 * P) =
    (P * Real.sqrt P) *
     (Real.log (2 * P) / Real.log (4 / 3 : ℝ)) := by ring
  _ ≥ 1 * 1 := mul_le_mul hscale hratio (by norm_num) (by positivity)
  _ = 1 := one_mul 1
private lemma zfr0
  {A l x : ℝ} (hl : 0 < l) (hlx : l ≤ x)
  (hA : 1 ≤ A + Real.log l) :
  (A + Real.log x) / x ≤ (A + Real.log l) / l := by
 have hx : 0 < x := hl.trans_le hlx
 have hlog : Real.log x - Real.log l ≤ x / l - 1 := by
  rw [← Real.log_div hx.ne' hl.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hl)
 have hlog' : l * (Real.log x - Real.log l) ≤ x - l := by
  calc
   l * (Real.log x - Real.log l) ≤ l * (x / l - 1) :=
    mul_le_mul_of_nonneg_left hlog hl.le
   _ = x - l := by field_simp
 have hdelta : 0 ≤ x - l := sub_nonneg.mpr hlx
 have hdelta' : x - l ≤ (x - l) * (A + Real.log l) :=
  le_mul_of_one_le_right hdelta hA
 rw [div_le_div_iff₀ hx hl]
 calc
  (A + Real.log x) * l =
    (A + Real.log l) * l + l * (Real.log x - Real.log l) := by ring
  _ ≤ (A + Real.log l) * l + (x - l) := by gcongr
  _ ≤ (A + Real.log l) * l + (x - l) * (A + Real.log l) := by gcongr
  _ = (A + Real.log l) * x := by ring
private lemma zfs0 :
  1 ≤
   (2 - (3 / 2 : ℝ) * Real.log 2 - Real.log (Real.log (4 / 3 : ℝ))) +
    Real.log (Real.log 2) := by
 have hc : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
 have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
 have htwoc : 2 * Real.log (4 / 3 : ℝ) ≤ Real.log 2 := by
  calc
   2 * Real.log (4 / 3 : ℝ) = Real.log ((4 / 3 : ℝ) ^ 2) := by
    rw [Real.log_pow]
    norm_num
   _ ≤ Real.log 2 := Real.log_le_log (by positivity) (by norm_num)
 have hratio : (2 : ℝ) ≤ Real.log 2 / Real.log (4 / 3 : ℝ) := by
  rw [le_div_iff₀ hc]
  exact htwoc
 have hlogratio : Real.log 2 ≤
   Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) :=
  Real.log_le_log (by norm_num) hratio
 have hl_one : Real.log 2 ≤ 1 := by
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
 calc
  1 ≤ 2 - (3 / 2 : ℝ) * Real.log 2 + Real.log 2 := by linarith
  _ ≤ 2 - (3 / 2 : ℝ) * Real.log 2 +
    Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) := by linarith
  _ = (2 - (3 / 2 : ℝ) * Real.log 2 -
     Real.log (Real.log (4 / 3 : ℝ))) +
    Real.log (Real.log 2) := by
   rw [Real.log_div hl.ne' hc.ne']
   ring
lemma zft0
  {P : ℝ} (hP : 1 ≤ P) :
  2 / Real.pi *
    (Real.log
      (Real.exp 1 * zr0 P *
       Real.log (2 * P)) +
     P * Real.sqrt P /
      (Real.log (4 / 3 : ℝ) * zr0 P)) /
    Real.log (2 * P) ≤
   zb0 := by
 let c : ℝ := Real.log (4 / 3 : ℝ)
 let l : ℝ := Real.log 2
 let x : ℝ := Real.log (2 * P)
 let A : ℝ := 2 - (3 / 2 : ℝ) * l - Real.log c
 have hPpos : 0 < P := zero_lt_one.trans_le hP
 have hsqrt : 0 < Real.sqrt P := Real.sqrt_pos.2 hPpos
 have hc : 0 < c := Real.log_pos (by norm_num)
 have hl : 0 < l := Real.log_pos (by norm_num)
 have htwoP : (2 : ℝ) ≤ 2 * P := by nlinarith
 have hx : 0 < x := Real.log_pos (by nlinarith)
 have hlx : l ≤ x := Real.log_le_log (by norm_num) htwoP
 have hlogP : x = l + Real.log P := by
  dsimp only [x, l]
  rw [Real.log_mul (by norm_num) hPpos.ne']
 have hsecond :
   P * Real.sqrt P /
     (c * zr0 P) = 1 := by
  dsimp only [zr0, c]
  field_simp
 have hlogTime :
   Real.log (zr0 P) =
    Real.log P + Real.log (Real.sqrt P) - Real.log c := by
  rw [zr0,
   Real.log_div (mul_ne_zero hPpos.ne' hsqrt.ne') hc.ne',
   Real.log_mul hPpos.ne' hsqrt.ne']
 have hlogArg :
   Real.log (Real.exp 1 * zr0 P * x) =
    1 + (3 / 2 : ℝ) * Real.log P - Real.log c + Real.log x := by
  rw [show Real.exp 1 * zr0 P * x =
    Real.exp 1 * (zr0 P * x) by ring,
   Real.log_mul (Real.exp_ne_zero 1)
    (mul_ne_zero (zbt0 hP).ne' hx.ne'),
   Real.log_exp,
   Real.log_mul (zbt0 hP).ne' hx.ne', hlogTime,
   Real.log_sqrt hPpos.le]
  ring
 have hnorm :
   Real.log (Real.exp 1 * zr0 P * x) +
     P * Real.sqrt P /
      (c * zr0 P) =
    (3 / 2 : ℝ) * x + A + Real.log x := by
  rw [hlogArg, hsecond]
  dsimp only [A]
  rw [hlogP]
  ring
 have hA : 1 ≤ A + Real.log l := by
  simpa only [A, l, c] using zfs0
 have hmain : (A + Real.log x) / x ≤ (A + Real.log l) / l :=
  zfr0 hl hlx hA
 unfold zb0
 change 2 / Real.pi *
   (Real.log (Real.exp 1 * zr0 P * x) +
    P * Real.sqrt P / (c * zr0 P)) / x ≤ _
 rw [hnorm]
 calc
  2 / Real.pi * ((3 / 2 : ℝ) * x + A + Real.log x) / x =
    2 / Real.pi * ((3 / 2 : ℝ) + (A + Real.log x) / x) := by
   field_simp
   ring
  _ ≤ 2 / Real.pi * ((3 / 2 : ℝ) + (A + Real.log l) / l) := by
   gcongr
  _ = 2 / Real.pi *
    (2 + Real.log (Real.log 2 / Real.log (4 / 3 : ℝ))) /
     Real.log 2 := by
   dsimp only [A, l, c]
   rw [Real.log_div hl.ne' hc.ne']
   field_simp
   ring
lemma zfu0
  (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
  (sm sn : Finset ℕ)
  (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
  (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
  (a b : ℕ → ℂ) {T : ℝ} (hT : 0 < T)
  (hregime :
   1 ≤ T * Real.log
    (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    ∑ psi : za0 q,
     zn0
      ((m0 + M) * (n0 + N)) q psi.1 sm sn a b) ≤
   (Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)) *
   (2 / Real.pi * Real.log
     (Real.exp 1 * T *
      Real.log
       (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ))) +
    2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ) *
      Real.sqrt (((m0 + M) * (n0 + N) : ℕ) : ℝ) /
     (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
 let K : ℕ := (m0 + M) * (n0 + N)
 let P : ℝ := (K : ℝ)
 let B : ℝ := Real.log (2 * P)
 let D : ℝ := Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
  Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2)
 let EA : ℝ := Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2)
 let EB : ℝ := Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)
 let G : ℝ := D * EA * EB
 let LA : ℝ := ∑ m ∈ sm, ‖a m‖
 let LB : ℝ := ∑ n ∈ sn, ‖b n‖
 let S : ℝ → ℝ := fun t ↦
  ∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    ∑ psi : za0 q,
     ‖∑ m ∈ sm, ∑ n ∈ sn,
      (a m * natLogTwist m t) *
       (b n * natLogTwist n t) * psi.1 (m * n)‖
 let I : ℝ := ∫ t in -T..T, perronEnvelope B t * S t
 let L : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
  (q : ℝ) / (q.totient : ℝ) *
   ∑ psi : za0 q,
    zn0 K q psi.1 sm sn a b
 have hK : 0 < K := by
  exact Nat.mul_pos (by omega) (by omega)
 have hP : 1 ≤ P := by
  dsimp only [P]
  exact_mod_cast hK
 have hB : 0 < B := by
  dsimp only [B]
  exact Real.log_pos (by nlinarith)
 have hS : Continuous S := by
  dsimp only [S, natLogTwist]
  fun_prop
 have hphase (t : ℝ) : S t ≤ G := by
  simpa only [S, G, D, EA, EB] using
   zfm0
    Q m0 M n0 N sm sn hsm hsn a b t
 have hI : I ≤ 2 * Real.log (Real.exp 1 * T * B) * G := by
  have hf : IntervalIntegrable (fun t ↦ perronEnvelope B t * S t)
    volume (-T) T :=
   ((zbc0 hB.le).mul hS).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun t ↦ perronEnvelope B t * G)
    volume (-T) T :=
   ((zbc0 hB.le).mul continuous_const).intervalIntegrable _ _
  calc
   I ≤ ∫ t in -T..T, perronEnvelope B t * G := by
    dsimp only [I]
    exact intervalIntegral.integral_mono_on (by linarith) hf hg
     (fun t _ht ↦ mul_le_mul_of_nonneg_left (hphase t)
      (zfk0 B t))
   _ = (∫ t in -T..T, perronEnvelope B t) * G := by
    rw [intervalIntegral.integral_mul_const]
   _ = 2 * Real.log (Real.exp 1 * T * B) * G := by
    rw [zfl0 hB hT]
    simpa only [B, P, K] using hregime
 have hbase : L ≤
   1 / Real.pi * I +
    2 * P * (Q : ℝ) ^ 2 /
      (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB := by
  simpa only [L, I, S, B, P, K, LA, LB] using
   zff0
    Q m0 M n0 N hM hN sm sn hsm hsn a b hT
 have hmain : 1 / Real.pi * I ≤
   G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) := by
  calc
   1 / Real.pi * I ≤
     1 / Real.pi *
      (2 * Real.log (Real.exp 1 * T * B) * G) :=
    mul_le_mul_of_nonneg_left hI (by positivity)
   _ = G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) := by ring
 have hLA : LA ≤ Real.sqrt (M : ℝ) * EA := by
  simpa only [LA, EA] using
   zbY0 sm hsm a
 have hLB : LB ≤ Real.sqrt (N : ℝ) * EB := by
  simpa only [LB, EB] using
   zbY0 sn hsn b
 have hQL : (Q : ℝ) ^ 2 ≤ D := by
  simpa only [D] using zfo0
   (M : ℝ) (N : ℝ) (Q : ℝ) (by positivity) (by positivity) (by positivity)
 have hspan : Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt P := by
  simpa only [P, K] using zfp0 m0 M n0 N
 have hLALB : LA * LB ≤
   Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB := by
  calc
   LA * LB ≤ (Real.sqrt (M : ℝ) * EA) *
     (Real.sqrt (N : ℝ) * EB) :=
    mul_le_mul hLA hLB (by positivity) (by positivity)
   _ = Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB := by ring
 have hcore : (Q : ℝ) ^ 2 * LA * LB ≤ D * Real.sqrt P * EA * EB := by
  calc
   (Q : ℝ) ^ 2 * LA * LB ≤ D *
     (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB) := by
    calc
     (Q : ℝ) ^ 2 * LA * LB = (Q : ℝ) ^ 2 * (LA * LB) := by ring
     _ ≤ D * (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * EA * EB) :=
      mul_le_mul hQL hLALB (by positivity) (by positivity)
   _ ≤ D * (Real.sqrt P * EA * EB) := by gcongr
   _ = D * Real.sqrt P * EA * EB := by ring
 have herror :
   2 * P * (Q : ℝ) ^ 2 /
      (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB ≤
    G * (2 * P * Real.sqrt P /
     (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
  have hc : 0 ≤ 2 * P /
    (Real.pi * Real.log (4 / 3 : ℝ) * T) := by positivity
  calc
   2 * P * (Q : ℝ) ^ 2 /
      (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB =
     (2 * P / (Real.pi * Real.log (4 / 3 : ℝ) * T)) *
      ((Q : ℝ) ^ 2 * LA * LB) := by ring
   _ ≤ (2 * P / (Real.pi * Real.log (4 / 3 : ℝ) * T)) *
     (D * Real.sqrt P * EA * EB) :=
    mul_le_mul_of_nonneg_left hcore hc
   _ = G * (2 * P * Real.sqrt P /
     (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by
    dsimp only [G]
    ring
 change L ≤ G *
  (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
   2 * P * Real.sqrt P /
    (Real.pi * Real.log (4 / 3 : ℝ) * T))
 calc
  L ≤ 1 / Real.pi * I +
    2 * P * (Q : ℝ) ^ 2 /
     (Real.pi * Real.log (4 / 3 : ℝ) * T) * LA * LB := hbase
  _ ≤ G * (2 / Real.pi * Real.log (Real.exp 1 * T * B)) +
    G * (2 * P * Real.sqrt P /
     (Real.pi * Real.log (4 / 3 : ℝ) * T)) := add_le_add hmain herror
  _ = G *
    (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
     2 * P * Real.sqrt P /
      (Real.pi * Real.log (4 / 3 : ℝ) * T)) := by ring
end
end BoundedGaps.Maynard
end
section
open scoped BigOperators
namespace BoundedGaps.Maynard
noncomputable section
lemma zE0 : 0 < zb0 := by
 have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
 have hlogFourThirds : 0 < Real.log (4 / 3 : ℝ) :=
  Real.log_pos (by norm_num)
 have hlogCompare : Real.log (4 / 3 : ℝ) < Real.log 2 :=
  Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
 have hratio : 1 < Real.log 2 / Real.log (4 / 3 : ℝ) :=
  (one_lt_div hlogFourThirds).2 hlogCompare
 have hlogRatio : 0 <
   Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) :=
  Real.log_pos hratio
 unfold zb0
 positivity
lemma zbZ0
  (Q m0 M n0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
  (sm sn : Finset ℕ)
  (hsm : sm ⊆ Finset.Ioc m0 (m0 + M))
  (hsn : sn ⊆ Finset.Ioc n0 (n0 + N))
  (a b : ℕ → ℂ) :
  (∑ q ∈ Finset.Ioc 0 Q,
   (q : ℝ) / (q.totient : ℝ) *
    ∑ psi : za0 q,
     zn0
      ((m0 + M) * (n0 + N)) q psi.1 sm sn a b) ≤
   zb0 *
    Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
    Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
    Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) *
    Real.log
     (2 * (((m0 + M) * (n0 + N) : ℕ) : ℝ)) := by
 let K : ℕ := (m0 + M) * (n0 + N)
 let P : ℝ := (K : ℝ)
 let B : ℝ := Real.log (2 * P)
 let T : ℝ := zr0 P
 let G : ℝ := Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
  Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
  Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
  Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2)
 let L : ℝ := ∑ q ∈ Finset.Ioc 0 Q,
  (q : ℝ) / (q.totient : ℝ) *
   ∑ psi : za0 q,
    zn0 K q psi.1 sm sn a b
 have hK : 0 < K := Nat.mul_pos (by omega) (by omega)
 have hP : 1 ≤ P := by
  dsimp only [P]
  exact_mod_cast hK
 have hB : 0 < B := by
  dsimp only [B]
  exact Real.log_pos (by nlinarith)
 have hT : 0 < T := by
  exact zbt0 hP
 have hregime : 1 ≤ T * B := by
  exact zfq0 hP
 have hpre :=
  zfu0
   Q m0 M n0 N hM hN sm sn hsm hsn a b hT hregime
 change L ≤ G *
  (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
   2 * P * Real.sqrt P /
    (Real.pi * Real.log (4 / 3 : ℝ) * T)) at hpre
 have heq := zft0 hP
 change 2 / Real.pi *
   (Real.log (Real.exp 1 * T * B) +
    P * Real.sqrt P / (Real.log (4 / 3 : ℝ) * T)) / B ≤
  zb0 at heq
 have hraw := (div_le_iff₀ hB).mp heq
 have hcoefficient :
   2 / Real.pi * Real.log (Real.exp 1 * T * B) +
     2 * P * Real.sqrt P /
      (Real.pi * Real.log (4 / 3 : ℝ) * T) ≤
    zb0 * B := by
  calc
   2 / Real.pi * Real.log (Real.exp 1 * T * B) +
     2 * P * Real.sqrt P /
      (Real.pi * Real.log (4 / 3 : ℝ) * T) =
     2 / Real.pi *
      (Real.log (Real.exp 1 * T * B) +
       P * Real.sqrt P /
        (Real.log (4 / 3 : ℝ) * T)) := by ring
   _ ≤ zb0 * B := hraw
 have hfinal : L ≤ zb0 * G * B := by
  calc
   L ≤ G *
     (2 / Real.pi * Real.log (Real.exp 1 * T * B) +
      2 * P * Real.sqrt P /
       (Real.pi * Real.log (4 / 3 : ℝ) * T)) := hpre
   _ ≤ G * (zb0 * B) :=
    mul_le_mul_of_nonneg_left hcoefficient (by positivity)
   _ = zb0 * G * B := by ring
 simpa only [L, G, B, P, K, mul_assoc] using hfinal
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
def zF0 (Q : ℕ) : Finset (ℕ × ℕ) :=
 (Finset.Ioc 0 Q ×ˢ Finset.Ioc 0 Q).filter
  (fun p ↦ p.1 * p.2 ≤ Q)
lemma zfv0
  {Q : ℕ} {M : Type*} [AddCommMonoid M]
  (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ → M) :
  (∑ p ∈ (zF0 Q).filter (fun p ↦ P p.1),
   f p.1 p.2) =
   ∑ d ∈ Finset.Ioc 0 Q with P d,
    ∑ k ∈ Finset.Ioc 0 (Q / d), f d k := by
 let S : Finset (ℕ × ℕ) :=
  (zF0 Q).filter (fun p ↦ P p.1)
 let T : Finset ((d : ℕ) × ℕ) :=
  Finset.sigma ((Finset.Ioc 0 Q).filter P)
   (fun d ↦ Finset.Ioc 0 (Q / d))
 have hbij :
   (∑ p ∈ S, f p.1 p.2) =
    ∑ z ∈ T, f z.1 z.2 := by
  apply Finset.sum_bij (fun p _hp ↦ ⟨p.1, p.2⟩)
  ·intro p hp
   rcases Finset.mem_filter.mp hp with ⟨hpairs, hP⟩
   rcases Finset.mem_filter.mp hpairs with ⟨hprodmem, hprod⟩
   rcases Finset.mem_product.mp hprodmem with ⟨hdmem, hkmem⟩
   have hdpos : 0 < p.1 := (Finset.mem_Ioc.mp hdmem).1
   have hkdiv : p.2 ≤ Q / p.1 := by
    apply (Nat.le_div_iff_mul_le hdpos).2
    simpa [Nat.mul_comm] using hprod
   exact Finset.mem_sigma.mpr ⟨
    Finset.mem_filter.mpr ⟨hdmem, hP⟩,
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hkmem).1, hkdiv⟩⟩
  ·intro p _hp p' _hp' heq
   apply Prod.ext
   ·exact congrArg Sigma.fst heq
   ·exact congrArg Sigma.snd heq
  ·intro z hz
   rcases z with ⟨d, k⟩
   rcases Finset.mem_sigma.mp hz with ⟨hdmemP, hkmem⟩
   rcases Finset.mem_filter.mp hdmemP with ⟨hdmem, hP⟩
   have hdpos : 0 < d := (Finset.mem_Ioc.mp hdmem).1
   have hkBounds := Finset.mem_Ioc.mp hkmem
   have hprod : d * k ≤ Q := by
    have h := (Nat.le_div_iff_mul_le hdpos).1 hkBounds.2
    simpa [Nat.mul_comm] using h
   have hkQ : k ≤ Q :=
    hkBounds.2.trans (Nat.div_le_self Q d)
   have hpairs : (d, k) ∈ zF0 Q := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hdmem,
     Finset.mem_Ioc.mpr ⟨hkBounds.1, hkQ⟩⟩, hprod⟩
   exact ⟨(d, k), Finset.mem_filter.mpr ⟨hpairs, hP⟩, rfl⟩
  ·intro p _hp
   rfl
 have hsum := Finset.sum_sigma'
  ((Finset.Ioc 0 Q).filter P)
  (fun d ↦ Finset.Ioc 0 (Q / d)) (fun d k ↦ f d k)
 simpa [S, T] using hbij.trans hsum.symm
lemma zfw0
  {Q : ℕ} {M : Type*} [AddCommMonoid M]
  (f : ℕ → ℕ → M) :
  (∑ q ∈ Finset.Ioc 0 Q,
   ∑ p ∈ q.divisorsAntidiagonal, f p.1 p.2) =
   ∑ p ∈ zF0 Q, f p.1 p.2 := by
 let T : Finset ℕ := Finset.Ioc 0 Q
 let g : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2
 have hmaps : ∀ p ∈ zF0 Q, g p ∈ T := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp, hprod⟩
  rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
  rw [Finset.mem_Ioc] at hp₁ hp₂
  exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp₁.1 hp₂.1, hprod⟩
 have hfiber := Finset.sum_fiberwise_of_maps_to
  (s := zF0 Q) (t := T) hmaps
  (fun p ↦ f p.1 p.2)
 rw [← hfiber]
 apply Finset.sum_congr rfl
 intro q hq
 rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (N := Q)]
 ·apply Finset.sum_congr
  ·ext p
   simp only [zF0, g, Finset.mem_filter]
   constructor
   ·rintro ⟨hp, hprod⟩
    exact ⟨⟨hp, hprod.le.trans (Finset.mem_Ioc.mp hq).2⟩, hprod⟩
   ·rintro ⟨⟨hp, _⟩, hprod⟩
    exact ⟨hp, hprod⟩
  ·intro p _
   rfl
 ·exact (Finset.mem_Ioc.mp hq).1.ne'
 ·exact (Finset.mem_Ioc.mp hq).2
lemma zfx0
  {Q : ℕ} {M : Type*} [AddCommMonoid M]
  (f : ℕ → ℕ → M) :
  (∑ q ∈ Finset.Ioc 0 Q,
   ∑ d ∈ q.divisors, f q d) =
   ∑ p ∈ zF0 Q,
    f (p.1 * p.2) p.1 := by
 calc
  (∑ q ∈ Finset.Ioc 0 Q, ∑ d ∈ q.divisors, f q d) =
    ∑ q ∈ Finset.Ioc 0 Q,
     ∑ p ∈ q.divisorsAntidiagonal,
      f (p.1 * p.2) p.1 := by
   apply Finset.sum_congr rfl
   intro q hq
   rw [← Nat.sum_divisorsAntidiagonal
    (f := fun d _k ↦ f q d)]
   apply Finset.sum_congr rfl
   intro p hp
   rw [Nat.mem_divisorsAntidiagonal] at hp
   rw [hp.1]
  _ = _ :=
   zfw0
    (fun d k ↦ f (d * k) d)
lemma zfy0
  {Q : ℕ} {M : Type*} [AddCommMonoid M]
  (F : ∀ {q d : ℕ}, d ∣ q → za0 d → M) :
  (∑ q ∈ Finset.Ioc 0 Q,
   ∑ d : q.divisors,
    ∑ ψ : za0 d.1,
     F (Nat.dvd_of_mem_divisors d.2) ψ) =
   ∑ p ∈ zF0 Q,
    ∑ ψ : za0 p.1,
     F (Nat.dvd_mul_right p.1 p.2) ψ := by
 let f : ℕ → ℕ → M := fun q d ↦
  if h : d ∣ q then
   ∑ ψ : za0 d, F h ψ
  else 0
 have hdiv :
   (∑ q ∈ Finset.Ioc 0 Q,
    ∑ d : q.divisors,
     ∑ ψ : za0 d.1,
      F (Nat.dvd_of_mem_divisors d.2) ψ) =
    ∑ q ∈ Finset.Ioc 0 Q,
     ∑ d ∈ q.divisors, f q d := by
  apply Finset.sum_congr rfl
  intro q hq
  calc
   (∑ d : q.divisors,
     ∑ ψ : za0 d.1,
      F (Nat.dvd_of_mem_divisors d.2) ψ) =
     ∑ d : q.divisors, f q d.1 := by
    apply Fintype.sum_congr
    intro d
    simp only [f, dif_pos (Nat.dvd_of_mem_divisors d.2)]
   _ = ∑ d ∈ q.divisors, f q d := by
    exact (Finset.sum_subtype q.divisors
     (fun _ ↦ Iff.rfl) (f q)).symm
 rw [hdiv, zfx0]
 apply Finset.sum_congr rfl
 intro p hp
 simp only [f, dif_pos (Nat.dvd_mul_right p.1 p.2)]
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
noncomputable section
lemma zbk0 {x : ℕ} (hx : 4 ≤ x) :
  1 ≤ Real.log (x : ℝ) := by
 have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
  (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
 calc
  (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
  _ = Real.log 4 := Real.log_four_eq.symm
  _ ≤ Real.log (x : ℝ) := by
   apply Real.log_le_log (by norm_num)
   exact_mod_cast hx
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
lemma zca0
  {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
  ((d * k).totient : ℝ)⁻¹ ≤
   (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ := by
 have hdphi : 0 < (d.totient : ℝ) := by
  exact_mod_cast (Nat.totient_pos.mpr hd)
 have hkphi : 0 < (k.totient : ℝ) := by
  exact_mod_cast (Nat.totient_pos.mpr hk)
 have htotient :
   (d.totient : ℝ) * (k.totient : ℝ) ≤
    ((d * k).totient : ℝ) := by
  exact_mod_cast Nat.totient_super_multiplicative d k
 have hinv :
   ((d * k).totient : ℝ)⁻¹ ≤
    ((d.totient : ℝ) * (k.totient : ℝ))⁻¹ :=
  inv_anti₀ (mul_pos hdphi hkphi) htotient
 simpa only [mul_inv] using hinv
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
lemma zfz0
  {d : ℕ} (hd : 1 < d) (ψ : za0 d) :
  ψ.1 ≠ (1 : DirichletCharacter ℂ d) := by
 let : NeZero d := ⟨by omega⟩
 intro hψ
 have hconductorOne : ψ.1.conductor = 1 :=
  (DirichletCharacter.eq_one_iff_conductor_eq_one).mp hψ
 have hconductorLevel : ψ.1.conductor = d :=
  (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
 omega
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
lemma zfA0 :
  ∀ A : ℝ, 0 ≤ A →
   ∃ C : ℝ, 0 ≤ C ∧
    ∃ X0 : ℕ, 4 ≤ X0 ∧
     ∀ x : ℕ, X0 ≤ x →
      ∀ Q : ℕ,
       (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
         Real.rpow (Real.log (x : ℝ)) (A + 5) →
        (∑ q ∈ Finset.Icc 1 Q,
          zD0 x q) ≤
         C * (x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A := by
 intros
 apply K_BV.h <;> assumption
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
lemma zfB0 (x q a : ℕ) :
  0 ≤ zX0 x q a :=
 abs_nonneg _
lemma zcb0 {x q a : ℕ} (hq : 0 < q)
  (ha : a ∈ zW0 q) :
  zX0 x q a ≤ zD0 x q := by
 simp only [zD0, dif_pos hq]
 exact Finset.le_sup' (zX0 x q) ha
lemma zcc0 (x q : ℕ) :
  0 ≤ zD0 x q := by
 by_cases hq : 0 < q
 ·obtain ⟨a, ha⟩ := zbV0 hq
  exact (zfB0 x q a).trans
   (zcb0 hq ha)
 ·simp [zD0, hq]
end BoundedGaps.Maynard
end
section
namespace Erdos964
def L (a : ℕ) (x : ℕ) : ℕ := a * x + 1
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
lemma zfC0 :
  Set.InjOn (fun pq : ℕ × ℕ => pq.1 * pq.2)
   {pq | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2} := by
 rintro ⟨p, q⟩ ⟨hp, hq, hpq⟩ ⟨r, s⟩ ⟨hr, hs, hrs⟩ heq
 dsimp only at heq
 have hpr : p = r ∨ p = s := by
  have hdiv : p ∣ r * s := heq ▸ dvd_mul_right p q
  exact (hp.dvd_mul.mp hdiv).imp
   (Nat.prime_dvd_prime_iff_eq hp hr).mp (Nat.prime_dvd_prime_iff_eq hp hs).mp
 rcases hpr with rfl | hps
 ·have hqs := Nat.eq_of_mul_eq_mul_left hp.pos heq
  exact Prod.ext rfl hqs
 ·have hqr : q = r := by
   subst s
   apply Nat.eq_of_mul_eq_mul_left hp.pos
   simpa only [mul_comm r p] using heq
  omega
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
def zk0 (P Q : Finset ℕ) (X : ℕ) : Finset ℕ :=
 ((P ×ˢ Q).filter (fun pq => pq.1 * pq.2 ≤ X)).image (fun pq => pq.1 * pq.2)
lemma zbd0 {A : Type*} [AddCommMonoid A]
  (P Q : Finset ℕ) (X : ℕ) (w : ℕ → A)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
  (hsep : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
  ∑ n ∈ zk0 P Q X, w n =
   ∑ p ∈ P, ∑ q ∈ Q.filter (fun q => p * q ≤ X), w (p * q) := by
 unfold zk0
 rw [Finset.sum_image]
 ·rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_filter]
 ·intro pq hpq rs hrs heq
  have hpq' := Finset.mem_product.mp (Finset.mem_filter.mp hpq).1
  have hrs' := Finset.mem_product.mp (Finset.mem_filter.mp hrs).1
  exact zfC0
   ⟨hP _ hpq'.1, hQ _ hpq'.2, hsep _ hpq'.1 _ hpq'.2⟩
   ⟨hP _ hrs'.1, hQ _ hrs'.2, hsep _ hrs'.1 _ hrs'.2⟩ heq
noncomputable def zo0 (P Q : Finset ℕ) (K d : ℕ)
  (χ : DirichletCharacter ℂ d) : ℝ :=
 if hK : 1 ≤ K then
  (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK)
   (fun X => ‖∑ n ∈ zk0 P Q X, χ n‖)
 else 0
lemma zfD0 (P Q : Finset ℕ) (K d : ℕ)
  (χ : DirichletCharacter ℂ d)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
  (hsep : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
  zo0 P Q K d χ =
   zn0 K d χ P Q (fun _ => 1) (fun _ => 1) := by
 have hfun : (fun X => ‖∑ n ∈ zk0 P Q X, χ n‖) =
   (fun X => ‖zK0 X d χ P Q (fun _ => 1) (fun _ => 1)‖) := by
  funext X
  rw [zbd0 P Q X (fun n => χ n) hP hQ hsep]
  simp only [zK0, one_mul, Nat.cast_mul]
 unfold zo0 zn0
 rw [hfun]
lemma zbu0 (P Q : Finset ℕ) (K d : ℕ)
  (χ : DirichletCharacter ℂ d) : 0 ≤ zo0 P Q K d χ := by
 unfold zo0
 split_ifs with hK
 ·exact (norm_nonneg (∑ n ∈ zk0 P Q 1, χ n)).trans
   (Finset.le_sup' (fun X => ‖∑ n ∈ zk0 P Q X, χ n‖)
    (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩))
 ·exact le_rfl
lemma zfE0 (P Q : Finset ℕ) (K d X : ℕ)
  (χ : DirichletCharacter ℂ d) (hX : X ∈ Finset.Icc 1 K) :
  ‖∑ n ∈ zk0 P Q X, χ n‖ ≤ zo0 P Q K d χ := by
 have hK : 1 ≤ K := (Finset.mem_Icc.mp hX).1.trans (Finset.mem_Icc.mp hX).2
 rw [zo0, dif_pos hK]
 exact Finset.le_sup' (fun Y => ‖∑ n ∈ zk0 P Q Y, χ n‖) hX
lemma zfF0
  (R m₀ M n₀ N : ℕ) (hM : 0 < M) (hN : 0 < N)
  (P Q : Finset ℕ)
  (hPinterval : P ⊆ Finset.Ioc m₀ (m₀ + M))
  (hQinterval : Q ⊆ Finset.Ioc n₀ (n₀ + N))
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
  (hsep : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
  (∑ d ∈ Finset.Ioc 0 R, (d : ℝ) / d.totient *
   ∑ χ : za0 d,
    zo0 P Q ((m₀ + M) * (n₀ + N)) d χ.1) ≤
   zb0 * Real.sqrt ((M : ℝ) + (R : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (R : ℝ) ^ 2) * Real.sqrt P.card * Real.sqrt Q.card *
     Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ)) := by
 simp_rw [zfD0 P Q _ _ _ hP hQ hsep]
 simpa only [norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
  zbZ0
   R m₀ M n₀ N hM hN P Q hPinterval hQinterval (fun _ => 1) (fun _ => 1)
lemma zcd0 (R : ℕ) (hR : 0 < R)
  (U : ℕ → ℝ) (hU : ∀ d, 0 ≤ U d) :
  (∑ d ∈ Finset.Ioc R (2 * R), U d / d.totient) ≤
   (1 / (R : ℝ)) * ∑ d ∈ Finset.Ioc 0 (2 * R), (d : ℝ) / d.totient * U d := by
 have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
 calc
  _ ≤ (1 / (R : ℝ)) *
    ∑ d ∈ Finset.Ioc R (2 * R), (d : ℝ) / d.totient * U d := by
   rw [Finset.mul_sum]
   apply Finset.sum_le_sum
   intro d hd
   have hRd : (R : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1.le
   have hnonneg : 0 ≤ U d / (d.totient : ℝ) :=
    div_nonneg (hU d) (Nat.cast_nonneg _)
   have hmul := mul_le_mul_of_nonneg_right hRd hnonneg
   calc
    U d / d.totient ≤ ((d : ℝ) * (U d / d.totient)) / R := by
     apply (le_div_iff₀ hRreal).mpr
     simpa only [mul_comm] using hmul
    _ = _ := by ring
  _ ≤ _ := by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·intro d hd
    simp only [Finset.mem_Ioc] at hd ⊢
    omega
   ·intro d _ _
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hU d)
lemma zfG0
  (R m₀ M n₀ N : ℕ) (hR : 0 < R) (hM : 0 < M) (hN : 0 < N)
  (P Q : Finset ℕ)
  (hPinterval : P ⊆ Finset.Ioc m₀ (m₀ + M))
  (hQinterval : Q ⊆ Finset.Ioc n₀ (n₀ + N))
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
  (hsep : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
  (∑ d ∈ Finset.Ioc R (2 * R),
   (∑ χ : za0 d,
    zo0 P Q ((m₀ + M) * (n₀ + N)) d χ.1) / d.totient) ≤
   (1 / (R : ℝ)) * (zb0 * Real.sqrt ((M : ℝ) + (2 * (R : ℝ)) ^ 2) *
    Real.sqrt ((N : ℝ) + (2 * (R : ℝ)) ^ 2) * Real.sqrt P.card * Real.sqrt Q.card *
     Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ))) := by
 apply (zcd0 R hR _ ?_).trans
 ·apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
   zfF0 (2 * R) m₀ M n₀ N hM hN
    P Q hPinterval hQinterval hP hQ hsep
 ·intro d
  exact Finset.sum_nonneg (fun χ _ => zbu0 _ _ _ _ χ.1)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
def zf0 (S : Finset ℕ) (q a : ℕ) : ℕ :=
 (S.filter (fun n => n ≡ a [MOD q])).card
noncomputable def zi0 (S : Finset ℕ) (q : ℕ)
  (χ : DirichletCharacter ℂ q) : ℂ := ∑ n ∈ S, χ n
noncomputable def zp0 (S : Finset ℕ) (q : ℕ)
  (χ : DirichletCharacter ℂ q) : ℂ := by
 classical
 exact zi0 S q χ - if χ = 1 then (S.card : ℂ) else 0
lemma zfH0 (S : Finset ℕ)
  (χ : DirichletCharacter ℂ 1) : zp0 S 1 χ = 0 := by
 classical
 rw [DirichletCharacter.level_one χ]
 have hone (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
  apply MulChar.one_apply
  simpa only [ZMod.isUnit_iff_coprime] using Nat.coprime_one_right n
 simp [zp0, zi0, hone]
lemma zfI0 (S : Finset ℕ) {d : ℕ}
  (hd : 1 < d) (ψ : za0 d) :
  zp0 S d ψ.1 = zi0 S d ψ.1 := by
 have hne : ψ.1 ≠ 1 := by
  intro h
  let : NeZero d := ⟨by omega⟩
  have hprim := (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
  rw [h, DirichletCharacter.conductor_one] at hprim
  omega
 simp only [zp0, if_neg hne, sub_zero]
lemma zfJ0 (S : Finset ℕ) {q a : ℕ}
  [NeZero q] (ha : a.Coprime q) :
  (zf0 S q a : ℂ) = (q.totient : ℂ)⁻¹ *
   ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * zi0 S q χ := by
 classical
 calc
  _ = ∑ n ∈ S, (if a % q = n % q then (1 : ℂ) else 0) := by
   simp only [zf0, Finset.natCast_card_filter, Nat.ModEq, eq_comm]
  _ = ∑ n ∈ S, (q.totient : ℂ)⁻¹ * zY0 q a n := by
   apply Finset.sum_congr rfl
   intro n hn
   exact (zfi0 ha).symm
  _ = _ := by
   unfold zY0 zi0
   simp_rw [Finset.mul_sum]
   rw [Finset.sum_comm]
private lemma zfK0 {q a : ℕ} (ha : a.Coprime q) :
  (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 := by
 have hunit : IsUnit (a : ZMod q) := by
  simpa only [ZMod.isUnit_iff_coprime] using ha
 obtain ⟨u, hu⟩ := hunit
 rw [← hu, ZMod.inv_coe_unit]
 exact MulChar.one_apply_coe _
lemma zfL0 (S : Finset ℕ) {q a : ℕ}
  [NeZero q] (ha : a.Coprime q) :
  (zf0 S q a : ℂ) - (S.card : ℂ) / q.totient =
   (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
    χ (a : ZMod q)⁻¹ * zp0 S q χ := by
 classical
 simp only [zp0, mul_sub, Finset.sum_sub_distrib]
 simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
  zfK0 ha, one_mul]
 rw [← zfJ0 S ha]
 ring
lemma zfM0 (S : Finset ℕ) {q a : ℕ}
  [NeZero q] (ha : a.Coprime q) :
  |(zf0 S q a : ℝ) - (S.card : ℝ) / q.totient| ≤
   (∑ χ : DirichletCharacter ℂ q, ‖zp0 S q χ‖) / q.totient := by
 classical
 have hnorm :
   ‖∑ χ : DirichletCharacter ℂ q,
    χ (a : ZMod q)⁻¹ * zp0 S q χ‖ ≤
   ∑ χ : DirichletCharacter ℂ q, ‖zp0 S q χ‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro χ hχ
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
 calc
  _ = ‖(zf0 S q a : ℂ) - (S.card : ℂ) / q.totient‖ := by
   have hcast :
     (((zf0 S q a : ℝ) - (S.card : ℝ) / q.totient : ℝ) : ℂ) =
      (zf0 S q a : ℂ) - (S.card : ℂ) / q.totient := by
    push_cast
    rfl
   rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  _ = (q.totient : ℝ)⁻¹ *
    ‖∑ χ : DirichletCharacter ℂ q,
     χ (a : ZMod q)⁻¹ * zp0 S q χ‖ := by
   rw [zfL0 S ha, norm_mul, norm_inv]
   simp
  _ ≤ (q.totient : ℝ)⁻¹ *
    ∑ χ : DirichletCharacter ℂ q, ‖zp0 S q χ‖ :=
   mul_le_mul_of_nonneg_left hnorm (by positivity)
  _ = _ := by ring
lemma zbv0 (S : Finset ℕ) {q d : ℕ}
  (hd : d ∣ q) (ψ : DirichletCharacter ℂ d) :
  zi0 S d ψ -
   zi0 S q (DirichletCharacter.changeLevel hd ψ) =
   ∑ n ∈ S with ¬n.Coprime q, ψ n := by
 classical
 unfold zi0
 rw [← Finset.sum_sub_distrib, Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro n hn
 by_cases hcop : n.Coprime q
 ·have heq : (DirichletCharacter.changeLevel hd ψ) (n : ZMod q) = ψ (n : ZMod d) := by
   simpa using ψ.changeLevel_eq_cast_of_dvd' hd (Nat.isCoprime_iff_coprime.mpr hcop)
  rw [if_neg (not_not.mpr hcop), heq, sub_self]
 ·have hzero : (DirichletCharacter.changeLevel hd ψ) (n : ZMod q) = 0 :=
   MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hcop)
  simp only [hcop, not_false_eq_true, if_true, hzero, sub_zero]
lemma zfN0 (S : Finset ℕ) {q d : ℕ}
  [NeZero q] (hd : d ∣ q) (ψ : DirichletCharacter ℂ d) :
  zp0 S d ψ -
   zp0 S q (DirichletCharacter.changeLevel hd ψ) =
   ∑ n ∈ S with ¬n.Coprime q, ψ n := by
 classical
 have hprincipal : DirichletCharacter.changeLevel hd ψ = 1 ↔ ψ = 1 := by
  constructor
  ·intro h
   apply DirichletCharacter.changeLevel_injective hd
   simpa only [DirichletCharacter.changeLevel_one] using h
  ·rintro rfl
   exact DirichletCharacter.changeLevel_one hd
 unfold zp0
 simp only [hprincipal, sub_sub_sub_cancel_right]
 exact zbv0 S hd ψ
lemma zfO0 (S : Finset ℕ) {q a : ℕ}
  (hq : 0 < q) (ha : a.Coprime q) :
  |(zf0 S q a : ℝ) - (S.card : ℝ) / q.totient| ≤
   (∑ d : q.divisors, ∑ ψ : za0 d.1,
    (‖zp0 S d.1 ψ.1‖ +
     ‖∑ n ∈ S with ¬n.Coprime q, ψ.1 n‖)) / q.totient := by
 classical
 let : NeZero q := ⟨hq.ne'⟩
 apply (zfM0 S ha).trans
 apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
 rw [zdZ0 hq]
 apply Finset.sum_le_sum
 intro d hd
 apply Finset.sum_le_sum
 intro ψ hψ
 have heq := zfN0 S
  (Nat.dvd_of_mem_divisors d.2) ψ.1
 have hinduced :
   zp0 S q
    (DirichletCharacter.changeLevel (Nat.dvd_of_mem_divisors d.2) ψ.1) =
   zp0 S d.1 ψ.1 -
    ∑ n ∈ S with ¬n.Coprime q, ψ.1 n := by
  linear_combination -heq
 rw [hinduced]
 exact norm_sub_le _ _
lemma zfP0 (P Q : Finset ℕ) (X q : ℕ)
  (hq : 0 < q) (w : ℕ → ℂ)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r)
  (hsize : ∀ p ∈ P, ∀ r ∈ Q, q < p * r) :
  ∑ n ∈ zk0 P Q X with ¬n.Coprime q, w n =
   (∑ p ∈ P with p ∣ q, ∑ r ∈ Q with p * r ≤ X, w (p * r)) +
   ∑ r ∈ Q with r ∣ q, ∑ p ∈ P with p * r ≤ X, w (p * r) := by
 classical
 have hind (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ Q) :
   (if p * r ≤ X then if ¬(p * r).Coprime q then w (p * r) else 0 else 0) =
    (if p ∣ q then if p * r ≤ X then w (p * r) else 0 else 0) +
    (if r ∣ q then if p * r ≤ X then w (p * r) else 0 else 0) := by
  have hnotboth : ¬(p ∣ q ∧ r ∣ q) := by
   rintro ⟨hpq, hrq⟩
   have hdvd := ((Nat.coprime_primes (hP p hp) (hQ r hr)).mpr
    (ne_of_lt (hsep p hp r hr))).mul_dvd_of_dvd_of_dvd hpq hrq
   exact (not_le_of_gt (hsize p hp r hr)) (Nat.le_of_dvd hq hdvd)
  by_cases hcut : p * r ≤ X <;> by_cases hpq : p ∣ q <;> by_cases hrq : r ∣ q
  all_goals simp_all only [Nat.coprime_mul_iff_left,
   (hP p hp).coprime_iff_not_dvd, (hQ r hr).coprime_iff_not_dvd,
   not_true_eq_false, not_false_eq_true, and_true, and_false,
   if_true, if_false, add_zero, zero_add]
 rw [Finset.sum_filter, zbd0 P Q X _ hP hQ hsep]
 simp only [Finset.sum_filter]
 calc
  _ = ∑ p ∈ P, ∑ r ∈ Q,
    ((if p ∣ q then if p * r ≤ X then w (p * r) else 0 else 0) +
     (if r ∣ q then if p * r ≤ X then w (p * r) else 0 else 0)) := by
   apply Finset.sum_congr rfl
   intro p hp
   apply Finset.sum_congr rfl
   intro r hr
   exact hind p hp r hr
  _ = _ := by
   simp_rw [Finset.sum_add_distrib]
   congr 1
   ·simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
   ·rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
lemma zfQ0 (P Q : Finset ℕ) (X : ℕ)
  {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) (ψ : DirichletCharacter ℂ d)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r)
  (hsize : ∀ p ∈ P, ∀ r ∈ Q, q < p * r) :
  zi0 (zk0 P Q X) d ψ -
   zi0 (zk0 P Q X) q
    (DirichletCharacter.changeLevel hd ψ) =
   (∑ p ∈ P with p ∣ q, ψ p * ∑ r ∈ Q with p * r ≤ X, ψ r) +
   ∑ r ∈ Q with r ∣ q, ψ r * ∑ p ∈ P with p * r ≤ X, ψ p := by
 classical
 rw [zbv0,
  zfP0 P Q X q hq _ hP hQ hsep hsize]
 simp only [Nat.cast_mul, map_mul, Finset.mul_sum]
 congr 1
 apply Finset.sum_congr rfl
 intro r hr
 apply Finset.sum_congr rfl
 intro p hp
 exact mul_comm _ _
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
noncomputable def zd0 (S : Finset ℕ) (K d : ℕ)
  (χ : DirichletCharacter ℂ d) : ℝ :=
 if hK : 1 ≤ K then
  (Finset.Icc 1 K).sup' (Finset.nonempty_Icc.mpr hK)
   (fun X => ‖∑ n ∈ S with n ≤ X, χ n‖)
 else 0
lemma zce0 (S : Finset ℕ) (K d : ℕ)
  (χ : DirichletCharacter ℂ d) :
  zd0 S K d χ =
   zn0 K d χ {1} S (fun _ => 1) (fun _ => 1) := by
 have heq (X : ℕ) :
   (∑ n ∈ S with n ≤ X, χ n) =
    zK0 X d χ {1} S (fun _ => 1) (fun _ => 1) := by
  simp [zK0]
 unfold zd0 zn0
 simp only [heq]
lemma zZ0 (S : Finset ℕ) (K d : ℕ)
  (χ : DirichletCharacter ℂ d) : 0 ≤ zd0 S K d χ := by
 rw [zce0]
 exact zfa0 _ _ _ _ _ _ _
lemma zfR0 (S : Finset ℕ) (K d : ℕ)
  (χ : DirichletCharacter ℂ d) : zd0 S K d χ ≤ S.card := by
 unfold zd0
 split_ifs with hK
 ·apply Finset.sup'_le
  intro X hX
  calc
   _ ≤ ∑ n ∈ S with n ≤ X, ‖χ n‖ := norm_sum_le _ _
   _ ≤ ∑ n ∈ S with n ≤ X, (1 : ℝ) :=
    Finset.sum_le_sum (fun n _ => χ.norm_le_one _)
   _ = ((S.filter (fun n => n ≤ X)).card : ℝ) := by simp
   _ ≤ _ := by exact_mod_cast Finset.card_filter_le S (fun n => n ≤ X)
 ·exact Nat.cast_nonneg _
lemma zfS0 (S : Finset ℕ) (K d X : ℕ)
  (χ : DirichletCharacter ℂ d) (hS : ∀ n ∈ S, 0 < n) (hX : X ≤ K) :
  ‖∑ n ∈ S with n ≤ X, χ n‖ ≤ zd0 S K d χ := by
 by_cases hpos : 0 < X
 ·have hK : 1 ≤ K := (Nat.succ_le_of_lt hpos).trans hX
  rw [zd0, dif_pos hK]
  exact Finset.le_sup' (fun Y => ‖∑ n ∈ S with n ≤ Y, χ n‖)
   (Finset.mem_Icc.mpr ⟨hpos, hX⟩)
 ·have hzero : S.filter (fun n => n ≤ X) = ∅ := by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro n hn
   have hn' := Finset.mem_filter.mp hn
   have := hS n hn'.1
   omega
  rw [hzero, Finset.sum_empty, norm_zero]
  exact zZ0 S K d χ
lemma zcf0 (S : Finset ℕ) (K d p X : ℕ)
  (χ : DirichletCharacter ℂ d) (hp : 0 < p)
  (hS : S ⊆ Finset.Ioc 0 K) :
  ‖∑ n ∈ S with p * n ≤ X, χ n‖ ≤ zd0 S K d χ := by
 have hfilter : S.filter (fun n => p * n ≤ X) =
   S.filter (fun n => n ≤ min (X / p) K) := by
  ext n
  simp only [Finset.mem_filter, le_min_iff]
  constructor
  ·rintro ⟨hn, hprod⟩
   refine ⟨hn, ?_, (Finset.mem_Ioc.mp (hS hn)).2⟩
   exact (Nat.le_div_iff_mul_le hp).mpr (by simpa only [mul_comm] using hprod)
  ·rintro ⟨hn, hdiv, _⟩
   exact ⟨hn, by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hdiv⟩
 rw [hfilter]
 exact zfS0 S K d _ χ
  (fun n hn => (Finset.mem_Ioc.mp (hS hn)).1) (min_le_right _ _)
lemma zfT0
  (P Q : Finset ℕ) (K N d : ℕ) (χ : DirichletCharacter ℂ d)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r)
  (hQinterval : Q ⊆ Finset.Ioc 0 N) :
  zo0 P Q K d χ ≤
   (P.card : ℝ) * zd0 Q N d χ := by
 have hpoint (X : ℕ) : ‖∑ n ∈ zk0 P Q X, χ n‖ ≤
   (P.card : ℝ) * zd0 Q N d χ := by
  rw [zbd0 P Q X (fun n => χ n) hP hQ hsep]
  calc
   _ ≤ ∑ p ∈ P, ‖∑ r ∈ Q with p * r ≤ X, χ ((p * r : ℕ) : ZMod d)‖ := norm_sum_le _ _
   _ ≤ ∑ p ∈ P, zd0 Q N d χ := by
    apply Finset.sum_le_sum
    intro p hp
    simp only [Nat.cast_mul, map_mul, ← Finset.mul_sum, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
     (zcf0 Q N d p X χ (hP p hp).pos hQinterval)
   _ = _ := by simp
 unfold zo0
 split_ifs with hK
 ·exact Finset.sup'_le _ _ (fun X _ => hpoint X)
 ·exact mul_nonneg (Nat.cast_nonneg _) (zZ0 Q N d χ)
lemma zfU0 (R n₀ N : ℕ) (hN : 0 < N)
  (S : Finset ℕ) (hS : S ⊆ Finset.Ioc n₀ (n₀ + N)) :
  (∑ d ∈ Finset.Ioc 0 R, (d : ℝ) / d.totient *
   ∑ ψ : za0 d, zd0 S (n₀ + N) d ψ.1) ≤
   zb0 * Real.sqrt (1 + (R : ℝ) ^ 2) *
    Real.sqrt ((N : ℝ) + (R : ℝ) ^ 2) * Real.sqrt S.card *
     Real.log (2 * ((n₀ + N : ℕ) : ℝ)) := by
 simp_rw [zce0]
 simpa only [zero_add, one_mul, Nat.cast_one, norm_one, one_pow,
  Finset.sum_singleton, Finset.card_singleton, Real.sqrt_one, mul_one,
  Finset.sum_const, nsmul_eq_mul] using
  zbZ0
   R 0 1 n₀ N (by norm_num) hN {1} S (by simp) hS (fun _ => 1) (fun _ => 1)
lemma zfV0 (R n₀ N : ℕ)
  (hR : 0 < R) (hN : 0 < N) (S : Finset ℕ)
  (hS : S ⊆ Finset.Ioc n₀ (n₀ + N)) :
  (∑ d ∈ Finset.Ioc R (2 * R),
   (∑ ψ : za0 d, zd0 S (n₀ + N) d ψ.1) /
    d.totient) ≤
   (1 / (R : ℝ)) * (zb0 * Real.sqrt (1 + (2 * (R : ℝ)) ^ 2) *
    Real.sqrt ((N : ℝ) + (2 * (R : ℝ)) ^ 2) * Real.sqrt S.card *
     Real.log (2 * ((n₀ + N : ℕ) : ℝ))) := by
 apply (zcd0 R hR _ ?_).trans
 ·apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
   zfU0 (2 * R) n₀ N hN S hS
 ·intro d
  exact Finset.sum_nonneg (fun ψ _ => zZ0 _ _ _ ψ.1)
lemma zcg0 (S : Finset ℕ) (K d p X : ℕ)
  (ψ : DirichletCharacter ℂ d) (hp : p.Prime)
  (hS : S ⊆ Finset.Ioc 0 K) :
  ‖ψ p * ∑ n ∈ S with p * n ≤ X, ψ n‖ ≤
   if p ∣ d then 0 else zd0 S K d ψ := by
 by_cases hpd : p ∣ d
 ·have hnonunit : ¬IsUnit (p : ZMod d) := by
   simpa only [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd] using not_not.mpr hpd
  rw [MulChar.map_nonunit ψ hnonunit, zero_mul, norm_zero, if_pos hpd]
 ·rw [if_neg hpd, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans
   (zcf0 S K d p X ψ hp.pos hS)
lemma zfW0 (P Q : Finset ℕ) (M N X : ℕ)
  {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) (ψ : DirichletCharacter ℂ d)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hPinterval : P ⊆ Finset.Ioc 0 M) (hQinterval : Q ⊆ Finset.Ioc 0 N)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r)
  (hsize : ∀ p ∈ P, ∀ r ∈ Q, q < p * r) :
  ‖zi0 (zk0 P Q X) d ψ -
   zi0 (zk0 P Q X) q
    (DirichletCharacter.changeLevel hd ψ)‖ ≤
   (∑ _p ∈ (P.filter (fun p => p ∣ q)).filter (fun p => ¬p ∣ d),
    zd0 Q N d ψ) +
   ∑ _r ∈ (Q.filter (fun r => r ∣ q)).filter (fun r => ¬r ∣ d),
    zd0 P M d ψ := by
 classical
 rw [zfQ0 P Q X hq hd ψ hP hQ hsep hsize]
 apply (norm_add_le _ _).trans
 apply add_le_add
 ·calc
   _ ≤ ∑ p ∈ P with p ∣ q, ‖ψ p * ∑ r ∈ Q with p * r ≤ X, ψ r‖ :=
    norm_sum_le _ _
   _ ≤ ∑ p ∈ P with p ∣ q,
     if p ∣ d then 0 else zd0 Q N d ψ := by
    apply Finset.sum_le_sum
    intro p hp
    exact zcg0 Q N d p X ψ
     (hP p (Finset.mem_filter.mp hp).1) hQinterval
   _ = _ := by simp only [Finset.sum_filter, ite_not]
 ·calc
   _ ≤ ∑ r ∈ Q with r ∣ q, ‖ψ r * ∑ p ∈ P with p * r ≤ X, ψ p‖ :=
    norm_sum_le _ _
   _ ≤ ∑ r ∈ Q with r ∣ q,
     if r ∣ d then 0 else zd0 P M d ψ := by
    apply Finset.sum_le_sum
    intro r hr
    simpa only [mul_comm] using zcg0 P M d r X ψ
     (hQ r (Finset.mem_filter.mp hr).1) hPinterval
   _ = _ := by simp only [Finset.sum_filter, ite_not]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zfX0 (T : ℕ)
  (F : ∀ _q d : ℕ, za0 d → ℝ) :
  (∑ q ∈ Finset.Ioc 0 T,
   (∑ d : q.divisors, ∑ ψ : za0 d.1, F q d.1 ψ) / q.totient) =
   ∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
    ((d * k).totient : ℝ)⁻¹ * ∑ ψ : za0 d, F (d * k) d ψ := by
 classical
 calc
  _ = ∑ q ∈ Finset.Ioc 0 T, ∑ d : q.divisors, ∑ ψ : za0 d.1,
    (q.totient : ℝ)⁻¹ * F q d.1 ψ := by
   simp only [div_eq_mul_inv, Finset.sum_mul]
   simp only [mul_comm]
  _ = ∑ z ∈ zF0 T, ∑ ψ : za0 z.1,
    ((z.1 * z.2).totient : ℝ)⁻¹ * F (z.1 * z.2) z.1 ψ :=
   zfy0
    (fun {q d} _ ψ => (q.totient : ℝ)⁻¹ * F q d ψ)
  _ = _ := by
   simp only [← Finset.mul_sum]
   simpa using zfv0
    (Q := T) (fun _ => True)
    (fun d k => ((d * k).totient : ℝ)⁻¹ * ∑ ψ : za0 d, F (d * k) d ψ)
lemma zfY0 {A : Type*} [AddCommMonoid A]
  (p K : ℕ) (hp : 0 < p) (f : ℕ → A) :
  (∑ k ∈ Finset.Ioc 0 K with p ∣ k, f k) =
   ∑ l ∈ Finset.Ioc 0 (K / p), f (p * l) := by
 apply Finset.sum_bij (fun k _ => k / p)
 ·intro k hk
  obtain ⟨hkIoc, hpk⟩ := Finset.mem_filter.mp hk
  obtain ⟨hkpos, hkK⟩ := Finset.mem_Ioc.mp hkIoc
  exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hkpos hpk) hp,
   Nat.div_le_div_right hkK⟩
 ·intro k hk l hl hkl
  have hpk := (Finset.mem_filter.mp hk).2
  have hpl := (Finset.mem_filter.mp hl).2
  calc
   k = p * (k / p) := (Nat.mul_div_cancel' hpk).symm
   _ = p * (l / p) := congrArg (p * ·) hkl
   _ = l := Nat.mul_div_cancel' hpl
 ·intro l hl
  obtain ⟨hlpos, hlK⟩ := Finset.mem_Ioc.mp hl
  refine ⟨p * l, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp hlpos,
   ?_⟩, Nat.dvd_mul_right p l⟩, ?_⟩
  ·simpa only [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hlK
  ·exact Nat.mul_div_right l hp
 ·intro k hk
  rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2]
lemma zch0 (T d p : ℕ) (hd : 0 < d) (hp : 0 < p) :
  (∑ k ∈ Finset.Ioc 0 (T / d) with p ∣ k,
   ((d * k).totient : ℝ)⁻¹) ≤
   (d.totient : ℝ)⁻¹ * (p.totient : ℝ)⁻¹ * (4 * (1 + Real.log (T : ℝ))) := by
 rw [zfY0 p (T / d) hp]
 have htotal : 0 ≤ 4 * (1 + Real.log (T : ℝ)) := by
  have := Real.log_natCast_nonneg T
  positivity
 have hprefix :
   (∑ l ∈ Finset.Ioc 0 (T / d / p), (l.totient : ℝ)⁻¹) ≤
    4 * (1 + Real.log (T : ℝ)) := by
  by_cases hpos : 0 < T / d / p
  ·have h := zcw0 hpos
   have hlog : Real.log ((T / d / p : ℕ) : ℝ) ≤ Real.log (T : ℝ) := by
    apply Real.log_le_log
    ·exact_mod_cast hpos
    ·exact_mod_cast (Nat.div_le_self (T / d) p).trans (Nat.div_le_self T d)
   calc
    _ = zH0 (T / d / p) := rfl
    _ ≤ 4 * (1 + Real.log ((T / d / p : ℕ) : ℝ)) := h
    _ ≤ _ := by linarith
  ·have hz : T / d / p = 0 := Nat.eq_zero_of_not_pos hpos
   simpa only [hz, Finset.Ioc_self, Finset.sum_empty] using htotal
 calc
  _ ≤ ∑ l ∈ Finset.Ioc 0 (T / d / p),
    ((d * p).totient : ℝ)⁻¹ * (l.totient : ℝ)⁻¹ := by
   apply Finset.sum_le_sum
   intro l hl
   simpa only [mul_assoc] using zca0
    (Nat.mul_pos hd hp) (Finset.mem_Ioc.mp hl).1
  _ = ((d * p).totient : ℝ)⁻¹ *
    ∑ l ∈ Finset.Ioc 0 (T / d / p), (l.totient : ℝ)⁻¹ :=
   (Finset.mul_sum _ _ _).symm
  _ ≤ ((d * p).totient : ℝ)⁻¹ * (4 * (1 + Real.log (T : ℝ))) :=
   mul_le_mul_of_nonneg_left hprefix (by positivity)
  _ ≤ _ := mul_le_mul_of_nonneg_right (zca0 hd hp) htotal
lemma zfZ0 (T d p : ℕ)
  (hd : 0 < d) (hp : 0 < p) :
  (∑ k ∈ Finset.Ioc 0 (T / d) with p ∣ k,
   ((d * k).totient : ℝ)⁻¹) ≤
   if d ≤ T / p then
    (d.totient : ℝ)⁻¹ * (p.totient : ℝ)⁻¹ * (4 * (1 + Real.log (T : ℝ)))
   else 0 := by
 by_cases hcut : d ≤ T / p
 ·rw [if_pos hcut]
  exact zch0 T d p hd hp
 ·have hempty : (Finset.Ioc 0 (T / d)).filter (fun k => p ∣ k) = ∅ := by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro k hk
   obtain ⟨hkIoc, hpk⟩ := Finset.mem_filter.mp hk
   obtain ⟨hkpos, hkT⟩ := Finset.mem_Ioc.mp hkIoc
   have hpkle := Nat.le_of_dvd hkpos hpk
   apply hcut
   apply (Nat.le_div_iff_mul_le hp).mpr
   calc
    d * p ≤ d * k := Nat.mul_le_mul_left d hpkle
    _ ≤ T := by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hkT
  rw [hempty, Finset.sum_empty, if_neg hcut]
lemma zci0 (P : Finset ℕ) (T : ℕ)
  (hP : ∀ p ∈ P, p.Prime) (U : ℕ → ℝ) (hU : ∀ d, 0 ≤ U d) :
  (∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
   ((d * k).totient : ℝ)⁻¹ *
    ∑ p ∈ P with p ∣ d * k ∧ ¬p ∣ d, U d) ≤
   ∑ p ∈ P, ((p.totient : ℝ)⁻¹ * (4 * (1 + Real.log (T : ℝ)))) *
    ∑ d ∈ Finset.Ioc 0 (T / p), U d / d.totient := by
 classical
 have hpoint (d k : ℕ) :
   ((d * k).totient : ℝ)⁻¹ *
     (∑ p ∈ P with p ∣ d * k ∧ ¬p ∣ d, U d) ≤
    ∑ p ∈ P, if p ∣ k then ((d * k).totient : ℝ)⁻¹ * U d else 0 := by
  rw [Finset.mul_sum]
  calc
   _ ≤ ∑ p ∈ P with p ∣ k, ((d * k).totient : ℝ)⁻¹ * U d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    ·intro p hp
     obtain ⟨hpP, hpdk, hpd⟩ := Finset.mem_filter.mp hp
     exact Finset.mem_filter.mpr ⟨hpP, ((hP p hpP).dvd_mul.mp hpdk).resolve_left hpd⟩
    ·intro p _ _
     exact mul_nonneg (by positivity) (hU d)
   _ = _ := Finset.sum_filter _ _
 calc
  _ ≤ ∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
    ∑ p ∈ P, if p ∣ k then ((d * k).totient : ℝ)⁻¹ * U d else 0 := by
   exact Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun k _ => hpoint d k))
  _ = ∑ p ∈ P, ∑ d ∈ Finset.Ioc 0 T,
    U d * ∑ k ∈ Finset.Ioc 0 (T / d) with p ∣ k,
     ((d * k).totient : ℝ)⁻¹ := by
   calc
    _ = ∑ d ∈ Finset.Ioc 0 T, ∑ p ∈ P, ∑ k ∈ Finset.Ioc 0 (T / d),
      if p ∣ k then ((d * k).totient : ℝ)⁻¹ * U d else 0 := by
     apply Finset.sum_congr rfl
     intro d hd
     rw [Finset.sum_comm]
    _ = _ := by
     rw [Finset.sum_comm]
     simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, mul_comm]
  _ ≤ _ := by
   apply Finset.sum_le_sum
   intro p hp
   have hfilter : (Finset.Ioc 0 T).filter (fun d => d ≤ T / p) =
     Finset.Ioc 0 (T / p) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have := Nat.div_le_self T p
    omega
   calc
    _ ≤ ∑ d ∈ Finset.Ioc 0 T,
      if d ≤ T / p then U d *
       ((d.totient : ℝ)⁻¹ * (p.totient : ℝ)⁻¹ *
        (4 * (1 + Real.log (T : ℝ)))) else 0 := by
     apply Finset.sum_le_sum
     intro d hd
     have h := mul_le_mul_of_nonneg_left
      (zfZ0 T d p
       (Finset.mem_Ioc.mp hd).1 (hP p hp).pos) (hU d)
     simpa only [mul_ite, mul_zero] using h
    _ = _ := by
     rw [← Finset.sum_filter, hfilter, Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro d hd
     ring
lemma zga0 (T : ℕ) (U : ℕ → ℝ) (hU : ∀ d, 0 ≤ U d) :
  (∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
   ((d * k).totient : ℝ)⁻¹ * U d) ≤
   (4 * (1 + Real.log (T : ℝ))) *
    ∑ d ∈ Finset.Ioc 0 T, U d / d.totient := by
 rw [Finset.mul_sum]
 apply Finset.sum_le_sum
 intro d hd
 have h := mul_le_mul_of_nonneg_left
  (zch0 T d 1 (Finset.mem_Ioc.mp hd).1 (by norm_num)) (hU d)
 simpa only [one_dvd, Finset.filter_true, Nat.totient_one, Nat.cast_one,
  inv_one, mul_one, Finset.mul_sum, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
private lemma zcj0 (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) :
  Real.sqrt (x + (2 * r) ^ 2) ≤ Real.sqrt x + 2 * r := by
 apply Real.sqrt_le_iff.mpr
 constructor
 ·positivity
 ·have hcross : 0 ≤ Real.sqrt x * r := by positivity
  nlinarith [Real.sq_sqrt hx]
private lemma zgb0 (R D T m₀ M n₀ N : ℕ)
  (hR : 0 < R) (hD : 0 < D) (hDR : D ≤ 2 * R) (hRT : R ≤ T)
  (hM : 0 < M) (hN : 0 < N) (P Q : Finset ℕ) :
  (1 / (R : ℝ)) * (zb0 * Real.sqrt ((M : ℝ) + (2 * (R : ℝ)) ^ 2) *
   Real.sqrt ((N : ℝ) + (2 * (R : ℝ)) ^ 2) * Real.sqrt P.card * Real.sqrt Q.card *
    Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ))) ≤
   zb0 *
    ((2 / (D : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) +
     2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (N : ℝ) + 4 * T) *
    Real.sqrt P.card * Real.sqrt Q.card *
     Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ)) := by
 have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
 have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
 have hDRreal : (D : ℝ) ≤ 2 * R := by exact_mod_cast hDR
 have hRTreal : (R : ℝ) ≤ T := by exact_mod_cast hRT
 have hc3 := zE0.le
 have hlog : 0 ≤ Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ)) := by
  apply Real.log_nonneg
  have hK : (1 : ℝ) ≤ (((m₀ + M) * (n₀ + N) : ℕ) : ℝ) := by
   exact_mod_cast (Nat.mul_pos (by omega : 0 < m₀ + M) (by omega : 0 < n₀ + N))
  linarith
 have hinv : 1 / (R : ℝ) ≤ 2 / D := by
  apply (div_le_div_iff₀ hRpos hDpos).mpr
  simpa only [one_mul] using hDRreal
 have hcore : (1 / (R : ℝ)) *
   (Real.sqrt (M : ℝ) + 2 * R) * (Real.sqrt (N : ℝ) + 2 * R) ≤
   (2 / (D : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) +
    2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (N : ℝ) + 4 * T := by
  calc
   _ = (1 / (R : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) +
     2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (N : ℝ) + 4 * R := by
    field_simp
    ring
   _ ≤ _ := by gcongr
 calc
  _ ≤ (1 / (R : ℝ)) * (zb0 * (Real.sqrt (M : ℝ) + 2 * R) *
    (Real.sqrt (N : ℝ) + 2 * R) * Real.sqrt P.card * Real.sqrt Q.card *
     Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ))) := by
   gcongr
   ·exact zcj0 (M : ℝ) R (Nat.cast_nonneg M) hRpos.le
   ·exact zcj0 (N : ℝ) R (Nat.cast_nonneg N) hRpos.le
  _ = zb0 *
    ((1 / (R : ℝ)) * (Real.sqrt (M : ℝ) + 2 * R) * (Real.sqrt (N : ℝ) + 2 * R)) *
    Real.sqrt P.card * Real.sqrt Q.card *
     Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ)) := by ring
  _ ≤ _ := by gcongr
lemma zgc0
  (D T m₀ M n₀ N : ℕ) (hD : 0 < D) (hT : 0 < T) (hM : 0 < M) (hN : 0 < N)
  (P Q : Finset ℕ)
  (hPinterval : P ⊆ Finset.Ioc m₀ (m₀ + M))
  (hQinterval : Q ⊆ Finset.Ioc n₀ (n₀ + N))
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
  (hsep : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
  (∑ d ∈ Finset.Ioc D T,
   (∑ ψ : za0 d,
    zo0 P Q ((m₀ + M) * (n₀ + N)) d ψ.1) / d.totient) ≤
   ((Nat.log 2 T + 1 : ℕ) : ℝ) * (zb0 *
    ((2 / (D : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) +
     2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (N : ℝ) + 4 * T) *
    Real.sqrt P.card * Real.sqrt Q.card *
     Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ))) := by
 classical
 let U (d : ℕ) :=
  (∑ ψ : za0 d,
   zo0 P Q ((m₀ + M) * (n₀ + N)) d ψ.1) / d.totient
 let B := zb0 *
  ((2 / (D : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) +
   2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (N : ℝ) + 4 * T) *
  Real.sqrt P.card * Real.sqrt Q.card *
   Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ))
 have hU (d : ℕ) : 0 ≤ U d := div_nonneg
  (Finset.sum_nonneg (fun ψ _ => zbu0 _ _ _ _ ψ.1))
  (Nat.cast_nonneg _)
 have hlog : 0 ≤ Real.log (2 * (((m₀ + M) * (n₀ + N) : ℕ) : ℝ)) := by
  apply Real.log_nonneg
  have hK : (1 : ℝ) ≤ (((m₀ + M) * (n₀ + N) : ℕ) : ℝ) := by
   exact_mod_cast (Nat.mul_pos (by omega : 0 < m₀ + M) (by omega : 0 < n₀ + N))
  linarith
 have hB : 0 ≤ B := by
  dsimp only [B]
  have hc3 := zE0.le
  positivity
 change (∑ d ∈ Finset.Ioc D T, U d) ≤ ((Nat.log 2 T + 1 : ℕ) : ℝ) * B
 rw [zbs0 (X := T) (Finset.Ioc D T)
  (fun d hd => ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩) U]
 calc
  _ ≤ ∑ α ∈ zl0 T, B := by
   apply Finset.sum_le_sum
   intro α hα
   have hαbound : α ≤ Nat.log 2 T := by
    simpa only [zl0, Finset.mem_range, Nat.lt_succ_iff] using hα
   have hpow : 2 ^ α ≤ T :=
    (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hαbound).trans
     (Nat.pow_log_le_self 2 hT.ne')
   rcases ((Finset.Ioc D T).filter (fun d => d ∈ dyadicBlock α)).eq_empty_or_nonempty with
    hempty | ⟨d, hd⟩
   ·rw [hempty, Finset.sum_empty]
    exact hB
   ·have hdD := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
    have hdR := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).2).2
    have hDR : D ≤ 2 * 2 ^ α := by
     rw [pow_succ] at hdR
     omega
    calc
     _ ≤ ∑ d ∈ dyadicBlock α, U d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      ·intro d hd
       exact (Finset.mem_filter.mp hd).2
      ·intro d _ _
       exact hU d
     _ ≤ B := by
      change (∑ d ∈ Finset.Ioc (2 ^ α) (2 ^ (α + 1)), U d) ≤ B
      rw [pow_succ, Nat.mul_comm (2 ^ α) 2]
      exact (zfG0 (2 ^ α) m₀ M n₀ N
       (by positivity) hM hN P Q hPinterval hQinterval hP hQ hsep).trans
       (zgb0 (2 ^ α) D T m₀ M n₀ N
        (by positivity) hD hDR hpow hM hN P Q)
  _ = _ := by simp [zl0]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
private lemma zgd0 (R T n₀ N : ℕ)
  (hR : 0 < R) (hRT : R ≤ T) (hN : 0 < N) (S : Finset ℕ) :
  (1 / (R : ℝ)) * (zb0 * Real.sqrt (1 + (2 * (R : ℝ)) ^ 2) *
   Real.sqrt ((N : ℝ) + (2 * (R : ℝ)) ^ 2) * Real.sqrt S.card *
    Real.log (2 * ((n₀ + N : ℕ) : ℝ))) ≤
   3 * zb0 * (Real.sqrt (N : ℝ) + 2 * T) * Real.sqrt S.card *
    Real.log (2 * ((n₀ + N : ℕ) : ℝ)) := by
 have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
 have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
 have hRTreal : (R : ℝ) ≤ T := by exact_mod_cast hRT
 have hc3 := zE0.le
 have hlog : 0 ≤ Real.log (2 * ((n₀ + N : ℕ) : ℝ)) := by
  apply Real.log_nonneg
  have hK : (1 : ℝ) ≤ ((n₀ + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n₀ + N by omega)
  linarith
 have hroot : Real.sqrt (1 + (2 * (R : ℝ)) ^ 2) ≤ 3 * R := by
  apply Real.sqrt_le_iff.mpr
  constructor
  ·positivity
  ·nlinarith [sq_nonneg ((R : ℝ) - 1)]
 have hfirst : (1 / (R : ℝ)) * Real.sqrt (1 + (2 * (R : ℝ)) ^ 2) ≤ 3 := by
  calc
   _ ≤ (1 / (R : ℝ)) * (3 * R) := mul_le_mul_of_nonneg_left hroot (by positivity)
   _ = 3 := by field_simp
 have hsecond : Real.sqrt ((N : ℝ) + (2 * (R : ℝ)) ^ 2) ≤ Real.sqrt (N : ℝ) + 2 * T := by
  have hlocal : Real.sqrt ((N : ℝ) + (2 * (R : ℝ)) ^ 2) ≤ Real.sqrt (N : ℝ) + 2 * R := by
   apply Real.sqrt_le_iff.mpr
   constructor
   ·positivity
   ·have hcross : 0 ≤ Real.sqrt (N : ℝ) * R := by positivity
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg N)]
  exact hlocal.trans (by linarith)
 calc
  _ = zb0 * ((1 / (R : ℝ)) * Real.sqrt (1 + (2 * (R : ℝ)) ^ 2)) *
    Real.sqrt ((N : ℝ) + (2 * (R : ℝ)) ^ 2) * Real.sqrt S.card *
     Real.log (2 * ((n₀ + N : ℕ) : ℝ)) := by ring
  _ ≤ zb0 * 3 * (Real.sqrt (N : ℝ) + 2 * T) * Real.sqrt S.card *
    Real.log (2 * ((n₀ + N : ℕ) : ℝ)) := by gcongr
  _ = _ := by ring
lemma zge0 (T n₀ N : ℕ) (hT : 0 < T) (hN : 0 < N)
  (S : Finset ℕ) (hS : S ⊆ Finset.Ioc n₀ (n₀ + N)) :
  (∑ d ∈ Finset.Ioc 0 T,
   (∑ ψ : za0 d, zd0 S (n₀ + N) d ψ.1) /
    d.totient) ≤
   (S.card : ℝ) + ((Nat.log 2 T + 1 : ℕ) : ℝ) *
    (3 * zb0 * (Real.sqrt (N : ℝ) + 2 * T) * Real.sqrt S.card *
     Real.log (2 * ((n₀ + N : ℕ) : ℝ))) := by
 classical
 let U (d : ℕ) :=
  (∑ ψ : za0 d, zd0 S (n₀ + N) d ψ.1) / d.totient
 let B := 3 * zb0 * (Real.sqrt (N : ℝ) + 2 * T) * Real.sqrt S.card *
  Real.log (2 * ((n₀ + N : ℕ) : ℝ))
 have hU (d : ℕ) : 0 ≤ U d := div_nonneg
  (Finset.sum_nonneg (fun ψ _ => zZ0 _ _ _ ψ.1))
  (Nat.cast_nonneg _)
 have hone : U 1 ≤ S.card := by
  have hcard : Fintype.card (za0 1) ≤ 1 := by
   simpa using zbq0 (by norm_num : 0 < 1)
  calc
   U 1 ≤ (Fintype.card (za0 1) : ℝ) * S.card := by
    simp only [U, Nat.totient_one, Nat.cast_one, div_one]
    calc
     _ ≤ ∑ ψ : za0 1, (S.card : ℝ) :=
      Finset.sum_le_sum (fun ψ _ => zfR0 _ _ _ ψ.1)
     _ = _ := by simp
   _ ≤ 1 * (S.card : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
   _ = _ := one_mul _
 have hdyadic : (∑ d ∈ Finset.Ioc 1 T, U d) ≤
   ((Nat.log 2 T + 1 : ℕ) : ℝ) * B := by
  rw [zbs0 (X := T) (Finset.Ioc 1 T)
   (fun d hd => ⟨(Finset.mem_Ioc.mp hd).1, (Finset.mem_Ioc.mp hd).2⟩) U]
  calc
   _ ≤ ∑ α ∈ zl0 T, B := by
    apply Finset.sum_le_sum
    intro α hα
    have hαbound : α ≤ Nat.log 2 T := by
     simpa only [zl0, Finset.mem_range, Nat.lt_succ_iff] using hα
    have hpow : 2 ^ α ≤ T :=
     (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hαbound).trans
      (Nat.pow_log_le_self 2 hT.ne')
    calc
     _ ≤ ∑ d ∈ dyadicBlock α, U d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      ·intro d hd
       exact (Finset.mem_filter.mp hd).2
      ·intro d _ _
       exact hU d
     _ ≤ B := by
      change (∑ d ∈ Finset.Ioc (2 ^ α) (2 ^ (α + 1)), U d) ≤ B
      rw [pow_succ, Nat.mul_comm (2 ^ α) 2]
      exact (zfV0 (2 ^ α) n₀ N
       (by positivity) hN S hS).trans
       (zgd0 (2 ^ α) T n₀ N (by positivity) hpow hN S)
   _ = _ := by simp [zl0]
 change (∑ d ∈ Finset.Ioc 0 T, U d) ≤ (S.card : ℝ) + _
 rw [← Finset.sum_Ioc_consecutive U (by norm_num : 0 ≤ 1) hT,
  show Finset.Ioc 0 1 = {1} by decide, Finset.sum_singleton]
 exact add_le_add hone hdyadic
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zgf0 (X m a : ℕ)
  (hm : 0 < m) (ha : a.Coprime m) :
  zX0 X m a ≤ zD0 X m := by
 have hcop : (a % m).Coprime m := by
  change (a % m).gcd m = 1
  rw [(Nat.mod_modEq a m).gcd_eq]
  exact ha
 have hmem : a % m ∈ zW0 m :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hm), hcop⟩
 simpa only [zX0, primeCountUpTo, Nat.mod_mod] using
  zcb0 (x := X) hm hmem
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zgg0 (S : Finset ℕ) {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) :
  zi0 S q χ =
   ∑ a : ZMod q, χ a * (zf0 S q a.val : ℂ) := by
 classical
 have hfilter (a : ZMod q) : S.filter (fun (n : ℕ) => (n : ZMod q) = a) =
   S.filter (fun n => n ≡ a.val [MOD q]) := by
  ext n
  simp only [Finset.mem_filter, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
 calc
  _ = ∑ a : ZMod q, ∑ n ∈ S.filter (fun (n : ℕ) => (n : ZMod q) = a), χ a :=
   (Finset.sum_fiberwise' S (fun (n : ℕ) => (n : ZMod q)) χ).symm
  _ = _ := by
   apply Finset.sum_congr rfl
   intro a ha
   rw [hfilter]
   simp only [zf0, Finset.sum_const, nsmul_eq_mul, mul_comm]
lemma zgh0 (S : Finset ℕ) {q : ℕ}
  [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (c : ℂ) :
  zi0 S q χ =
   ∑ a : ZMod q, χ a * ((zf0 S q a.val : ℂ) - c) := by
 simp only [mul_sub, Finset.sum_sub_distrib]
 rw [← zgg0 S χ, ← Finset.sum_mul,
  MulChar.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]
lemma zgi0 (S : Finset ℕ) {q : ℕ} [NeZero q]
  (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (c B : ℝ) (hB : 0 ≤ B)
  (herror : ∀ a : ℕ, a < q → a.Coprime q →
   |(zf0 S q a : ℝ) - c| ≤ B) :
  ‖zi0 S q χ‖ ≤ q * B := by
 classical
 rw [zgh0 S χ hχ (c : ℂ)]
 calc
  _ ≤ ∑ a : ZMod q, ‖χ a * ((zf0 S q a.val : ℂ) - (c : ℂ))‖ :=
   norm_sum_le _ _
  _ ≤ ∑ _a : ZMod q, B := by
   apply Finset.sum_le_sum
   intro a ha
   by_cases hunit : IsUnit a
   ·have hcop : a.val.Coprime q := by
     have hcast : IsUnit (a.val : ZMod q) := by simpa only [ZMod.natCast_zmod_val] using hunit
     simpa only [ZMod.isUnit_iff_coprime] using hcast
    have hnorm : ‖(zf0 S q a.val : ℂ) - (c : ℂ)‖ ≤ B := by
     have hcast : (((zf0 S q a.val : ℝ) - c : ℝ) : ℂ) =
       (zf0 S q a.val : ℂ) - (c : ℂ) := by push_cast; rfl
     rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
     exact herror a.val a.val_lt hcop
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a)).trans hnorm
   ·rw [MulChar.map_nonunit χ hunit, zero_mul, norm_zero]
    exact hB
  _ = _ := by simp
lemma zgj0 (x q a : ℕ) :
  zf0 x.primesLE q a = primeCountUpTo x q a := by
 classical
 unfold zf0 primeCountUpTo
 apply congrArg Finset.card
 apply Finset.ext
 intro n
 constructor
 ·intro hn
  obtain ⟨hnprime, hnmod⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnle, hp⟩ := Nat.mem_primesLE.mp hnprime
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hnmod⟩
 ·intro hn
  obtain ⟨hnrange, hp, hnmod⟩ := Finset.mem_filter.mp hn
  have hnle : n ≤ x := by have := Finset.mem_range.mp hnrange; omega
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hnle, hp⟩, hnmod⟩
lemma zgk0 (x : ℕ) {q : ℕ}
  (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
  ‖zi0 x.primesLE q χ‖ ≤ (q : ℝ) * zD0 x q := by
 let : NeZero q := ⟨hq.ne'⟩
 apply zgi0 x.primesLE χ hχ
  ((zbW0 x : ℝ) / q.totient) _ (zcc0 x q)
 intro a ha hcop
 rw [zgj0]
 exact zgf0 x q a hq hcop
lemma zgl0 (l u : ℕ) (hlu : l ≤ u) (q : ℕ)
  (χ : DirichletCharacter ℂ q) :
  zi0 ((Finset.Ioc l u).filter Nat.Prime) q χ =
   zi0 u.primesLE q χ - zi0 l.primesLE q χ := by
 have hinterval : Finset.Ioc l u = Finset.Ico (l + 1) (u + 1) := by
  ext n
  simp only [Finset.mem_Ioc, Finset.mem_Ico]
  omega
 simp only [zi0, Nat.primesLE_eq_filter_range, Finset.sum_filter]
 rw [hinterval]
 exact Finset.sum_Ico_eq_sub _ (by omega)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zgm0 (S : ℕ → Finset ℕ) (T : ℕ)
  (a : ℕ → ℕ) (ha : ∀ q, 0 < q → q ≤ T → (a q).Coprime q) :
  (∑ q ∈ Finset.Ioc 0 T,
   |(zf0 (S q) q (a q) : ℝ) - ((S q).card : ℝ) / q.totient|) ≤
   ∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
    ((d * k).totient : ℝ)⁻¹ * ∑ ψ : za0 d,
     (‖zp0 (S (d * k)) d ψ.1‖ +
      ‖∑ n ∈ S (d * k) with ¬n.Coprime (d * k), ψ.1 n‖) := by
 calc
  _ ≤ ∑ q ∈ Finset.Ioc 0 T,
    (∑ d : q.divisors, ∑ ψ : za0 d.1,
     (‖zp0 (S q) d.1 ψ.1‖ +
      ‖∑ n ∈ S q with ¬n.Coprime q, ψ.1 n‖)) / q.totient := by
   apply Finset.sum_le_sum
   intro q hq
   have hq' := Finset.mem_Ioc.mp hq
   exact zfO0 (S q) hq'.1 (ha q hq'.1 hq'.2)
  _ = _ := zfX0 T
   (fun q d ψ => ‖zp0 (S q) d ψ.1‖ +
    ‖∑ n ∈ S q with ¬n.Coprime q, ψ.1 n‖)
lemma zgn0 (P Q : Finset ℕ) (M N K T : ℕ)
  (X : ℕ → ℕ) (hX : ∀ q, 0 < q → q ≤ T → X q ∈ Finset.Icc 1 K)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hPinterval : P ⊆ Finset.Ioc 0 M) (hQinterval : Q ⊆ Finset.Ioc 0 N)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r)
  (hsize : ∀ p ∈ P, ∀ r ∈ Q, T < p * r)
  (a : ℕ → ℕ) (ha : ∀ q, 0 < q → q ≤ T → (a q).Coprime q) :
  (∑ q ∈ Finset.Ioc 0 T,
   |(zf0 (zk0 P Q (X q)) q (a q) : ℝ) -
    ((zk0 P Q (X q)).card : ℝ) / q.totient|) ≤
   (4 * (1 + Real.log (T : ℝ))) *
    (∑ d ∈ Finset.Ioc 1 T,
     (∑ ψ : za0 d, zo0 P Q K d ψ.1) / d.totient) +
   (∑ p ∈ P, ((p.totient : ℝ)⁻¹ * (4 * (1 + Real.log (T : ℝ)))) *
    ∑ d ∈ Finset.Ioc 0 (T / p),
     (∑ ψ : za0 d, zd0 Q N d ψ.1) / d.totient) +
   ∑ r ∈ Q, ((r.totient : ℝ)⁻¹ * (4 * (1 + Real.log (T : ℝ)))) *
    ∑ d ∈ Finset.Ioc 0 (T / r),
     (∑ ψ : za0 d, zd0 P M d ψ.1) / d.totient := by
 classical
 let S (q : ℕ) := zk0 P Q (X q)
 let U (d : ℕ) := if d = 1 then 0 else
  ∑ ψ : za0 d, zo0 P Q K d ψ.1
 let VP (d : ℕ) := ∑ ψ : za0 d, zd0 P M d ψ.1
 let VQ (d : ℕ) := ∑ ψ : za0 d, zd0 Q N d ψ.1
 have hU (d : ℕ) : 0 ≤ U d := by
  dsimp only [U]
  split_ifs
  ·exact le_rfl
  ·exact Finset.sum_nonneg (fun ψ _ => zbu0 _ _ _ _ ψ.1)
 have hVP (d : ℕ) : 0 ≤ VP d :=
  Finset.sum_nonneg (fun ψ _ => zZ0 P M d ψ.1)
 have hVQ (d : ℕ) : 0 ≤ VQ d :=
  Finset.sum_nonneg (fun ψ _ => zZ0 Q N d ψ.1)
 have hcenter (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ T) :
   (∑ ψ : za0 d, ‖zp0 (S (d * k)) d ψ.1‖) ≤ U d := by
  by_cases hd1 : d = 1
  ·subst d
   simp only [U, if_pos rfl, zfH0, norm_zero,
    Finset.sum_const_zero, le_refl]
  ·rw [show U d = ∑ ψ : za0 d, zo0 P Q K d ψ.1
    from if_neg hd1]
   apply Finset.sum_le_sum
   intro ψ hψ
   rw [zfI0 _ (by omega) ψ, zi0]
   exact zfE0 P Q K d (X (d * k)) ψ.1
    (hX (d * k) (Nat.mul_pos hd hk) hdk)
 have hcorr (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ T) :
   (∑ ψ : za0 d, ‖∑ n ∈ S (d * k) with ¬n.Coprime (d * k), ψ.1 n‖) ≤
    (∑ p ∈ P with p ∣ d * k ∧ ¬p ∣ d, VQ d) +
    ∑ r ∈ Q with r ∣ d * k ∧ ¬r ∣ d, VP d := by
  calc
   _ ≤ ∑ ψ : za0 d,
     ((∑ p ∈ P with p ∣ d * k ∧ ¬p ∣ d, zd0 Q N d ψ.1) +
      ∑ r ∈ Q with r ∣ d * k ∧ ¬r ∣ d, zd0 P M d ψ.1) := by
    apply Finset.sum_le_sum
    intro ψ hψ
    rw [← zbv0 (S (d * k)) (Nat.dvd_mul_right d k) ψ.1]
    simpa only [Finset.filter_filter] using
     zfW0 P Q M N (X (d * k))
      (Nat.mul_pos hd hk) (Nat.dvd_mul_right d k) ψ.1 hP hQ hPinterval hQinterval
      hsep (fun p hp r hr => hdk.trans_lt (hsize p hp r hr))
   _ = _ := by
    rw [Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_comm
 have hUsum : (∑ d ∈ Finset.Ioc 0 T, U d / d.totient) =
   ∑ d ∈ Finset.Ioc 1 T,
    (∑ ψ : za0 d, zo0 P Q K d ψ.1) / d.totient := by
  have hfilter : (Finset.Ioc 0 T).filter (fun d => d ≠ 1) = Finset.Ioc 1 T := by
   ext d
   simp only [Finset.mem_filter, Finset.mem_Ioc]
   omega
  calc
   _ = ∑ d ∈ Finset.Ioc 0 T, if d ≠ 1 then
     (∑ ψ : za0 d, zo0 P Q K d ψ.1) / d.totient
     else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hd1 : d = 1 <;> simp [U, hd1]
   _ = _ := by rw [← Finset.sum_filter, hfilter]
 have hprimary := zga0 T U hU
 rw [hUsum] at hprimary
 calc
  _ ≤ ∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
    ((d * k).totient : ℝ)⁻¹ *
     ((∑ ψ : za0 d, ‖zp0 (S (d * k)) d ψ.1‖) +
      ∑ ψ : za0 d, ‖∑ n ∈ S (d * k) with ¬n.Coprime (d * k), ψ.1 n‖) := by
   simpa only [Finset.sum_add_distrib] using
    zgm0 S T a ha
  _ ≤ ∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
    ((d * k).totient : ℝ)⁻¹ *
     (U d + (∑ p ∈ P with p ∣ d * k ∧ ¬p ∣ d, VQ d) +
      ∑ r ∈ Q with r ∣ d * k ∧ ¬r ∣ d, VP d) := by
   apply Finset.sum_le_sum
   intro d hd
   apply Finset.sum_le_sum
   intro k hk
   have hdpos := (Finset.mem_Ioc.mp hd).1
   have hk' := Finset.mem_Ioc.mp hk
   have hdk : d * k ≤ T := by
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le hdpos).mp hk'.2
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   rw [add_assoc]
   exact add_le_add (hcenter d k hdpos hk'.1 hdk) (hcorr d k hdpos hk'.1 hdk)
  _ = (∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
     ((d * k).totient : ℝ)⁻¹ * U d) +
    (∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
     ((d * k).totient : ℝ)⁻¹ * ∑ p ∈ P with p ∣ d * k ∧ ¬p ∣ d, VQ d) +
    (∑ d ∈ Finset.Ioc 0 T, ∑ k ∈ Finset.Ioc 0 (T / d),
     ((d * k).totient : ℝ)⁻¹ * ∑ r ∈ Q with r ∣ d * k ∧ ¬r ∣ d, VP d) := by
   simp only [mul_add, Finset.sum_add_distrib]
  _ ≤ _ := add_le_add
   (add_le_add hprimary (zci0 P T hP VQ hVQ))
   (zci0 Q T hQ VP hVP)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zgo0 :
  ∀ A : ℝ, 0 ≤ A →
   ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ x : ℕ, X₀ ≤ x → ∀ q : ℕ, 0 < q →
     (q : ℝ) ≤ Real.sqrt (x : ℝ) / Real.rpow (Real.log (x : ℝ)) (A + 5) →
     ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖zi0 x.primesLE q χ‖ ≤
       C * (q : ℝ) * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A := by
 intro A hA
 obtain ⟨C, hC, X₀, hX₀, hbound⟩ :=
  zfA0 A hA
 refine ⟨C, hC, X₀, hX₀, ?_⟩
 intro x hx q hq hcut χ hχ
 have hsingle : zD0 x q ≤
   ∑ d ∈ Finset.Icc 1 q, zD0 x d :=
  Finset.single_le_sum (fun d _ => zcc0 x d)
   (Finset.mem_Icc.mpr ⟨hq, le_rfl⟩)
 calc
  _ ≤ (q : ℝ) * zD0 x q :=
   zgk0 x hq χ hχ
  _ ≤ (q : ℝ) * (C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A) :=
   mul_le_mul_of_nonneg_left (hsingle.trans (hbound x hx q hcut)) (Nat.cast_nonneg q)
  _ = _ := by ring
lemma zgp0 :
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
   ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ x : ℕ, X₀ ≤ x → ∀ q : ℕ, 0 < q →
     (q : ℝ) ≤ Real.rpow (Real.log (x : ℝ)) B →
     ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖zi0 x.primesLE q χ‖ ≤
       C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A := by
 intro A B hA hB
 obtain ⟨C, hC, Xsave, hXsave, hsave⟩ :=
  zgo0 (A + B) (add_nonneg hA hB)
 have hdom :=
  ((isLittleO_log_rpow_rpow_atTop (A + 2 * B + 5) (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
   tendsto_natCast_atTop_atTop).eventuallyLE
 rw [Filter.eventually_atTop] at hdom
 obtain ⟨Xgrow, hgrow⟩ := hdom
 refine ⟨C, hC, max Xsave Xgrow, hXsave.trans (le_max_left _ _), ?_⟩
 intro x hx q hq hqlog χ hχ
 have hxsave := (le_max_left Xsave Xgrow).trans hx
 have hxgrow := (le_max_right Xsave Xgrow).trans hx
 have hx4 : 4 ≤ x := hXsave.trans hxsave
 have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
 have hlogpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
 have hgrowth := hgrow x hxgrow
 simp only [Function.comp_apply, Real.norm_eq_abs] at hgrowth
 rw [abs_of_nonneg (Real.rpow_nonneg hlogpos.le _),
  abs_of_nonneg (Real.rpow_nonneg hxpos.le _), ← Real.sqrt_eq_rpow] at hgrowth
 have hcut : (q : ℝ) ≤
   Real.sqrt (x : ℝ) / Real.rpow (Real.log (x : ℝ)) (A + B + 5) := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).mpr
  calc
   _ ≤ Real.rpow (Real.log (x : ℝ)) B *
     Real.rpow (Real.log (x : ℝ)) (A + B + 5) :=
    mul_le_mul_of_nonneg_right hqlog (Real.rpow_nonneg hlogpos.le _)
   _ = Real.rpow (Real.log (x : ℝ)) (B + (A + B + 5)) :=
    (Real.rpow_add hlogpos B (A + B + 5)).symm
   _ = Real.rpow (Real.log (x : ℝ)) (A + 2 * B + 5) := by congr 1; ring
   _ ≤ _ := hgrowth
 calc
  _ ≤ C * (q : ℝ) * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) (A + B) :=
   hsave x hxsave q hq hcut χ hχ
  _ ≤ C * Real.rpow (Real.log (x : ℝ)) B * (x : ℝ) /
    Real.rpow (Real.log (x : ℝ)) (A + B) := by
   gcongr
   exact Real.rpow_nonneg hlogpos.le _
  _ = _ := by
   have hdenom : Real.rpow (Real.log (x : ℝ)) (A + B) =
     Real.rpow (Real.log (x : ℝ)) A * Real.rpow (Real.log (x : ℝ)) B :=
    Real.rpow_add hlogpos A B
   rw [hdenom]
   have hpowB : Real.rpow (Real.log (x : ℝ)) B ≠ 0 := (Real.rpow_pos_of_pos hlogpos B).ne'
   field_simp
lemma zgq0 (L U q : ℕ) (hLU : L ≤ U)
  (χ : DirichletCharacter ℂ q) (B : ℝ) (hB : 0 ≤ B)
  (hprefix : ∀ x : ℕ, L ≤ x → x ≤ U → ‖zi0 x.primesLE q χ‖ ≤ B) :
  zd0 ((Finset.Ioc L U).filter Nat.Prime) U q χ ≤ 2 * B := by
 unfold zd0
 split_ifs with hU
 ·apply Finset.sup'_le
  intro X hX
  have hXU := (Finset.mem_Icc.mp hX).2
  by_cases hLX : L ≤ X
  ·have hfilter : ((Finset.Ioc L U).filter Nat.Prime).filter (fun n => n ≤ X) =
     (Finset.Ioc L X).filter Nat.Prime := by
    apply Finset.ext
    intro n
    constructor
    ·intro hn
     obtain ⟨hnprime, hnX⟩ := Finset.mem_filter.mp hn
     obtain ⟨hnLU, hp⟩ := Finset.mem_filter.mp hnprime
     exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Finset.mem_Ioc.mp hnLU).1, hnX⟩, hp⟩
    ·intro hn
     obtain ⟨hnLX, hp⟩ := Finset.mem_filter.mp hn
     obtain ⟨hnL, hnX⟩ := Finset.mem_Ioc.mp hnLX
     exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hnL, hnX.trans hXU⟩, hp⟩, hnX⟩
   rw [hfilter]
   change ‖zi0 ((Finset.Ioc L X).filter Nat.Prime) q χ‖ ≤ 2 * B
   rw [zgl0 L X hLX q χ]
   calc
    _ ≤ ‖zi0 X.primesLE q χ‖ + ‖zi0 L.primesLE q χ‖ :=
     norm_sub_le _ _
    _ ≤ B + B := add_le_add (hprefix X hLX hXU) (hprefix L le_rfl hLU)
    _ = _ := by ring
  ·have hempty : ((Finset.Ioc L U).filter Nat.Prime).filter (fun n => n ≤ X) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnL := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn'.1).1).1
    omega
   rw [hempty, Finset.sum_empty, norm_zero]
   positivity
 ·positivity
lemma zgr0 :
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
   ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ L U : ℕ, X₀ ≤ L → L ≤ U → ∀ q : ℕ, 0 < q →
     (q : ℝ) ≤ Real.rpow (Real.log (L : ℝ)) B →
     ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      zd0 ((Finset.Ioc L U).filter Nat.Prime) U q χ ≤
       C * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A := by
 intro A B hA hB
 obtain ⟨C, hC, X₀, hX₀, hsave⟩ :=
  zgp0 A B hA hB
 refine ⟨2 * C, by positivity, X₀, hX₀, ?_⟩
 intro L U hL hLU q hq hqlog χ hχ
 have hL4 : 4 ≤ L := hX₀.trans hL
 have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
 have hlogLpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
 have hprefix (x : ℕ) (hLx : L ≤ x) (hxU : x ≤ U) :
   ‖zi0 x.primesLE q χ‖ ≤
    C * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A := by
  have hlogLx : Real.log (L : ℝ) ≤ Real.log (x : ℝ) :=
   Real.log_le_log hLpos (by exact_mod_cast hLx)
  have hqx : (q : ℝ) ≤ Real.rpow (Real.log (x : ℝ)) B :=
   hqlog.trans (Real.rpow_le_rpow hlogLpos.le hlogLx hB)
  calc
   _ ≤ C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A :=
    hsave x (hL.trans hLx) q hq hqx χ hχ
   _ ≤ C * (U : ℝ) / Real.rpow (Real.log (x : ℝ)) A :=
    div_le_div_of_nonneg_right
     (mul_le_mul_of_nonneg_left (by exact_mod_cast hxU) hC)
     (Real.rpow_nonneg (hlogLpos.le.trans hlogLx) _)
   _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos hlogLpos A) (Real.rpow_le_rpow hlogLpos.le hlogLx hA)
 calc
  _ ≤ 2 * (C * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A) :=
   zgq0 L U q hLU χ _
    (div_nonneg (mul_nonneg hC (Nat.cast_nonneg U)) (Real.rpow_nonneg hlogLpos.le A)) hprefix
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zgs0 :
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
   ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ L U : ℕ, X₀ ≤ L → L ≤ U →
     ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
     ∀ K q : ℕ, 0 < q → (q : ℝ) ≤ Real.rpow (Real.log (L : ℝ)) B →
     ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      zo0 P ((Finset.Ioc L U).filter Nat.Prime) K q χ ≤
       C * (P.card : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A := by
 intro A B hA hB
 obtain ⟨C, hC, X₀, hX₀, hsave⟩ :=
  zgr0 A B hA hB
 refine ⟨C, hC, X₀, hX₀, ?_⟩
 intro L U hL hLU P hP hPL K q hq hqlog χ hχ
 have hQ : ∀ r ∈ (Finset.Ioc L U).filter Nat.Prime, r.Prime :=
  fun r hr => (Finset.mem_filter.mp hr).2
 have hsep : ∀ p ∈ P, ∀ r ∈ (Finset.Ioc L U).filter Nat.Prime, p < r := by
  intro p hp r hr
  exact (hPL p hp).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
 have hQinterval : (Finset.Ioc L U).filter Nat.Prime ⊆ Finset.Ioc 0 U := by
  intro r hr
  have hrLU := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
  exact Finset.mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt hrLU.1, hrLU.2⟩
 calc
  _ ≤ (P.card : ℝ) * zd0 ((Finset.Ioc L U).filter Nat.Prime) U q χ :=
   zfT0 P _ K U q χ hP hQ hsep hQinterval
  _ ≤ (P.card : ℝ) * (C * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A) :=
   mul_le_mul_of_nonneg_left (hsave L U hL hLU q hq hqlog χ hχ) (Nat.cast_nonneg _)
  _ = _ := by ring
lemma zgt0 :
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
   ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ L U : ℕ, X₀ ≤ L → L ≤ U →
     ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
     ∀ K D : ℕ, (D : ℝ) ≤ Real.rpow (Real.log (L : ℝ)) B →
      (∑ d ∈ Finset.Ioc 1 D,
       (∑ ψ : za0 d,
        zo0 P ((Finset.Ioc L U).filter Nat.Prime) K d ψ.1) /
         d.totient) ≤
       C * (D : ℝ) * (P.card : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A := by
 classical
 intro A B hA hB
 obtain ⟨C, hC, X₀, hX₀, hsave⟩ :=
  zgs0 A B hA hB
 refine ⟨C, hC, X₀, hX₀, ?_⟩
 intro L U hL hLU P hP hPL K D hD
 let E := C * (P.card : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A
 have hL4 : 4 ≤ L := hX₀.trans hL
 have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_natCast_nonneg L
 have hE : 0 ≤ E := div_nonneg
  (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  (Real.rpow_nonneg hlog A)
 calc
  _ ≤ ∑ d ∈ Finset.Ioc 1 D, E := by
   apply Finset.sum_le_sum
   intro d hd
   obtain ⟨hd1, hdD⟩ := Finset.mem_Ioc.mp hd
   have hdpos : 0 < d := by omega
   have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
   have hdlog : (d : ℝ) ≤ Real.rpow (Real.log (L : ℝ)) B :=
    (by exact_mod_cast hdD : (d : ℝ) ≤ D).trans hD
   calc
    _ ≤ ((Fintype.card (za0 d) : ℝ) * E) / d.totient := by
     apply div_le_div_of_nonneg_right _ hphi.le
     calc
      _ ≤ ∑ ψ : za0 d, E := by
       apply Finset.sum_le_sum
       intro ψ hψ
       exact hsave L U hL hLU P hP hPL K d hdpos hdlog ψ.1
        (zfz0 hd1 ψ)
      _ = _ := by simp
    _ ≤ ((d.totient : ℝ) * E) / d.totient := by
     apply div_le_div_of_nonneg_right _ hphi.le
     apply mul_le_mul_of_nonneg_right _ hE
     exact_mod_cast zbq0 hdpos
    _ = E := by field_simp
  _ ≤ (D : ℝ) * E := by
   rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
   apply mul_le_mul_of_nonneg_right _ hE
   exact_mod_cast Nat.sub_le D 1
  _ = _ := by dsimp only [E]; ring
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
noncomputable def zz0 (S : Finset ℕ) (N T : ℕ) : ℝ :=
 (S.card : ℝ) + ((Nat.log 2 T + 1 : ℕ) : ℝ) *
  (3 * zb0 * (Real.sqrt (N : ℝ) + 2 * T) * Real.sqrt S.card *
   Real.log (2 * (N : ℝ)))
lemma zgu0 (S : Finset ℕ) (N T : ℕ) (hN : 0 < N) :
  0 ≤ zz0 S N T := by
 have hc3 := zE0.le
 have hlog : 0 ≤ Real.log (2 * (N : ℝ)) := by
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith
 unfold zz0
 positivity
lemma zgv0 (S : Finset ℕ) (N T : ℕ)
  (hN : 0 < N) (hS : S ⊆ Finset.Ioc 0 N) :
  (∑ d ∈ Finset.Ioc 0 T,
   (∑ ψ : za0 d, zd0 S N d ψ.1) / d.totient) ≤
   zz0 S N T := by
 by_cases hT : 0 < T
 ·simpa only [zero_add, zz0] using
   zge0 T 0 N hT hN S (by simpa only [zero_add] using hS)
 ·have hz : T = 0 := Nat.eq_zero_of_not_pos hT
  subst T
  simpa only [Finset.Ioc_self, Finset.sum_empty] using
   zgu0 S N 0 hN
noncomputable def zP0 (P Q : Finset ℕ)
  (m₀ M N D T : ℕ) : ℝ :=
 ((Nat.log 2 T + 1 : ℕ) : ℝ) * (zb0 *
  ((2 / (D : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) +
   2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (N : ℝ) + 4 * T) *
  Real.sqrt P.card * Real.sqrt Q.card *
   Real.log (2 * (((m₀ + M) * N : ℕ) : ℝ)))
lemma zgw0 :
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
   ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ L U m₀ M D T : ℕ,
     X₀ ≤ L → L ≤ U → 0 < M → 0 < D → D ≤ T → T < L →
     (D : ℝ) ≤ Real.rpow (Real.log (L : ℝ)) B →
     ∀ X : ℕ → ℕ, (∀ q, 0 < q → q ≤ T → X q ∈ Finset.Icc 1 ((m₀ + M) * U)) →
     ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
     P ⊆ Finset.Ioc m₀ (m₀ + M) →
     ∀ a : ℕ → ℕ, (∀ q, 0 < q → q ≤ T → (a q).Coprime q) →
     let Q := (Finset.Ioc L U).filter Nat.Prime
     (∑ q ∈ Finset.Ioc 0 T,
      |(zf0 (zk0 P Q (X q)) q (a q) : ℝ) -
       ((zk0 P Q (X q)).card : ℝ) / q.totient|) ≤
      (4 * (1 + Real.log (T : ℝ))) *
       (C * (D : ℝ) * (P.card : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A +
        zP0 P Q m₀ M U D T +
        ∑ p ∈ P, zz0 Q U (T / p) / p.totient) := by
 classical
 intro A B hA hB
 obtain ⟨C, hC, X₀, hX₀, hsmall⟩ :=
  zgt0 A B hA hB
 refine ⟨C, hC, X₀, hX₀, ?_⟩
 intro L U m₀ M D T hL hLU hM hD hDT hTL hDlog X hX P hP hPL hPinterval a ha
 let Q := (Finset.Ioc L U).filter Nat.Prime
 let W := 4 * (1 + Real.log (T : ℝ))
 have hW : 0 ≤ W := by dsimp only [W]; have := Real.log_natCast_nonneg T; positivity
 have hU : 0 < U := by have := hX₀.trans hL; omega
 have hT : 0 < T := hD.trans_le hDT
 have hQ : ∀ r ∈ Q, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
 have hQinterval : Q ⊆ Finset.Ioc 0 U := by
  intro r hr
  have hrLU := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
  exact Finset.mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt hrLU.1, hrLU.2⟩
 have hPzero : P ⊆ Finset.Ioc 0 (m₀ + M) := by
  intro p hp
  exact Finset.mem_Ioc.mpr ⟨(hP p hp).pos, (Finset.mem_Ioc.mp (hPinterval hp)).2⟩
 have hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r := by
  intro p hp r hr
  exact (hPL p hp).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
 have hsize : ∀ p ∈ P, ∀ r ∈ Q, T < p * r := by
  intro p hp r hr
  have hrT := hTL.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
  have hpr : r ≤ p * r := by simpa only [one_mul] using Nat.mul_le_mul_right r (hP p hp).one_le
  exact hrT.trans_le hpr
 have hlarge :
   (∑ d ∈ Finset.Ioc D T,
    (∑ ψ : za0 d,
     zo0 P Q ((m₀ + M) * U) d ψ.1) / d.totient) ≤
    zP0 P Q m₀ M U D T := by
  simpa only [zero_add, zP0] using
   zgc0 D T m₀ M 0 U hD hT hM hU
    P Q hPinterval (by simpa only [zero_add] using hQinterval) hP hQ hsep
 have hcenter :
   (∑ d ∈ Finset.Ioc 1 T,
    (∑ ψ : za0 d,
     zo0 P Q ((m₀ + M) * U) d ψ.1) / d.totient) ≤
    C * (D : ℝ) * (P.card : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A +
     zP0 P Q m₀ M U D T := by
  rw [← Finset.sum_Ioc_consecutive
   (fun d => (∑ ψ : za0 d,
    zo0 P Q ((m₀ + M) * U) d ψ.1) / (d.totient : ℝ)) hD hDT]
  exact add_le_add (hsmall L U hL hLU P hP hPL ((m₀ + M) * U) D hDlog) hlarge
 have hPcorrection :
   (∑ p ∈ P, ((p.totient : ℝ)⁻¹ * W) *
    ∑ d ∈ Finset.Ioc 0 (T / p),
     (∑ ψ : za0 d, zd0 Q U d ψ.1) / d.totient) ≤
    W * ∑ p ∈ P, zz0 Q U (T / p) / p.totient := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  calc
   _ ≤ ((p.totient : ℝ)⁻¹ * W) * zz0 Q U (T / p) :=
    mul_le_mul_of_nonneg_left (zgv0 Q U (T / p) hU hQinterval)
     (mul_nonneg (by positivity) hW)
   _ = _ := by ring
 have hQcorrection :
   (∑ r ∈ Q, ((r.totient : ℝ)⁻¹ * W) *
    ∑ d ∈ Finset.Ioc 0 (T / r),
     (∑ ψ : za0 d, zd0 P (m₀ + M) d ψ.1) /
      d.totient) = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  have hrT := hTL.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
  have hz : T / r = 0 := Nat.div_eq_of_lt hrT
  simp only [hz, Finset.Ioc_self, Finset.sum_empty, mul_zero]
 calc
  _ ≤ W *
    (∑ d ∈ Finset.Ioc 1 T,
     (∑ ψ : za0 d,
      zo0 P Q ((m₀ + M) * U) d ψ.1) / d.totient) +
    (∑ p ∈ P, ((p.totient : ℝ)⁻¹ * W) *
     ∑ d ∈ Finset.Ioc 0 (T / p),
      (∑ ψ : za0 d, zd0 Q U d ψ.1) / d.totient) +
    (∑ r ∈ Q, ((r.totient : ℝ)⁻¹ * W) *
     ∑ d ∈ Finset.Ioc 0 (T / r),
      (∑ ψ : za0 d, zd0 P (m₀ + M) d ψ.1) /
       d.totient) :=
   zgn0 P Q (m₀ + M) U ((m₀ + M) * U) T X hX
    hP hQ hPzero hQinterval hsep hsize a ha
  _ ≤ W *
    (C * (D : ℝ) * (P.card : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A +
     zP0 P Q m₀ M U D T) +
    W * (∑ p ∈ P, zz0 Q U (T / p) / p.totient) + 0 :=
   add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcenter hW) hPcorrection) hQcorrection.le
  _ = _ := by dsimp only [W]; ring
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
noncomputable def zv0 (M U T : ℕ) : ℝ :=
 (U : ℝ) + ((Nat.log 2 T + 1 : ℕ) : ℝ) *
  (3 * zb0 * (Real.sqrt (U : ℝ) + 2 * ((T : ℝ) / M)) *
   Real.sqrt (U : ℝ) * Real.log (2 * (U : ℝ)))
lemma zgx0 (M U T : ℕ) (hU : 0 < U) :
  0 ≤ zv0 M U T := by
 have hc3 := zE0.le
 have hlog : 0 ≤ Real.log (2 * (U : ℝ)) := by
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ U := by exact_mod_cast hU
  linarith
 unfold zv0
 positivity
lemma zgy0 (P Q : Finset ℕ) (M U T : ℕ)
  (hM : 0 < M) (hU : 0 < U)
  (hP : ∀ p ∈ P, p.Prime)
  (hPinterval : P ⊆ Finset.Ioc M (M + M)) (hQinterval : Q ⊆ Finset.Ioc 0 U) :
  (∑ p ∈ P, zz0 Q U (T / p) / p.totient) ≤
   zv0 M U T := by
 have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
 have hPcard : P.card ≤ M := by
  calc
   _ ≤ (Finset.Ioc M (M + M)).card := Finset.card_le_card hPinterval
   _ = M := by simp
 have hQcard : Q.card ≤ U := by
  calc
   _ ≤ (Finset.Ioc 0 U).card := Finset.card_le_card hQinterval
   _ = U := by simp
 have hQcardReal : (Q.card : ℝ) ≤ U := by exact_mod_cast hQcard
 have hc3 := zE0.le
 have hlog : 0 ≤ Real.log (2 * (U : ℝ)) := by
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ U := by exact_mod_cast hU
  linarith
 have hE := zgx0 M U T hU
 have hpoint (p : ℕ) (hp : p ∈ P) :
   zz0 Q U (T / p) ≤ zv0 M U T := by
  have hMp : M ≤ p := (Finset.mem_Ioc.mp (hPinterval hp)).1.le
  have hdiv : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / M := by
   apply (le_div_iff₀ hMreal).mpr
   have hnat : (T / p) * M ≤ T :=
    (Nat.mul_le_mul_left (T / p) hMp).trans (Nat.div_mul_le_self T p)
   exact_mod_cast hnat
  have hcount : ((Nat.log 2 (T / p) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 T + 1 : ℕ) : ℝ) := by
   exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self T p)) 1
  unfold zz0 zv0
  gcongr
 calc
  _ ≤ ∑ p ∈ P, zv0 M U T / M := by
   apply Finset.sum_le_sum
   intro p hp
   have hphi : M ≤ p.totient := by
    rw [Nat.totient_prime (hP p hp)]
    have := (Finset.mem_Ioc.mp (hPinterval hp)).1
    omega
   have hphiReal : (M : ℝ) ≤ p.totient := by exact_mod_cast hphi
   calc
    _ ≤ zv0 M U T / p.totient :=
     div_le_div_of_nonneg_right (hpoint p hp) (Nat.cast_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left hE hMreal hphiReal
  _ = (P.card : ℝ) * (zv0 M U T / M) := by simp
  _ ≤ (M : ℝ) * (zv0 M U T / M) :=
   mul_le_mul_of_nonneg_right (by exact_mod_cast hPcard) (div_nonneg hE hMreal.le)
  _ = _ := by field_simp
noncomputable def zL0 (M U D T : ℕ) : ℝ :=
 ((Nat.log 2 T + 1 : ℕ) : ℝ) * zb0 *
  ((2 / (D : ℝ)) * (M : ℝ) * U +
   2 * (M : ℝ) * Real.sqrt (U : ℝ) + 2 * (U : ℝ) * Real.sqrt (M : ℝ) +
   4 * T * Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ)) *
  Real.log (2 * (((M + M) * U : ℕ) : ℝ))
lemma zgz0 (P Q : Finset ℕ) (M U D T : ℕ)
  (hM : 0 < M) (hU : 0 < U)
  (hPinterval : P ⊆ Finset.Ioc M (M + M)) (hQinterval : Q ⊆ Finset.Ioc 0 U) :
  zP0 P Q M M U D T ≤ zL0 M U D T := by
 have hPcard : (P.card : ℝ) ≤ M := by
  exact_mod_cast (Finset.card_le_card hPinterval).trans_eq (by simp)
 have hQcard : (Q.card : ℝ) ≤ U := by
  exact_mod_cast (Finset.card_le_card hQinterval).trans_eq (by simp)
 have hc3 := zE0.le
 have hlog : 0 ≤ Real.log (2 * (((M + M) * U : ℕ) : ℝ)) := by
  apply Real.log_nonneg
  have hK : (1 : ℝ) ≤ (((M + M) * U : ℕ) : ℝ) := by
   exact_mod_cast Nat.mul_pos (by omega : 0 < M + M) hU
  linarith
 have halgebra :
   ((2 / (D : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ) +
    2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (U : ℝ) + 4 * T) *
     Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ) =
   (2 / (D : ℝ)) * (M : ℝ) * U +
    2 * (M : ℝ) * Real.sqrt (U : ℝ) + 2 * (U : ℝ) * Real.sqrt (M : ℝ) +
    4 * T * Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ) := by
  ring_nf
  simp only [Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg U)]
  ring
 unfold zP0 zL0
 calc
  _ ≤ ((Nat.log 2 T + 1 : ℕ) : ℝ) * (zb0 *
    ((2 / (D : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ) +
     2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (U : ℝ) + 4 * T) *
    Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ) *
     Real.log (2 * (((M + M) * U : ℕ) : ℝ))) := by gcongr
  _ = _ := by
   calc
    _ = ((Nat.log 2 T + 1 : ℕ) : ℝ) * zb0 *
      (((2 / (D : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ) +
       2 * Real.sqrt (M : ℝ) + 2 * Real.sqrt (U : ℝ) + 4 * T) *
       Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ)) *
        Real.log (2 * (((M + M) * U : ℕ) : ℝ)) := by ring
    _ = _ := by rw [halgebra]
lemma zgA0 :
  ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
   ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
    ∀ L U M D T : ℕ,
     X₀ ≤ L → L ≤ U → 0 < M → 0 < D → D ≤ T → T < L →
     (D : ℝ) ≤ Real.rpow (Real.log (L : ℝ)) B →
     ∀ X : ℕ → ℕ, (∀ q, 0 < q → q ≤ T → X q ∈ Finset.Icc 1 ((M + M) * U)) →
     ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
     P ⊆ Finset.Ioc M (M + M) →
     ∀ a : ℕ → ℕ, (∀ q, 0 < q → q ≤ T → (a q).Coprime q) →
     let Q := (Finset.Ioc L U).filter Nat.Prime
     (∑ q ∈ Finset.Ioc 0 T,
      |(zf0 (zk0 P Q (X q)) q (a q) : ℝ) -
       ((zk0 P Q (X q)).card : ℝ) / q.totient|) ≤
      (4 * (1 + Real.log (T : ℝ))) *
       (C * (D : ℝ) * (M : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A +
        zL0 M U D T +
        zv0 M U T) := by
 intro A B hA hB
 obtain ⟨C, hC, X₀, hX₀, hblock⟩ := zgw0 A B hA hB
 refine ⟨C, hC, X₀, hX₀, ?_⟩
 intro L U M D T hL hLU hM hD hDT hTL hDlog X hX P hP hPL hPinterval a ha
 let Q := (Finset.Ioc L U).filter Nat.Prime
 have hU : 0 < U := by have := hX₀.trans hL; omega
 have hQinterval : Q ⊆ Finset.Ioc 0 U := by
  intro r hr
  have hrLU := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
  exact Finset.mem_Ioc.mpr ⟨(Nat.zero_le L).trans_lt hrLU.1, hrLU.2⟩
 have hPcard : (P.card : ℝ) ≤ M := by
  exact_mod_cast (Finset.card_le_card hPinterval).trans_eq (by simp)
 have hsmall :
   C * (D : ℝ) * (P.card : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A ≤
    C * (D : ℝ) * (M : ℝ) * (U : ℝ) / Real.rpow (Real.log (L : ℝ)) A := by
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Real.log_natCast_nonneg L) A)
  gcongr
 apply (hblock L U M M D T hL hLU hM hD hDT hTL hDlog X hX P hP hPL hPinterval a ha).trans
 apply mul_le_mul_of_nonneg_left
 ·exact add_le_add
   (add_le_add hsmall (zgz0 P Q M U D T hM hU hPinterval hQinterval))
   (zgy0 P Q M U T hM hU hP hPinterval hQinterval)
 ·have := Real.log_natCast_nonneg T
  positivity
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
def zM0 (P : Finset ℕ) (L X : ℕ) : Finset ℕ :=
 zk0 P ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) X
def zw0 (P : Finset ℕ) (L X α : ℕ) : Finset ℕ :=
 zk0 (P.filter (fun p => p ∈ dyadicBlock α))
  ((Finset.Ioc L (L ^ 2 / 2 ^ α)).filter Nat.Prime) X
lemma zgB0 (L X M p : ℕ) (hM : 0 < M)
  (hMp : M ≤ p) (hX : X ≤ L ^ 2) :
  ((Finset.Ioc L (L ^ 2)).filter Nat.Prime).filter (fun r => p * r ≤ X) =
   ((Finset.Ioc L (L ^ 2 / M)).filter Nat.Prime).filter (fun r => p * r ≤ X) := by
 apply Finset.ext
 intro r
 constructor
 ·intro hr
  obtain ⟨hrprime, hrprod⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrIoc, hprime⟩ := Finset.mem_filter.mp hrprime
  have hMr : r * M ≤ L ^ 2 := by
   calc
    r * M = M * r := mul_comm _ _
    _ ≤ p * r := Nat.mul_le_mul_right r hMp
    _ ≤ X := hrprod
    _ ≤ _ := hX
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
   ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hrIoc).1,
    (Nat.le_div_iff_mul_le hM).mpr hMr⟩, hprime⟩, hrprod⟩
 ·intro hr
  obtain ⟨hrprime, hrprod⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrIoc, hprime⟩ := Finset.mem_filter.mp hrprime
  obtain ⟨hrL, hrU⟩ := Finset.mem_Ioc.mp hrIoc
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
   ⟨Finset.mem_Ioc.mpr ⟨hrL, hrU.trans (Nat.div_le_self _ _)⟩, hprime⟩, hrprod⟩
lemma zck0 {A : Type*} [AddCommMonoid A]
  (P : Finset ℕ) (L X : ℕ) (w : ℕ → A)
  (hP : ∀ p ∈ P, p.Prime) (hPL : ∀ p ∈ P, p ≤ L) (hX : X ≤ L ^ 2) :
  (∑ n ∈ zM0 P L X, w n) =
   ∑ α ∈ zl0 L, ∑ n ∈ zw0 P L X α, w n := by
 have hQ (U : ℕ) : ∀ q ∈ (Finset.Ioc L U).filter Nat.Prime, q.Prime :=
  fun q hq => (Finset.mem_filter.mp hq).2
 have hsep (U : ℕ) : ∀ p ∈ P, ∀ q ∈ (Finset.Ioc L U).filter Nat.Prime, p < q := by
  intro p hp q hq
  exact (hPL p hp).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
 rw [zM0, zbd0 P _ X w hP (hQ _) (hsep _)]
 rw [zbs0 (X := L) P (fun p hp => ⟨(hP p hp).two_le, hPL p hp⟩)]
 apply Finset.sum_congr rfl
 intro α hα
 have hPα : ∀ p ∈ P.filter (fun p => p ∈ dyadicBlock α), p.Prime :=
  fun p hp => hP p (Finset.mem_filter.mp hp).1
 have hsepα : ∀ p ∈ P.filter (fun p => p ∈ dyadicBlock α),
   ∀ q ∈ (Finset.Ioc L (L ^ 2 / 2 ^ α)).filter Nat.Prime, p < q :=
  fun p hp q hq => hsep _ p (Finset.mem_filter.mp hp).1 q hq
 rw [zw0, zbd0 _ _ X w hPα (hQ _) hsepα]
 apply Finset.sum_congr rfl
 intro p hp
 have hMp : 2 ^ α ≤ p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).2).1.le
 rw [zgB0 L X (2 ^ α) p (by positivity) hMp hX]
lemma zgC0 (P : Finset ℕ) (L X : ℕ)
  (hP : ∀ p ∈ P, p.Prime) (hPL : ∀ p ∈ P, p ≤ L) (hX : X ≤ L ^ 2) :
  ((zM0 P L X).card : ℝ) =
   ∑ α ∈ zl0 L, ((zw0 P L X α).card : ℝ) := by
 simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
  zck0 P L X (fun _ => (1 : ℝ)) hP hPL hX
lemma zgD0 (P : Finset ℕ) (L X q a : ℕ)
  (hP : ∀ p ∈ P, p.Prime) (hPL : ∀ p ∈ P, p ≤ L) (hX : X ≤ L ^ 2) :
  (zf0 (zM0 P L X) q a : ℝ) =
   ∑ α ∈ zl0 L,
    (zf0 (zw0 P L X α) q a : ℝ) := by
 simpa only [zf0, Finset.natCast_card_filter] using
  zck0 P L X
   (fun n => if n ≡ a [MOD q] then (1 : ℝ) else 0) hP hPL hX
lemma zgE0 (P : Finset ℕ) (L X q a : ℕ)
  (hP : ∀ p ∈ P, p.Prime) (hPL : ∀ p ∈ P, p ≤ L) (hX : X ≤ L ^ 2) :
  (zf0 (zM0 P L X) q a : ℝ) -
    ((zM0 P L X).card : ℝ) / q.totient =
   ∑ α ∈ zl0 L,
    ((zf0 (zw0 P L X α) q a : ℝ) -
     ((zw0 P L X α).card : ℝ) / q.totient) := by
 rw [zgD0 P L X q a hP hPL hX,
  zgC0 P L X hP hPL hX,
  Finset.sum_sub_distrib, Finset.sum_div]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zgF0 (L M U D T s : ℝ)
  (hL : 1 ≤ L) (hM : 1 ≤ M) (hU : 0 ≤ U) (_hT : 0 ≤ T)
  (hML : M ≤ L) (hMU : M * U ≤ L ^ 2)
  (hs : 1 ≤ s) (hsM : s ^ 2 ≤ M) (hTs : T * s ≤ L) (hsD : s ≤ D) :
  M * U / D ≤ L ^ 2 / s ∧
  M * Real.sqrt U ≤ L ^ 2 / s ∧
  U * Real.sqrt M ≤ L ^ 2 / s ∧
  T * Real.sqrt M * Real.sqrt U ≤ L ^ 2 / s ∧
  U ≤ L ^ 2 / s ∧
  (T / M) * Real.sqrt U ≤ L ^ 2 / s := by
 have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
 have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
 have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs
 have hDpos : 0 < D := hspos.trans_le hsD
 have hsroot : s ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hsM
 have hsleM : s ≤ M := by nlinarith
 have hrootprod : Real.sqrt M * Real.sqrt U ≤ L := by
  calc
   _ = Real.sqrt (M * U) := (Real.sqrt_mul hMpos.le U).symm
   _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt hMU
   _ = L := Real.sqrt_sq hLpos.le
 have hUle : U ≤ L ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hM hU
  linarith
 have hrootU : Real.sqrt U ≤ L := Real.sqrt_le_iff.mpr ⟨hLpos.le, hUle⟩
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
 ·exact (div_le_div_of_nonneg_right hMU hDpos.le).trans
   (div_le_div_of_nonneg_left (sq_nonneg L) hspos hsD)
 ·apply (le_div_iff₀ hspos).mpr
  calc
   _ = M * (s * Real.sqrt U) := by ring
   _ ≤ M * (Real.sqrt M * Real.sqrt U) := by gcongr
   _ ≤ M * L := mul_le_mul_of_nonneg_left hrootprod hMpos.le
   _ ≤ L ^ 2 := by nlinarith
 ·apply (le_div_iff₀ hspos).mpr
  calc
   _ = U * (s * Real.sqrt M) := by ring
   _ ≤ U * (Real.sqrt M * Real.sqrt M) := by gcongr
   _ = M * U := by rw [Real.mul_self_sqrt hMpos.le]; ring
   _ ≤ _ := hMU
 ·apply (le_div_iff₀ hspos).mpr
  calc
   _ = (T * s) * (Real.sqrt M * Real.sqrt U) := by ring
   _ ≤ L * L := by gcongr
   _ = _ := by ring
 ·apply (le_div_iff₀ hspos).mpr
  calc
   U * s ≤ U * M := mul_le_mul_of_nonneg_left hsleM hU
   _ = M * U := mul_comm _ _
   _ ≤ _ := hMU
 ·apply (le_div_iff₀ hspos).mpr
  calc
   _ = (T * s) * Real.sqrt U / M := by ring
   _ ≤ L * L / M := by gcongr
   _ ≤ L ^ 2 := by simpa only [sq] using div_le_self (sq_nonneg L) hM
lemma zbw0 (L M U T : ℕ)
  (hL : 4 ≤ L) (hM : 0 < M) (hU : 0 < U) (hT : 0 < T) (hTL : T ≤ L)
  (hMU : (M : ℝ) * U ≤ (L : ℝ) ^ 2) :
  4 * (1 + Real.log (T : ℝ)) ≤ 8 * Real.log (L : ℝ) ∧
  ((Nat.log 2 T + 1 : ℕ) : ℝ) ≤ 4 * Real.log (L : ℝ) ∧
  Real.log (2 * (U : ℝ)) ≤ 3 * Real.log (L : ℝ) ∧
  Real.log (2 * (((M + M) * U : ℕ) : ℝ)) ≤ 4 * Real.log (L : ℝ) := by
 have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
 have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
 have hUpos : (0 : ℝ) < U := by exact_mod_cast hU
 have hMone : (1 : ℝ) ≤ M := by exact_mod_cast hM
 have hlogL : 1 ≤ Real.log (L : ℝ) := zbk0 hL
 have hlogTL : Real.log (T : ℝ) ≤ Real.log (L : ℝ) :=
  Real.log_le_log hTpos (by exact_mod_cast hTL)
 have hlogTwo : Real.log 2 ≤ Real.log (L : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ L by omega))
 have hlogTwoHalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  linarith
 have hUbound : (U : ℝ) ≤ (L : ℝ) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right hMone hUpos.le
  linarith
 have htwoT : Real.log (2 * (T : ℝ)) ≤ 2 * Real.log (L : ℝ) := by
  rw [Real.log_mul (by norm_num) hTpos.ne']
  linarith
 have htwoU : Real.log (2 * (U : ℝ)) ≤ 3 * Real.log (L : ℝ) := by
  calc
   _ ≤ Real.log (2 * (L : ℝ) ^ 2) := Real.log_le_log (by positivity) (by gcongr)
   _ = Real.log 2 + 2 * Real.log (L : ℝ) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hLpos.ne'), Real.log_pow]
    norm_num
   _ ≤ _ := by linarith
 refine ⟨by linarith, ?_, htwoU, ?_⟩
 ·have hcount : ((Nat.log 2 T + 1 : ℕ) : ℝ) ≤ Real.log (2 * (T : ℝ)) / Real.log 2 := by
   simpa only [zl0, Finset.card_range] using zfj0 hT
  apply hcount.trans
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  nlinarith
 ·calc
   _ ≤ Real.log (4 * (L : ℝ) ^ 2) := by
    apply Real.log_le_log
    ·positivity
    ·push_cast
     nlinarith
   _ = 2 * Real.log 2 + 2 * Real.log (L : ℝ) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hLpos.ne'), Real.log_pow,
     show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
   _ ≤ _ := by linarith
lemma zgG0 (L M U D T : ℕ) (s : ℝ)
  (hL : 4 ≤ L) (hM : 0 < M) (hU : 0 < U) (hT : 0 < T)
  (hML : M ≤ L) (hTL : T ≤ L) (hMU : (M : ℝ) * U ≤ (L : ℝ) ^ 2)
  (hs : 1 ≤ s) (hsM : s ^ 2 ≤ M) (hTs : (T : ℝ) * s ≤ L) (hsD : s ≤ D) :
  zL0 M U D T ≤
   160 * zb0 * (Real.log (L : ℝ)) ^ 2 * ((L : ℝ) ^ 2 / s) ∧
  zv0 M U T ≤
   (1 + 108 * zb0) * (Real.log (L : ℝ)) ^ 2 * ((L : ℝ) ^ 2 / s) := by
 have hc3 := zE0.le
 have hlog : 1 ≤ Real.log (L : ℝ) := zbk0 hL
 have hlogU0 : 0 ≤ Real.log (2 * (U : ℝ)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (2 * U)
 have hlogK0 : 0 ≤ Real.log (2 * (((M + M) * U : ℕ) : ℝ)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
   Real.log_natCast_nonneg (2 * ((M + M) * U))
 have hH : 0 ≤ (L : ℝ) ^ 2 / s := by positivity
 obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := zgF0
  (L : ℝ) M U D T s (by exact_mod_cast (show 1 ≤ L by omega))
  (by exact_mod_cast hM) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  (by exact_mod_cast hML) hMU hs hsM hTs hsD
 obtain ⟨_, hj, hlogU, hlogK⟩ := zbw0 L M U T hL hM hU hT hTL hMU
 have hcore :
   (2 / (D : ℝ)) * (M : ℝ) * U +
    2 * (M : ℝ) * Real.sqrt (U : ℝ) + 2 * (U : ℝ) * Real.sqrt (M : ℝ) +
    4 * T * Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ) ≤ 10 * ((L : ℝ) ^ 2 / s) := by
  calc
   _ = 2 * ((M : ℝ) * U / D) + 2 * ((M : ℝ) * Real.sqrt (U : ℝ)) +
     2 * ((U : ℝ) * Real.sqrt (M : ℝ)) +
     4 * ((T : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (U : ℝ)) := by ring
   _ ≤ _ := by linarith
 have hecore : (Real.sqrt (U : ℝ) + 2 * ((T : ℝ) / M)) * Real.sqrt (U : ℝ) ≤
   3 * ((L : ℝ) ^ 2 / s) := by
  rw [add_mul, Real.mul_self_sqrt (Nat.cast_nonneg U)]
  linarith
 constructor
 ·unfold zL0
  calc
   _ ≤ (4 * Real.log (L : ℝ)) * zb0 *
     (10 * ((L : ℝ) ^ 2 / s)) * (4 * Real.log (L : ℝ)) := by gcongr
   _ = _ := by ring
 ·unfold zv0
  calc
   _ = (U : ℝ) + ((Nat.log 2 T + 1 : ℕ) : ℝ) *
     (3 * zb0 *
      ((Real.sqrt (U : ℝ) + 2 * ((T : ℝ) / M)) * Real.sqrt (U : ℝ)) *
       Real.log (2 * (U : ℝ))) := by ring
   _ ≤ ((L : ℝ) ^ 2 / s) + (4 * Real.log (L : ℝ)) *
     (3 * zb0 * (3 * ((L : ℝ) ^ 2 / s)) *
      (3 * Real.log (L : ℝ))) := by gcongr
   _ ≤ _ := by
    have hlogSq : 1 ≤ (Real.log (L : ℝ)) ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hlogSq hH
    nlinarith
noncomputable def zbe0 (C : ℝ) : ℝ :=
 8 * (C + 1 + 268 * zb0)
lemma zgH0 (C : ℝ) (B L M U D T : ℕ) (s : ℝ)
  (hC : 0 ≤ C) (hL : 4 ≤ L) (hM : 0 < M) (hU : 0 < U) (hT : 0 < T)
  (hML : M ≤ L) (hTL : T ≤ L) (hMU : (M : ℝ) * U ≤ (L : ℝ) ^ 2)
  (hs : 1 ≤ s) (hsM : s ^ 2 ≤ M) (hTs : (T : ℝ) * s ≤ L) (hsD : s ≤ D)
  (hDlog : (D : ℝ) ≤ (Real.log (L : ℝ)) ^ B) (hslog : s ≤ (Real.log (L : ℝ)) ^ B) :
  (4 * (1 + Real.log (T : ℝ))) *
   (C * (D : ℝ) * (M : ℝ) * U / (Real.log (L : ℝ)) ^ (2 * B) +
    zL0 M U D T + zv0 M U T) ≤
   zbe0 C * (Real.log (L : ℝ)) ^ 3 * ((L : ℝ) ^ 2 / s) := by
 have hc3 := zE0.le
 have hlog : 1 ≤ Real.log (L : ℝ) := zbk0 hL
 have hlogpos : 0 < Real.log (L : ℝ) := by linarith
 have hspos : 0 < s := by linarith
 have hH : 0 ≤ (L : ℝ) ^ 2 / s := by positivity
 have hpowpos : 0 < (Real.log (L : ℝ)) ^ B := pow_pos hlogpos B
 have hsmall : C * (D : ℝ) * (M : ℝ) * U / (Real.log (L : ℝ)) ^ (2 * B) ≤
   C * ((L : ℝ) ^ 2 / s) := by
  have hden : (Real.log (L : ℝ)) ^ (2 * B) =
    (Real.log (L : ℝ)) ^ B * (Real.log (L : ℝ)) ^ B := by rw [two_mul, pow_add]
  calc
   _ = C * ((D : ℝ) * ((M : ℝ) * U) /
     ((Real.log (L : ℝ)) ^ B * (Real.log (L : ℝ)) ^ B)) := by rw [hden]; ring
   _ ≤ C * (((Real.log (L : ℝ)) ^ B * (L : ℝ) ^ 2) /
     ((Real.log (L : ℝ)) ^ B * (Real.log (L : ℝ)) ^ B)) := by gcongr
   _ = C * ((L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ B) := by field_simp
   _ ≤ _ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg _) hspos hslog) hC
 obtain ⟨hlarge, hcorrection⟩ := zgG0
  L M U D T s hL hM hU hT hML hTL hMU hs hsM hTs hsD
 have hinside : C * (D : ℝ) * (M : ℝ) * U / (Real.log (L : ℝ)) ^ (2 * B) +
   zL0 M U D T + zv0 M U T ≤
   (C + 1 + 268 * zb0) * (Real.log (L : ℝ)) ^ 2 * ((L : ℝ) ^ 2 / s) := by
  have hlogSq : 1 ≤ (Real.log (L : ℝ)) ^ 2 := by nlinarith
  have hCscale : C * ((L : ℝ) ^ 2 / s) ≤
    C * (Real.log (L : ℝ)) ^ 2 * ((L : ℝ) ^ 2 / s) := by
   have h := mul_le_mul_of_nonneg_left hlogSq hC
   have h' := mul_le_mul_of_nonneg_right h hH
   simpa only [mul_one] using h'
  linarith
 have hW := (zbw0 L M U T hL hM hU hT hTL hMU).1
 calc
  _ ≤ (4 * (1 + Real.log (T : ℝ))) *
    ((C + 1 + 268 * zb0) * (Real.log (L : ℝ)) ^ 2 * ((L : ℝ) ^ 2 / s)) :=
   mul_le_mul_of_nonneg_left hinside (by have := Real.log_natCast_nonneg T; positivity)
  _ ≤ (8 * Real.log (L : ℝ)) *
    ((C + 1 + 268 * zb0) * (Real.log (L : ℝ)) ^ 2 * ((L : ℝ) ^ 2 / s)) :=
   mul_le_mul_of_nonneg_right hW (by positivity)
  _ = _ := by unfold zbe0; ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zbx0 (k : ℕ) (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
  ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
   (Real.log (n : ℝ)) ^ k ≤ c * Real.rpow (n : ℝ) r := by
 have hdom := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).comp_tendsto
  tendsto_natCast_atTop_atTop).def hc
 obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
 refine ⟨max 4 N, le_max_left _ _, ?_⟩
 intro n hn
 have hbound := hN n ((le_max_right 4 N).trans hn)
 simp only [Function.comp_apply, Real.norm_eq_abs] at hbound
 rw [abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _),
  abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hbound
 have hbound' : (Real.log (n : ℝ)) ^ k ≤ c * (n : ℝ) ^ r := by
  simpa only [Real.rpow_natCast] using hbound
 exact hbound'
lemma zby0 {L : ℕ} (hL : 16 ≤ L) :
  2 ≤ Real.log (L : ℝ) := by
 have hlogFour : 1 ≤ Real.log (4 : ℝ) := zbk0 (by norm_num : 4 ≤ 4)
 have hlogSixteen : 2 ≤ Real.log (16 : ℝ) := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith
 exact hlogSixteen.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hL))
lemma zgI0 (b : ℕ) (η θ : ℝ)
  (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
  ∃ L₀ : ℕ, 16 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
   let s := (Real.log (L : ℝ)) ^ b
   let D := ⌊(Real.log (L : ℝ)) ^ (b + 1)⌋₊
   let T := modulusCutoff θ L
   1 ≤ s ∧ 0 < D ∧ D ≤ T ∧ T < L ∧
   (T : ℝ) * s ≤ L ∧ s ≤ D ∧
   (D : ℝ) ≤ (Real.log (L : ℝ)) ^ (b + 1) ∧
   s ≤ (Real.log (L : ℝ)) ^ (b + 1) ∧
   ∀ M : ℕ, Real.rpow (L : ℝ) η / 2 ≤ M → s ^ 2 ≤ M := by
 obtain ⟨N₁, _, hg₁⟩ := zbx0 (2 * b) η (1 / 2) hη (by norm_num)
 obtain ⟨N₂, _, hg₂⟩ := zbx0 (b + 1) θ 1 hθ (by norm_num)
 obtain ⟨N₃, _, hg₃⟩ := zbx0 b (1 - θ) 1 (by linarith) (by norm_num)
 refine ⟨max 16 (max N₁ (max N₂ N₃)), le_max_left _ _, ?_⟩
 intro L hL
 have hL16 : 16 ≤ L := (le_max_left _ _).trans hL
 have hN₁ : N₁ ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL
 have hN₂ : N₂ ≤ L := by omega
 have hN₃ : N₃ ≤ L := by omega
 have hlogTwo := zby0 hL16
 have hlogOne : 1 ≤ Real.log (L : ℝ) := by linarith
 have hlogpos : 0 < Real.log (L : ℝ) := by linarith
 have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
 have hLone : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
 let s := (Real.log (L : ℝ)) ^ b
 let D := ⌊(Real.log (L : ℝ)) ^ (b + 1)⌋₊
 let T := modulusCutoff θ L
 have hs : 1 ≤ s := one_le_pow₀ hlogOne
 have hs0 : 0 ≤ s := by linarith
 have hpow : (Real.log (L : ℝ)) ^ (b + 1) = s * Real.log (L : ℝ) := pow_succ _ _
 have hsD : s ≤ D := by
  have hfloor := Nat.lt_floor_add_one ((Real.log (L : ℝ)) ^ (b + 1))
  change (Real.log (L : ℝ)) ^ (b + 1) < (D : ℝ) + 1 at hfloor
  rw [hpow] at hfloor
  nlinarith
 have hD : 0 < D := by
  have hDreal : (1 : ℝ) ≤ D := hs.trans hsD
  exact_mod_cast hDreal
 have hDupper : (D : ℝ) ≤ (Real.log (L : ℝ)) ^ (b + 1) :=
  Nat.floor_le (pow_nonneg hlogpos.le _)
 have hDT : D ≤ T := by
  apply Nat.floor_mono
  simpa only [one_mul] using hg₂ L hN₂
 have hTupper : (T : ℝ) ≤ Real.rpow (L : ℝ) θ :=
  Nat.floor_le (Real.rpow_nonneg hLpos.le _)
 have hTL : T < L := by
  have hlt : (T : ℝ) < L := by
   calc
    _ ≤ Real.rpow (L : ℝ) θ := hTupper
    _ < Real.rpow (L : ℝ) 1 := Real.rpow_lt_rpow_of_exponent_lt hLone hθ1
    _ = L := Real.rpow_one _
  exact_mod_cast hlt
 have hsupper : s ≤ Real.rpow (L : ℝ) (1 - θ) := by
  simpa only [one_mul] using hg₃ L hN₃
 have hTs : (T : ℝ) * s ≤ L := by
  calc
   _ ≤ Real.rpow (L : ℝ) θ * Real.rpow (L : ℝ) (1 - θ) :=
    mul_le_mul hTupper hsupper hs0 (Real.rpow_nonneg hLpos.le _)
   _ = Real.rpow (L : ℝ) (θ + (1 - θ)) := (Real.rpow_add hLpos θ (1 - θ)).symm
   _ = L := by rw [show θ + (1 - θ) = 1 by ring]; exact Real.rpow_one _
 refine ⟨hs, hD, hDT, hTL, hTs, hsD, hDupper, hsD.trans hDupper, ?_⟩
 intro M hM
 have h := hg₁ L hN₁
 have hsquare : s ^ 2 = (Real.log (L : ℝ)) ^ (2 * b) := by
  dsimp only [s]
  rw [← pow_mul, Nat.mul_comm b 2]
 rw [hsquare]
 linarith
lemma zgJ0 (N M : ℕ) (hM : 0 < M) (hMN : M ≤ N) :
  N ≤ (M + M) * (N / M) := by
 have hq : 1 ≤ N / M := (Nat.le_div_iff_mul_le hM).mpr (by simpa using hMN)
 have hMq := Nat.mul_le_mul_left M hq
 have hrem := Nat.mod_lt N hM
 have hdiv := Nat.mod_add_div N M
 nlinarith
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zgK0 (a : ℕ) (η θ : ℝ)
  (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L → ∀ M : ℕ, Real.rpow (L : ℝ) η / 2 ≤ M → M ≤ L →
   ∀ X : ℕ → ℕ,
    (∀ q, 0 < q → q ≤ modulusCutoff θ L → X q ∈ Finset.Icc 1 (L ^ 2)) →
   ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
    P ⊆ Finset.Ioc M (M + M) →
   ∀ r : ℕ → ℕ, (∀ q, 0 < q → q ≤ modulusCutoff θ L → (r q).Coprime q) →
   let Q := (Finset.Ioc L (L ^ 2 / M)).filter Nat.Prime
   (∑ q ∈ Finset.Ioc 0 (modulusCutoff θ L),
    |(zf0 (zk0 P Q (X q)) q (r q) : ℝ) -
     ((zk0 P Q (X q)).card : ℝ) / q.totient|) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1) := by
 let b := a + 4
 let B := b + 1
 obtain ⟨C, hC, N₁, hN₁, hfinite⟩ := zgA0
  ((2 * B : ℕ) : ℝ) (B : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 obtain ⟨N₂, hN₂, hparameters⟩ := zgI0 b η θ hη hθ hθ1
 refine ⟨zbe0 C, ?_, max N₁ N₂, hN₂.trans (le_max_right _ _), ?_⟩
 ·unfold zbe0
  have hc3 := zE0.le
  positivity
 intro L hL M hMlower hML X hX P hP hPL hPinterval r hr
 have hLN₁ : N₁ ≤ L := (le_max_left _ _).trans hL
 have hLN₂ : N₂ ≤ L := (le_max_right _ _).trans hL
 have hL16 : 16 ≤ L := hN₂.trans hLN₂
 have hL4 : 4 ≤ L := by omega
 have hlogpos : 0 < Real.log (L : ℝ) := by
  have := zby0 hL16
  linarith
 let s := (Real.log (L : ℝ)) ^ b
 let D := ⌊(Real.log (L : ℝ)) ^ B⌋₊
 let T := modulusCutoff θ L
 let U := L ^ 2 / M
 obtain ⟨hs, hD, hDT, hTL, hTs, hsD, hDlog, hslog, hMsaving⟩ := hparameters L hLN₂
 have hsM : s ^ 2 ≤ M := hMsaving M hMlower
 have hM : 0 < M := by
  have hMone : (1 : ℝ) ≤ M := by nlinarith
  exact_mod_cast hMone
 have hLU : L ≤ U := by
  apply (Nat.le_div_iff_mul_le hM).mpr
  simpa only [pow_two] using Nat.mul_le_mul_left L hML
 have hU : 0 < U := by omega
 have hT : 0 < T := hD.trans_le hDT
 have hMU : (M : ℝ) * U ≤ (L : ℝ) ^ 2 := by
  have hprod : M * U ≤ L ^ 2 := by
   simpa only [U, mul_comm] using Nat.div_mul_le_self (L ^ 2) M
  exact_mod_cast hprod
 have hMN : M ≤ L ^ 2 := hML.trans (by nlinarith)
 have hcap : L ^ 2 ≤ (M + M) * U := zgJ0 (L ^ 2) M hM hMN
 have hXcap (q : ℕ) (hq : 0 < q) (hqT : q ≤ T) :
   X q ∈ Finset.Icc 1 ((M + M) * U) :=
  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hX q hq hqT)).1,
   (Finset.mem_Icc.mp (hX q hq hqT)).2.trans hcap⟩
 have hDlogReal : (D : ℝ) ≤ Real.rpow (Real.log (L : ℝ)) (B : ℝ) := by
  simpa only [Real.rpow_eq_pow, Real.rpow_natCast] using hDlog
 have hbound := hfinite L U M D T hLN₁ hLU hM hD hDT hTL hDlogReal X hXcap
  P hP hPL hPinterval r hr
 calc
  _ ≤ (4 * (1 + Real.log (T : ℝ))) *
    (C * (D : ℝ) * (M : ℝ) * U / (Real.log (L : ℝ)) ^ (2 * B) +
     zL0 M U D T + zv0 M U T) := by
   simpa only [Real.rpow_eq_pow, Real.rpow_natCast] using hbound
  _ ≤ zbe0 C * (Real.log (L : ℝ)) ^ 3 * ((L : ℝ) ^ 2 / s) :=
   zgH0 C B L M U D T s hC hL4 hM hU hT
    hML hTL.le hMU hs hsM hTs hsD hDlog hslog
  _ = _ := by
   dsimp only [s, b]
   rw [show a + 4 = (a + 1) + 3 by omega, pow_add]
   field_simp
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma exists_semiprimesAtScale_logSaving (a : ℕ) (η θ : ℝ)
  (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L →
   ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
    (∀ p ∈ P, Real.rpow (L : ℝ) η < p) →
   ∀ X : ℕ → ℕ,
    (∀ q, 0 < q → q ≤ modulusCutoff θ L → X q ∈ Finset.Icc 1 (L ^ 2)) →
   ∀ r : ℕ → ℕ, (∀ q, 0 < q → q ≤ modulusCutoff θ L → (r q).Coprime q) →
   (∑ q ∈ Finset.Ioc 0 (modulusCutoff θ L),
    |(zf0 (zM0 P L (X q)) q (r q) : ℝ) -
     ((zM0 P L (X q)).card : ℝ) / q.totient|) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 classical
 obtain ⟨C, hC, L₀, hL₀, hblock⟩ :=
  zgK0 a η θ hη hθ hθ1
 refine ⟨4 * C, by positivity, L₀, hL₀, ?_⟩
 intro L hL P hP hPL hPlower X hX r hr
 have hL16 : 16 ≤ L := hL₀.trans hL
 have hL4 : 4 ≤ L := by omega
 have hLpos : 0 < L := by omega
 have hlogpos : 0 < Real.log (L : ℝ) := by
  have := zby0 hL16
  linarith
 have hblockBound (α : ℕ) (hα : α ∈ zl0 L) :
   (∑ q ∈ Finset.Ioc 0 (modulusCutoff θ L),
    |(zf0 (zw0 P L (X q) α) q (r q) : ℝ) -
     ((zw0 P L (X q) α).card : ℝ) / q.totient|) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1) := by
  let Pα := P.filter (fun p => p ∈ dyadicBlock α)
  by_cases hnonempty : Pα.Nonempty
  ·obtain ⟨p, hp⟩ := hnonempty
   have hpP := (Finset.mem_filter.mp hp).1
   have hpblock := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).2
   have hαlog : α ≤ Nat.log 2 L := by
    simpa only [zl0, Finset.mem_range, Nat.lt_succ_iff] using hα
   have hML : 2 ^ α ≤ L :=
    (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hαlog).trans
     (Nat.pow_log_le_self 2 hLpos.ne')
   have hMlower : Real.rpow (L : ℝ) η / 2 ≤ (2 ^ α : ℕ) := by
    have hpupper : (p : ℝ) ≤ 2 * ((2 ^ α : ℕ) : ℝ) := by
     exact_mod_cast (by simpa only [pow_succ, mul_comm] using hpblock.2 : p ≤ 2 * 2 ^ α)
    have hplower := hPlower p hpP
    linarith
   have hPα : ∀ p ∈ Pα, p.Prime := fun p hp => hP p (Finset.mem_filter.mp hp).1
   have hPαL : ∀ p ∈ Pα, p ≤ L := fun p hp => hPL p (Finset.mem_filter.mp hp).1
   have hPαinterval : Pα ⊆ Finset.Ioc (2 ^ α) (2 ^ α + 2 ^ α) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simpa only [dyadicBlock, pow_succ, mul_two] using hp'
   exact hblock L hL (2 ^ α) hMlower hML X hX Pα hPα hPαL hPαinterval r hr
  ·have hempty : Pα = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
   have hblockEmpty (q : ℕ) : zw0 P L (X q) α = ∅ := by
    change zk0 Pα _ _ = ∅
    simp only [hempty, zk0, Finset.empty_product, Finset.filter_empty,
     Finset.image_empty]
   simp only [hblockEmpty, zf0, Finset.filter_empty, Finset.card_empty,
    Nat.cast_zero, zero_div, sub_self, abs_zero, Finset.sum_const_zero]
   positivity
 have hcount : ((zl0 L).card : ℝ) ≤ 4 * Real.log (L : ℝ) := by
  have h := (zbw0 L 1 1 L hL4 (by norm_num) (by norm_num)
   hLpos le_rfl (by norm_num; nlinarith)).2.1
  simpa only [zl0, Finset.card_range] using h
 calc
  _ ≤ ∑ q ∈ Finset.Ioc 0 (modulusCutoff θ L), ∑ α ∈ zl0 L,
    |(zf0 (zw0 P L (X q) α) q (r q) : ℝ) -
     ((zw0 P L (X q) α).card : ℝ) / q.totient| := by
   apply Finset.sum_le_sum
   intro q hq
   have hq' := Finset.mem_Ioc.mp hq
   rw [zgE0 P L (X q) q (r q) hP hPL
    (Finset.mem_Icc.mp (hX q hq'.1 hq'.2)).2]
   exact Finset.abs_sum_le_sum_abs _ _
  _ = ∑ α ∈ zl0 L, ∑ q ∈ Finset.Ioc 0 (modulusCutoff θ L),
    |(zf0 (zw0 P L (X q) α) q (r q) : ℝ) -
     ((zw0 P L (X q) α).card : ℝ) / q.totient| := Finset.sum_comm
  _ ≤ ∑ α ∈ zl0 L, C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1) :=
   Finset.sum_le_sum (fun α hα => hblockBound α hα)
  _ = ((zl0 L).card : ℝ) *
    (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1)) := by simp
  _ ≤ (4 * Real.log (L : ℝ)) *
    (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1)) :=
   mul_le_mul_of_nonneg_right hcount (by positivity)
  _ = _ := by
   rw [pow_succ]
   field_simp
   rw [pow_succ]
   ring
end Erdos964
end

end

theorem OMA.solution : OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H3_R1.H2
  intro h0
  haveI : K_BV := ⟨h0⟩
  first
  | exact Erdos964.exists_semiprimesAtScale_logSaving
  | (intros; apply Erdos964.exists_semiprimesAtScale_logSaving <;> assumption)
