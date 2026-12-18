import OMAReductions.R_CramerConjecture_cramer_conjecture_R3

/-!
# A grid sieve and a factorial moment of nearby prime products

Use width 1024 k². A grid of mesh 24 k² supplies an inner interval of
length 1000 k² in every window. The first estimate puts the reference
level at least 184 k using just these grid intervals.

For the other estimate, anchor a cluster at its least product a. Each
later product in the window has a different smaller prime factor, since
two multiples of any allowed factor are farther apart than the width.
Thus more than 176 k products would contribute at least choose(176 k,48 k)
to a single global count of sets of smaller primes with nearby partners.
The resulting 8 k margin absorbs both the block length and rounding.
Both counting estimates remain open.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_R3_H2_R1

open Finset Filter

private lemma width_bound {k : ℕ} (hk : 8 ≤ k) : 1024*k^2 ≤ 2^(2*k+2) := by
  have h : 16*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  calc
    1024*k^2 = (16*k)^2 * 4 := by ring
    _ ≤ (2^k)^2 * 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = 2^(2*k+2) := by rw [pow_add, ← pow_mul, mul_comm k 2]; rfl

/-- Project all products in a short interval onto their smaller factors. -/
private lemma project (P : Finset ℕ) (a w : ℕ) (hw : ∀ p ∈ P, w < p)
    (S : Finset ℕ) (hs : ∀ z ∈ S, z ∈ (P ×ˢ P).image (fun t => t.1*t.2) ∧
      a < z ∧ z ≤ a+w) :
    S.card ≤ (P.filter fun p => ∃ q ∈ P, p ≤ q ∧ a < p*q ∧ p*q ≤ a+w).card := by
  have rep : ∀ z ∈ S, ∃ p ∈ P, ∃ q ∈ P, p ≤ q ∧ z = p*q := by
    intro z hz
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp (hs z hz).1
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    rcases le_total u v with h | h
    · exact ⟨u, hu, v, hv, h, rfl⟩
    · exact ⟨v, hv, u, hu, h, mul_comm u v⟩
  choose! f hf g hg hfg he using rep
  refine card_le_card_of_injOn f ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨hf z hz, g z, hg z hz, hfg z hz, by
      rw [← he z hz]
      exact (hs z hz).2⟩
  · intro u hu v hv huv
    have du : f u ∣ u := ⟨g u, he u hu⟩
    have dv : f u ∣ v := huv.symm ▸ (show f v ∣ v from ⟨g v, he v hv⟩)
    have h := hw _ (hf u hu)
    obtain ⟨_, hu₁, hu₂⟩ := hs u hu
    obtain ⟨_, hv₁, hv₂⟩ := hs v hv
    rcases lt_trichotomy u v with hlt | heq | hgt
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub dv du)
      omega
    · exact heq
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (Nat.dvd_sub du dv)
      omega

private lemma cluster_bound (P : Finset ℕ) (L U x w t r : ℕ)
    (hw : ∀ p ∈ P, w < p) (hx : x ∈ Icc L U)
    (hm : let Q := (P ×ˢ P).image fun s => s.1*s.2
          let A := Q.filter fun a => L < a ∧ a ≤ U+w
          (∑ a ∈ A, ((P.filter fun p => ∃ q ∈ P, p ≤ q ∧ a < p*q ∧
            p*q ≤ a+w).card).choose r) < t.choose r) :
    ((Ioc x (x+w)).filter fun z => z ∈ (P ×ˢ P).image (fun s => s.1*s.2)).card ≤ t := by
  let Q := (P ×ˢ P).image fun s => s.1*s.2
  let A := Q.filter fun a => L < a ∧ a ≤ U+w
  let S := (Ioc x (x+w)).filter fun z => z ∈ Q
  let C := fun a => (P.filter fun p => ∃ q ∈ P, p ≤ q ∧ a < p*q ∧ p*q ≤ a+w).card
  change (∑ a ∈ A, (C a).choose r) < t.choose r at hm
  change S.card ≤ t
  by_contra! h
  have hne : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hne
  have ha : a ∈ S := S.min'_mem hne
  obtain ⟨hax, haq⟩ := mem_filter.mp ha
  obtain ⟨hxa, haxw⟩ := mem_Ioc.mp hax
  obtain ⟨hl, hu⟩ := mem_Icc.mp hx
  have haA : a ∈ A := mem_filter.mpr ⟨haq, by omega, by omega⟩
  have hc : (S.erase a).card ≤ C a := by
    apply project P a w hw
    intro z hz
    obtain ⟨hne', hz'⟩ := mem_erase.mp hz
    have haz : a ≤ z := S.min'_le z hz'
    obtain ⟨hzx, hzq⟩ := mem_filter.mp hz'
    have := (mem_Ioc.mp hzx).2
    exact ⟨hzq, by omega, by omega⟩
  rw [card_erase_of_mem ha] at hc
  exact hm.not_ge ((Nat.choose_le_choose r (show t ≤ C a by omega)).trans
    (single_le_sum (f := fun b => (C b).choose r) (fun _ _ => Nat.zero_le _) haA))

private lemma grid_bound (k x : ℕ) (hk : 8 ≤ k) (hx : x ∈ Icc (2^(5*k)) (2^(5*k+6)))
    (h : ∀ y : ℕ, 24*k^2 ∣ y → 2^(5*k) ≤ y → y ≤ 2^(5*k+6) + 24*k^2 →
      184*k * (7*k) ≤
        ((Ioc y (y + 1000*k^2)).filter fun z => z.Coprime k.factorial).card * (2 * Nat.log 2 k)) :
    184*k ≤ (∑ z ∈ Ioc x (x+1024*k^2),
      if z.Coprime k.factorial then 2 * Nat.log 2 k else 0) / (7*k) := by
  let d := 24*k^2
  let y := (x/d+1)*d
  have hd : 0 < d := by unfold d; positivity
  have hy : x ≤ y ∧ y ≤ x + 24*k^2 := by
    unfold y
    rw [Nat.add_mul, one_mul]
    exact ⟨(Nat.lt_div_mul_add hd).le, Nat.add_le_add_right (Nat.div_mul_le_self x d) d⟩
  obtain ⟨hl, hu⟩ := mem_Icc.mp hx
  have hs : (Ioc y (y + 1000*k^2)).filter (fun z => z.Coprime k.factorial) ⊆
      (Ioc x (x + 1024*k^2)).filter (fun z => z.Coprime k.factorial) := by
    intro z hz
    obtain ⟨hz', hc⟩ := mem_filter.mp hz
    obtain ⟨hz₁, hz₂⟩ := mem_Ioc.mp hz'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hc⟩
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr
    ((h y (dvd_mul_left d _) (by omega) (by omega)).trans
      (Nat.mul_le_mul_right _ (card_le_card hs)))

private lemma block_bound (k : ℕ) (hk : 8 ≤ k) (E : ℕ → ℕ)
    (h : ∀ x ∈ Icc (2^(5*k)) (2^(5*k+6)), E x ≤ 1024*k^2 - 8*k) :
    (∑ x ∈ Icc (2^(5*k)) (2^(5*k+6)), (2 : ℕ) ^ E x) < 2^(1024*k^2) := by
  have hkk : k ≤ k^2 := by nlinarith
  calc
    _ ≤ ∑ _x ∈ Icc (2^(5*k)) (2^(5*k+6)), (2 : ℕ) ^ (1024*k^2 - 8*k) :=
      sum_le_sum fun x hx => Nat.pow_le_pow_right (by decide) (h x hx)
    _ ≤ 2^(5*k+6) * 2^(1024*k^2 - 8*k) := by
      rw [sum_const, smul_eq_mul, Nat.card_Icc]
      have : 0 < (2 : ℕ)^(5*k) := by positivity
      exact Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left this _))
    _ < _ := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- A lower sieve estimate at grid points only. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ y : ℕ, 24*k^2 ∣ y → 2^(5*k) ≤ y → y ≤ 2^(5*k+6) + 24*k^2 →
    184*k * (7*k) ≤
      ((Ioc y (y + 1000*k^2)).filter fun z => z.Coprime k.factorial).card * (2 * Nat.log 2 k)

/-- Count sets of smaller primes for which each corresponding cofactor
interval contains a prime. The anchor is counted once even for a square. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let P := (Ioc (2^(2*k+2)) (2^(3*k+4))).filter Nat.Prime
    let Q := (P ×ˢ P).image fun t => t.1 * t.2
    let A := Q.filter fun a => 2^(5*k) < a ∧ a ≤ 2^(5*k+6) + 1024*k^2
    (∑ a ∈ A, ((P.filter fun p => ∃ q ∈ P, p ≤ q ∧ a < p*q ∧
      p*q ≤ a + 1024*k^2).card).choose (48*k)) < (176*k).choose (48*k)

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_R3.H2 := by
  intro h1 h2
  refine ⟨1024, by decide, ?_⟩
  unfold H1 at h1
  unfold H2 at h2
  filter_upwards [h1, h2, eventually_ge_atTop 8] with k hgrid hm hk
  let P := (Ioc (2^(2*k+2)) (2^(3*k+4))).filter Nat.Prime
  let Q := (P ×ˢ P).image fun s => s.1*s.2
  have hw : ∀ p ∈ P, 1024*k^2 < p := fun p hp =>
    (width_bound hk).trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  apply block_bound k hk
  intro x hx
  have hc := cluster_bound P (2^(5*k)) (2^(5*k+6)) x (1024*k^2) (176*k) (48*k) hw hx hm
  have hb : (∑ z ∈ Ioc x (x+1024*k^2), if z ∈ Q then 7*k else 0) / (7*k) ≤ 176*k := by
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_div_cancel _ (by omega)]
    exact hc
  have hf := grid_bound k x hk hx hgrid
  change 1024*k^2 + (∑ z ∈ Ioc x (x+1024*k^2), if z ∈ Q then 7*k else 0) / (7*k) -
    (∑ z ∈ Ioc x (x+1024*k^2), if z.Coprime k.factorial then 2 * Nat.log 2 k else 0) /
      (7*k) ≤ 1024*k^2 - 8*k
  omega

end OMA.R_CramerConjecture_cramer_conjecture_R3_H2_R1
