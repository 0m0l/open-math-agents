import OMAStatements.S_oeis_a172120
open OMA.S_oeis_a172120

private lemma scan_mem (k a : ℕ) :
    a ∈ (Finset.Icc 1 ((k - 1) / 2)).filter
        (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) ↔ Admissible k a := by
  simp only [Finset.mem_filter, Finset.mem_Icc, Admissible]
  omega

private lemma kernel_large {k a : ℕ} (h : Admissible k a) :
    1 < kernel k a := by
  obtain ⟨ha, hab, _⟩ := h
  have hk : 1 < k := by omega
  have hb : 0 < k - a := by omega
  have hn : 1 < a * (k - a) * k := by
    calc
      1 < k := hk
      _ = 1 * k := by simp
      _ ≤ a * (k - a) * k := Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show a * (k - a) * k ≠ 1 by omega)
  have hm : p ∈ (a * (k - a) * k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  apply lt_of_lt_of_le hp.one_lt
  unfold kernel
  exact Finset.single_le_prod' (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_lt.le) hm

private lemma quality_ord {k a x : ℕ} (ha : Admissible k a) (hx : Admissible k x) :
    quality k x ≤ quality k a ↔ kernel k a ≤ kernel k x := by
  have hk : 1 < k := by
    obtain ⟨h₁, h₂, _⟩ := ha
    omega
  have hc : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have hla : 0 < Real.log (kernel k a : ℝ) := Real.log_pos (by exact_mod_cast kernel_large ha)
  have hlx : 0 < Real.log (kernel k x : ℝ) := Real.log_pos (by exact_mod_cast kernel_large hx)
  unfold quality
  rw [div_le_div_iff₀ hlx hla, mul_le_mul_iff_right₀ hc]
  rw [Real.log_le_log_iff (by exact_mod_cast (lt_trans Nat.zero_lt_one (kernel_large ha)))
      (by exact_mod_cast (lt_trans Nat.zero_lt_one (kernel_large hx)))]
  norm_cast

private lemma image_min {s : Finset ℕ} {f : ℕ → ℕ} {a : ℕ} (ha : a ∈ s) :
    (f a : WithTop ℕ) = (s.image f).min ↔ ∀ x ∈ s, f a ≤ f x := by
  constructor
  · intro h x hx
    have hh := Finset.min_le (Finset.mem_image_of_mem f hx)
    rw [← h] at hh
    exact WithTop.coe_le_coe.mp hh
  · intro h
    apply le_antisymm
    · apply Finset.le_min
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact WithTop.coe_le_coe.mpr (h x hx)
    · exact Finset.min_le (Finset.mem_image_of_mem f ha)

theorem OMA.solution : type_of% @OMA.S_oeis_a172120.main := by
  intro B k
  unfold termsThrough
  rw [List.mem_filter]
  simp only [List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
  let s := (Finset.Icc 1 ((k - 1) / 2)).filter
    (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1)
  let t := s.filter (fun a => (kernel k a : WithTop ℕ) = (s.image (kernel k)).min)
  change (k ≤ B ∧ 2 ≤ t.card) ↔ _
  refine and_congr_right (fun _ => ?_)
  have ht (a : ℕ) : a ∈ t ↔ Admissible k a ∧
      ∀ x : ℕ, Admissible k x → quality k x ≤ quality k a := by
    change (a ∈ s.filter _) ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hm⟩
      have ha' := (scan_mem k a).mp ha
      refine ⟨ha', fun x hx => (quality_ord ha' hx).mpr ?_⟩
      exact (image_min ha).mp hm x ((scan_mem k x).mpr hx)
    · rintro ⟨ha, hq⟩
      have hs := (scan_mem k a).mpr ha
      refine ⟨hs, (image_min hs).mpr ?_⟩
      exact fun x hx => (quality_ord ha ((scan_mem k x).mp hx)).mp (hq x ((scan_mem k x).mp hx))
  change (1 < t.card) ↔ _
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨ha', hqa⟩ := (ht a).mp ha
    obtain ⟨hb', hqb⟩ := (ht b).mp hb
    exact ⟨a, b, hab, ha', hb', fun x hx => ⟨hqa x hx, hqb x hx⟩⟩
  · rintro ⟨a, b, hab, ha, hb, hq⟩
    exact ⟨a, (ht a).mpr ⟨ha, fun x hx => (hq x hx).1⟩,
      b, (ht b).mpr ⟨hb, fun x hx => (hq x hx).2⟩, hab⟩
