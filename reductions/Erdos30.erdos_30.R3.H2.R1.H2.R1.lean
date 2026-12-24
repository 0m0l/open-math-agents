import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1

-- Reduction Erdos30.erdos_30.R3.H2.R1.H2.R1 of step Erdos30.erdos_30.R3.H2.R1.H2
-- Credit: @Lexovian

/-!
# Modular Sidon packing via Bose's finite-field construction and Baker–Harman–Pintz prime gaps

The target step `OMA.R_Erdos30_erdos_30_R3_H2_R1.H2` asks whether for every `ε > 0`, eventually
every `m` admits a modulus `M ∈ [1, m^2]` and a modular Sidon set `S ⊆ ZMod M` with
`m - m^ε ≤ |S|`.

Inside this reduction we prove unconditionally:
1. The regime `1 ≤ ε` trivially (via `M = 1`, `S = ∅`).
2. **Modular Bose theorem**: for every prime `p`, there exists a Sidon subset
   `S ⊆ ZMod (p^2 - 1)` of cardinality `p` (constructed from the discrete logarithms of
   `{g + c : c ∈ F_p}` in `GaloisField p 2`).
3. The complete transfer from prime gaps `p ∈ [m - m^ε, m]` on `21/40 < ε < 1` to modular Sidon
   packings with modulus `M = p^2 - 1 ≤ m^2`.

This splits `Erdos30.erdos_30.R3.H2.R1.H2` cleanly into:
- `H1`: Published Baker–Harman–Pintz (2001) prime gaps on `21/40 < ε < 1`.
- `H2`: Sub-BHP modular Sidon packing core on `0 < ε ≤ 21/40`.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1

/-- Baker–Harman–Pintz prime-gap band (`21/40 < ε < 1`): eventually every `m` admits a prime
`p ∈ [m - m^ε, m]`. -/
def H1 : Prop :=
  ∀ ε : ℝ, (21 : ℝ) / 40 < ε → ε < 1 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ ε ≤ (p : ℝ)

/-- Sub-BHP modular Sidon packing core (`0 < ε ≤ 21/40`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ M : ℕ, 0 < M ∧ M ≤ m ^ 2 ∧
      ∃ S : Finset (ZMod M), IsSidon (S : Set (ZMod M)) ∧
        (m : ℝ) - (m : ℝ) ^ ε ≤ (S.card : ℝ)

section Proof

/-- Modular Bose theorem: for every prime `p`, there exists a Sidon set `S ⊆ ZMod (p^2 - 1)`
of cardinality `p`. -/
theorem bose_mod_sidon {p : ℕ} (hp : p.Prime) :
    ∃ S : Finset (ZMod (p ^ 2 - 1)), IsSidon (S : Set (ZMod (p ^ 2 - 1))) ∧ S.card = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p 2
  let : Fintype L := Fintype.ofFinite (GaloisField p 2)
  have hcardL : Nat.card L = p ^ 2 := by
    rw [GaloisField.card p 2 (by omega)]
  have hp2 : 2 ≤ p := hp.two_le
  have hcardU : Nat.card Lˣ = p ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardL]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hg_pow_ne : (g : L) ^ p ≠ (g : L) := by
    intro heq
    have h1 : g ^ (p - 1) = 1 := by
      apply Units.ext
      have hmul : (g : L) ^ (p - 1) * (g : L) = 1 * (g : L) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), heq, one_mul]
      exact mul_right_cancel₀ g.ne_zero (by simpa using hmul)
    have hdvd : orderOf g ∣ p - 1 := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf g ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [hord] at hle
    have hp_sq : 1 ≤ p ^ 2 := by nlinarith
    have hle' : p ^ 2 ≤ p := by omega
    nlinarith
  have hadd_pow : ∀ x y : L, (x + y) ^ p = x ^ p + y ^ p := by
    intro x y
    exact add_pow_char (x : GaloisField p 2) (y : GaloisField p 2) p
  let F : Finset L := insert 0 ((Finset.range (p - 1)).image fun k ↦ (((g ^ (p + 1)) ^ k : Lˣ) : L))
  have hF_fix : ∀ c ∈ F, c ^ p = c := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_image] at hc
    rcases hc with rfl | ⟨k, _, rfl⟩
    · exact zero_pow (by omega)
    · have hbase : (g ^ (p + 1)) ^ p = g ^ (p + 1) := by
        rw [← pow_mul]
        have hexp : (p + 1) * p = (p ^ 2 - 1) + (p + 1) := by
          zify [show 1 ≤ p ^ 2 by nlinarith]
          ring
        rw [hexp, pow_add, ← hord, pow_orderOf_eq_one, one_mul]
      have hpow : ((g ^ (p + 1)) ^ k) ^ p = (g ^ (p + 1)) ^ k := by
        rw [← pow_mul, mul_comm k p, pow_mul, hbase]
      exact_mod_cast congrArg Units.val hpow
  have hF_card : F.card = p := by
    have h0 : (0 : L) ∉ (Finset.range (p - 1)).image fun k ↦ (((g ^ (p + 1)) ^ k : Lˣ) : L) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro k _ hk
      exact Units.ne_zero _ hk
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn]
    · rw [Finset.card_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this hk₂ hk₁ heq.symm (by omega)).symm
      have hu : (g ^ (p + 1)) ^ k₁ = (g ^ (p + 1)) ^ k₂ := Units.ext heq
      have h1 : g ^ ((p + 1) * (k₂ - k₁)) = 1 := by
        rw [pow_mul]
        have hmul : (g ^ (p + 1)) ^ k₁ * (g ^ (p + 1)) ^ (k₂ - k₁) = (g ^ (p + 1)) ^ k₁ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hu]
        exact mul_left_cancel hmul
      have hdvd : p ^ 2 - 1 ∣ (p + 1) * (k₂ - k₁) := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
      have hfac : p ^ 2 - 1 = (p + 1) * (p - 1) := by
        zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
      rw [hfac] at hdvd
      have hdvd' : p - 1 ∣ k₂ - k₁ := (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd
      have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
  have hne_zero : ∀ c ∈ F, (g : L) + c ≠ 0 := by
    intro c hc hzero
    have h1 : ((g : L) + c) ^ p = 0 := by rw [hzero, zero_pow (by omega)]
    rw [hadd_pow, hF_fix c hc] at h1
    apply hg_pow_ne
    linear_combination h1 - hzero
  have hex_log : ∀ c ∈ F, ∃ a : ℕ, (g : L) ^ a = (g : L) + c := by
    intro c hc
    let u : Lˣ := Units.mk0 ((g : L) + c) (hne_zero c hc)
    obtain ⟨m, hm⟩ := hg u
    have hpos : 0 < orderOf g := by
      rw [hord]; have : 4 ≤ p ^ 2 := by nlinarith
      omega
    refine ⟨(m % (orderOf g : ℤ)).toNat, ?_⟩
    have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hpos.ne')
    have hgk : g ^ (m % (orderOf g : ℤ)).toNat = u := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]; exact hm
    simpa [u] using congrArg Units.val hgk
  let f : L → ℕ := fun c ↦ if hc : c ∈ F then Classical.choose (hex_log c hc) else 0
  have hf_pow : ∀ c ∈ F, (g : L) ^ f c = (g : L) + c := by
    intro c hc; simp only [f, dif_pos hc]; exact Classical.choose_spec (hex_log c hc)
  have hpow_zmod : ∀ a b : ℕ,
      (a : ZMod (p ^ 2 - 1)) = (b : ZMod (p ^ 2 - 1)) → (g : L) ^ a = (g : L) ^ b := by
    intro a b hab
    rw [ZMod.natCast_eq_natCast_iff] at hab
    have hu : g ^ a = g ^ b := by
      rw [pow_eq_pow_iff_modEq, hord]; exact hab
    exact_mod_cast congrArg Units.val hu
  let φ : L → ZMod (p ^ 2 - 1) := fun c ↦ (f c : ZMod (p ^ 2 - 1))
  let S : Finset (ZMod (p ^ 2 - 1)) := F.image φ
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injOn, hF_card]
    intro c₁ hc₁ c₂ hc₂ heq
    have hp1 := hf_pow c₁ hc₁
    have hp2 := hf_pow c₂ hc₂
    have hge := hpow_zmod (f c₁) (f c₂) heq
    exact add_left_cancel (hp1.symm.trans (hge.trans hp2))
  have hS_sidon : IsSidon (S : Set (ZMod (p ^ 2 - 1))) := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
    simp only [S, Finset.mem_coe, Finset.mem_image] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨c₁, hc₁, rfl⟩ := ha₁
    obtain ⟨d₁, hd₁, rfl⟩ := hb₁
    obtain ⟨c₂, hc₂, rfl⟩ := ha₂
    obtain ⟨d₂, hd₂, rfl⟩ := hb₂
    have hsum_nat : ((f c₁ + f c₂ : ℕ) : ZMod (p ^ 2 - 1)) =
        ((f d₁ + f d₂ : ℕ) : ZMod (p ^ 2 - 1)) := by
      push_cast; exact hsum
    have hprod : ((g : L) + c₁) * ((g : L) + c₂) = ((g : L) + d₁) * ((g : L) + d₂) := by
      rw [← hf_pow c₁ hc₁, ← hf_pow c₂ hc₂, ← hf_pow d₁ hd₁, ← hf_pow d₂ hd₂,
        ← pow_add, ← pow_add]
      exact hpow_zmod (f c₁ + f c₂) (f d₁ + f d₂) hsum_nat
    have hlin : (c₁ + c₂) * (g : L) + c₁ * c₂ = (d₁ + d₂) * (g : L) + d₁ * d₂ := by
      linear_combination hprod
    have hlin_p : (c₁ + c₂) * (g : L) ^ p + c₁ * c₂ = (d₁ + d₂) * (g : L) ^ p + d₁ * d₂ := by
      have h := congrArg (fun x : L ↦ x ^ p) hlin
      simp only [hadd_pow, mul_pow, hF_fix c₁ hc₁, hF_fix c₂ hc₂, hF_fix d₁ hd₁, hF_fix d₂ hd₂] at h
      exact h
    have hdiff : (c₁ + c₂ - (d₁ + d₂)) * ((g : L) ^ p - (g : L)) = 0 := by
      linear_combination hlin_p - hlin
    have hsum_c : c₁ + c₂ = d₁ + d₂ := by
      rcases mul_eq_zero.mp hdiff with h | h
      · exact sub_eq_zero.mp h
      · exact (hg_pow_ne (sub_eq_zero.mp h)).elim
    have hprod_c : c₁ * c₂ = d₁ * d₂ := by
      linear_combination hlin - (g : L) * hsum_c
    have hquad : (c₁ - d₁) * (c₁ - d₂) = 0 := by
      linear_combination c₁ * hsum_c - hprod_c
    rcases mul_eq_zero.mp hquad with h | h
    · have h1 : c₁ = d₁ := sub_eq_zero.mp h
      have h2 : c₂ = d₂ := by linear_combination hsum_c - h1
      exact Or.inl ⟨congrArg φ h1, congrArg φ h2⟩
    · have h1 : c₁ = d₂ := sub_eq_zero.mp h
      have h2 : c₂ = d₁ := by linear_combination hsum_c - h1
      exact Or.inr ⟨congrArg φ h1, congrArg φ h2⟩
  exact ⟨S, hS_sidon, hS_card⟩

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1.H2 := by
  intro h1 h2 ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, fun m hm => ?_⟩
    refine ⟨1, by omega, by nlinarith, ∅, ?_, ?_⟩
    · intro i₁ hi₁; simp at hi₁
    · simp only [Finset.card_empty, Nat.cast_zero]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hle : (m : ℝ) ≤ (m : ℝ) ^ ε := by
        calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (m : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hm1 hε1
      linarith
  · push Not at hε1
    by_cases hbhp : (21 : ℝ) / 40 < ε
    · obtain ⟨K, hK⟩ := h1 ε hbhp hε1
      refine ⟨K, fun m hm => ?_⟩
      obtain ⟨p, hp, hpm, hplo⟩ := hK m hm
      obtain ⟨S, hS_sidon, hS_card⟩ := bose_mod_sidon hp
      have hp2 : 2 ≤ p := hp.two_le
      have h4 : 4 ≤ p ^ 2 := by nlinarith
      have hM_pos : 0 < p ^ 2 - 1 := by omega
      have hM_le : p ^ 2 - 1 ≤ m ^ 2 := by
        have hsq : p ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hpm 2
        omega
      refine ⟨p ^ 2 - 1, hM_pos, hM_le, S, hS_sidon, ?_⟩
      rw [hS_card]
      exact hplo
    · push Not at hbhp
      exact h2 ε hε hbhp

end Proof

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1
