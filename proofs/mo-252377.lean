import OMAStatements.S_mo_252377
import Mathlib

open OMA.S_mo_252377

namespace OMA.P_mo_252377

lemma sum2 (f c : Fin 2 → ℚ) : ∑ i : Fin 2, f i * c i = f 0 * c 0 + f 1 * c 1 :=
  Fin.sum_univ_two _

lemma mem_span3 (a b c f : Fin 2 → ℚ) :
    f ∈ Submodule.span ℤ ({a, b, c} : Set (Fin 2 → ℚ)) ↔
      ∃ x y z : ℤ, x • a + y • b + z • c = f := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨x, w, hw, rfl⟩
    obtain ⟨y, z, rfl⟩ := Submodule.mem_span_pair.mp hw
    exact ⟨x, y, z, by abel⟩
  · rintro ⟨x, y, z, rfl⟩
    exact ⟨x, y • b + z • c, Submodule.mem_span_pair.mpr ⟨y, z, rfl⟩, by abel⟩

lemma memS (v : Fin 2 → ℚ) : v ∈ smoothLattice8 ↔
    ∃ x y : ℤ, v 0 = 18 * x + 25 * y ∧ v 1 = 9 * x + 10 * y := by
  unfold smoothLattice8
  rw [SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨x, y, ?_, ?_⟩ <;> simp [cp2SqVec, cp4Vec] <;> ring
  · rintro ⟨x, y, h0, h1⟩
    refine ⟨x, y, ?_⟩
    funext i
    fin_cases i <;> simp [cp2SqVec, cp4Vec, h0, h1] <;> ring

lemma memP (v : Fin 2 → ℚ) : v ∈ plLattice8 ↔
    ∃ x y z : ℤ, v 0 = 18 * x + 25 * y ∧ v 1 = 9 * x + 10 * y + 360 / 7 * z := by
  unfold plLattice8
  rw [SetLike.mem_coe, mem_span3]
  constructor
  · rintro ⟨x, y, z, rfl⟩
    refine ⟨x, y, z, ?_, ?_⟩ <;> simp [cp2SqVec, cp4Vec, milnorPL8Vec] <;> ring
  · rintro ⟨x, y, z, h0, h1⟩
    refine ⟨x, y, z, ?_⟩
    funext i
    fin_cases i <;> simp [cp2SqVec, cp4Vec, milnorPL8Vec, h0, h1] <;> ring

lemma smooth_iff (v : Fin 2 → ℚ) :
    v ∈ smoothLattice8 ↔
        (∃ a : ℤ, v 0 = (a : ℚ)) ∧ (∃ b : ℤ, v 1 = (b : ℚ)) ∧
          (∃ s : ℤ, hirzebruchL2 (v 0) (v 1) = (s : ℚ)) := by
  rw [memS]
  constructor
  · rintro ⟨x, y, h0, h1⟩
    refine ⟨⟨18 * x + 25 * y, by rw [h0]; push_cast; ring⟩,
      ⟨9 * x + 10 * y, by rw [h1]; push_cast; ring⟩, ⟨x + y, ?_⟩⟩
    unfold hirzebruchL2
    rw [h0, h1]; push_cast; ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨s, hs⟩⟩
    unfold hirzebruchL2 at hs
    refine ⟨-b + 10 * s, b - 9 * s, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

lemma pl_iff (v : Fin 2 → ℚ) :
    v ∈ plLattice8 ↔
        (∃ a : ℤ, v 0 = (a : ℚ)) ∧ (∃ s : ℤ, hirzebruchL2 (v 0) (v 1) = (s : ℚ)) := by
  rw [memP]
  constructor
  · rintro ⟨x, y, z, h0, h1⟩
    refine ⟨⟨18 * x + 25 * y, by rw [h0]; push_cast; ring⟩, ⟨x + y + 8 * z, ?_⟩⟩
    unfold hirzebruchL2
    rw [h0, h1]; push_cast; ring
  · rintro ⟨⟨a, ha⟩, ⟨s, hs⟩⟩
    unfold hirzebruchL2 at hs
    refine ⟨57 * a - 1025 * s, -41 * a + 738 * s, -2 * a + 36 * s, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith

lemma dualS : dualLattice smoothLattice8 =
    (Submodule.span ℤ ({p1SqDual, p2Dual, l2Dual} : Set (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) := by
  ext f
  rw [SetLike.mem_coe, mem_span3]
  constructor
  · intro hf
    have h1 : (![7, 1] : Fin 2 → ℚ) ∈ smoothLattice8 :=
      (memS _).mpr ⟨-1, 1, by norm_num, by norm_num⟩
    have h2 : (![45, 0] : Fin 2 → ℚ) ∈ smoothLattice8 :=
      (memS _).mpr ⟨-10, 9, by norm_num, by norm_num⟩
    obtain ⟨n1, hn1⟩ := hf _ h1
    obtain ⟨n2, hn2⟩ := hf _ h2
    rw [sum2] at hn1 hn2
    simp at hn1 hn2
    refine ⟨0, n1, -n2, ?_⟩
    funext i
    fin_cases i <;> simp [p1SqDual, p2Dual, l2Dual] <;> linarith
  · rintro ⟨x, y, z, rfl⟩ c hc
    obtain ⟨a, b, h0, h1⟩ := (memS c).mp hc
    refine ⟨x * (18 * a + 25 * b) + y * (9 * a + 10 * b) + z * (a + b), ?_⟩
    rw [sum2]
    simp [p1SqDual, p2Dual, l2Dual, h0, h1]
    ring

lemma dualP : dualLattice plLattice8 =
    (Submodule.span ℤ ({p1SqDual, l2Dual} : Set (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) := by
  ext f
  rw [SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · intro hf
    have h1 : (![1, 1 / 7] : Fin 2 → ℚ) ∈ plLattice8 :=
      (memP _).mpr ⟨57, -41, -2, by norm_num, by norm_num⟩
    have h2 : (![0, 45 / 7] : Fin 2 → ℚ) ∈ plLattice8 :=
      (memP _).mpr ⟨-1025, 738, 36, by norm_num, by norm_num⟩
    obtain ⟨n1, hn1⟩ := hf _ h1
    obtain ⟨n2, hn2⟩ := hf _ h2
    rw [sum2] at hn1 hn2
    simp at hn1 hn2
    refine ⟨n1, n2, ?_⟩
    funext i
    fin_cases i <;> simp [p1SqDual, l2Dual] <;> linarith
  · rintro ⟨x, y, rfl⟩ c hc
    obtain ⟨a, b, z, h0, h1⟩ := (memP c).mp hc
    refine ⟨x * (18 * a + 25 * b) + y * (a + b + 8 * z), ?_⟩
    rw [sum2]
    simp [p1SqDual, l2Dual, h0, h1]
    ring

lemma part1 (d : ℕ) (C : Set (Fin d → ℚ)) :
    dualLattice C = dualLatticeInv2 C ∩ dualLatticeLoc2 C := by
  ext f
  simp only [dualLattice, dualLatticeInv2, dualLatticeLoc2, Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨z, hz⟩ := h c hc
      exact ⟨z, 0, by rw [hz]; simp⟩
    · obtain ⟨z, hz⟩ := h c hc
      exact ⟨z, 1, odd_one, by rw [hz]; simp⟩
  · rintro ⟨h1, h2⟩ c hc
    obtain ⟨z1, k, hz1⟩ := h1 c hc
    obtain ⟨z2, m, hm, hz2⟩ := h2 c hc
    have hm0' : m ≠ 0 := by
      obtain ⟨t, ht⟩ := hm
      omega
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0'
    have hpow : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
    have key : z1 * m = z2 * 2 ^ k := by
      have : (z1 : ℚ) / 2 ^ k = z2 / m := hz1.symm.trans hz2
      rw [div_eq_div_iff hpow hm0] at this
      exact_mod_cast this
    have hcop : IsCoprime ((2 : ℤ) ^ k) m := by
      apply IsCoprime.pow_left
      obtain ⟨t, rfl⟩ := hm
      exact ⟨-t, 1, by ring⟩
    have hdvd : (2 : ℤ) ^ k ∣ z1 := hcop.dvd_of_dvd_mul_right ⟨z2, by rw [key]; ring⟩
    obtain ⟨w, hw⟩ := hdvd
    refine ⟨w, ?_⟩
    rw [hz1, hw]
    push_cast
    field_simp

lemma part2 (d : ℕ) (C₁ C₂ : Set (Fin d → ℚ)) (h : C₁ ⊆ C₂) :
    dualLattice C₂ ⊆ dualLattice C₁ :=
  fun _ hf c hc => hf c (h hc)

lemma dim4a : smoothLattice4 = plLattice4 := by
  ext v
  simp only [smoothLattice4, plLattice4, hirzebruchL1, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; ring⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by linarith⟩

lemma dim4b : dualLattice plLattice4 = {f | ∃ z : ℤ, f 0 = (z : ℚ) / 3} := by
  ext f
  simp only [dualLattice, plLattice4, hirzebruchL1, Set.mem_setOf_eq, Fin.sum_univ_one]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h ![3] ⟨1, by norm_num⟩
    refine ⟨z, ?_⟩
    simp at hz
    linarith
  · rintro ⟨z, hz⟩ c ⟨w, hw⟩
    refine ⟨z * w, ?_⟩
    rw [hz]
    push_cast
    have : c 0 = 3 * w := by linarith
    rw [this]
    ring

lemma e1_mem : (![1, 1 / 7] : Fin 2 → ℚ) ∈ plLattice8 :=
  (memP _).mpr ⟨57, -41, -2, by norm_num, by norm_num⟩

lemma milnor_mem : milnorPL8Vec ∈ plLattice8 :=
  (memP _).mpr ⟨0, 0, 1, by simp [milnorPL8Vec], by simp [milnorPL8Vec]⟩

lemma p2_mem_S : p2Dual ∈ dualLattice smoothLattice8 := by
  rw [dualS]
  exact Submodule.subset_span (by simp)

lemma p2_not_P : p2Dual ∉ dualLattice plLattice8 := by
  intro h
  obtain ⟨z, hz⟩ := h _ milnor_mem
  rw [sum2] at hz
  simp [p2Dual, milnorPL8Vec] at hz
  have h' : (360 : ℚ) = 7 * z := by linarith
  have h'' : (360 : ℤ) = 7 * z := by exact_mod_cast h'
  omega

lemma part9 (k : ℕ) : ((k : ℚ) • p2Dual) ∈ dualLattice plLattice8 ↔ 7 ∣ k := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h _ e1_mem
    rw [sum2] at hz
    simp [p2Dual] at hz
    have h' : (k : ℚ) = 7 * z := by linarith
    have h'' : (k : ℤ) = 7 * z := by exact_mod_cast h'
    omega
  · rintro ⟨m, rfl⟩ c hc
    obtain ⟨a, b, w, h0, h1⟩ := (memP c).mp hc
    refine ⟨m * (63 * a + 70 * b + 360 * w), ?_⟩
    rw [sum2]
    simp [p2Dual, h0, h1]
    ring

lemma uniq7 (f : Fin 2 → ℚ) (r1 r2 : Fin 7)
    (h1 : (f - (r1.1 : ℚ) • p2Dual) ∈ dualLattice plLattice8)
    (h2 : (f - (r2.1 : ℚ) • p2Dual) ∈ dualLattice plLattice8) : r1 = r2 := by
  obtain ⟨z1, hz1⟩ := h1 _ e1_mem
  obtain ⟨z2, hz2⟩ := h2 _ e1_mem
  rw [sum2] at hz1 hz2
  simp [p2Dual] at hz1 hz2
  have h' : ((r2.1 : ℕ) : ℚ) - (r1.1 : ℕ) = 7 * (z1 - z2) := by linarith
  have h'' : ((r2.1 : ℕ) : ℤ) - (r1.1 : ℕ) = 7 * (z1 - z2) := by exact_mod_cast h'
  have := r1.2
  have := r2.2
  ext
  omega

lemma exist7 (x y z q : ℤ) (r : ℕ) (hr : (r : ℤ) = y - 7 * q) :
    ((x • p1SqDual + y • p2Dual + z • l2Dual) - (r : ℚ) • p2Dual) ∈ dualLattice plLattice8 := by
  intro c hc
  obtain ⟨a, b, w, h0, h1⟩ := (memP c).mp hc
  have hr' : (r : ℚ) = y - 7 * q := by exact_mod_cast hr
  refine ⟨x * (18 * a + 25 * b) + z * (a + b + 8 * w) + q * (63 * a + 70 * b + 360 * w), ?_⟩
  rw [sum2]
  simp [p1SqDual, p2Dual, l2Dual, h0, h1, hr']
  ring

lemma part10 : ∀ f ∈ dualLattice smoothLattice8,
    ∃! r : Fin 7, (f - (r.1 : ℚ) • p2Dual) ∈ dualLattice plLattice8 := by
  intro f hf
  rw [dualS, SetLike.mem_coe, mem_span3] at hf
  obtain ⟨x, y, z, rfl⟩ := hf
  have hnn : 0 ≤ y % 7 := Int.emod_nonneg y (by norm_num)
  have hlt : y % 7 < 7 := Int.emod_lt_of_pos y (by norm_num)
  refine ⟨⟨(y % 7).toNat, by omega⟩, ?_, ?_⟩
  · apply exist7 x y z (y / 7)
    show ((y % 7).toNat : ℤ) = y - 7 * (y / 7)
    omega
  · intro r hr
    exact uniq7 _ _ _ hr (by
      apply exist7 x y z (y / 7)
      show ((y % 7).toNat : ℤ) = y - 7 * (y / 7)
      omega)

lemma loc2_eq : dualLatticeLoc2 plLattice8 = dualLatticeLoc2 smoothLattice8 := by
  ext f
  simp only [dualLatticeLoc2, Set.mem_setOf_eq]
  constructor
  · intro h c hc
    obtain ⟨x, y, h0, h1⟩ := (memS c).mp hc
    exact h c ((memP c).mpr ⟨x, y, 0, h0, by rw [h1]; simp⟩)
  · intro h c hc
    obtain ⟨a, b, w, h0, h1⟩ := (memP c).mp hc
    have h7 : ((7 : ℚ) • c) ∈ smoothLattice8 := by
      refine (memS _).mpr ⟨7 * a + 200 * w, 7 * b - 144 * w, ?_, ?_⟩
      · simp [h0]; push_cast; ring
      · simp [h1]; push_cast; ring
    obtain ⟨z, m, hm, hz⟩ := h _ h7
    have hm0' : m ≠ 0 := by
      obtain ⟨t, ht⟩ := hm
      omega
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0'
    refine ⟨z, 7 * m, Odd.mul (by decide) hm, ?_⟩
    rw [sum2] at hz ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at hz
    have : f 0 * c 0 + f 1 * c 1 = (z / m) / 7 := by rw [← hz]; ring
    rw [this, div_div]
    push_cast
    ring

lemma p2_inv2_S : p2Dual ∈ dualLatticeInv2 smoothLattice8 := by
  intro c hc
  obtain ⟨x, y, h0, h1⟩ := (memS c).mp hc
  refine ⟨9 * x + 10 * y, 0, ?_⟩
  rw [sum2]
  simp [p2Dual, h1]

lemma p2_not_inv2_P : p2Dual ∉ dualLatticeInv2 plLattice8 := by
  intro h
  obtain ⟨z, k, hz⟩ := h _ milnor_mem
  rw [sum2] at hz
  simp [p2Dual, milnorPL8Vec] at hz
  have hpow : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h' : (360 : ℚ) * 2 ^ k = 7 * z := by
    field_simp at hz
    linarith
  have h'' : (360 : ℤ) * 2 ^ k = 7 * z := by exact_mod_cast h'
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hd : (7 : ℤ) ∣ 360 * 2 ^ k := ⟨z, h''⟩
  rcases hp.dvd_or_dvd hd with h3 | h3
  · omega
  · have := hp.dvd_of_dvd_pow h3
    omega

end OMA.P_mo_252377

open OMA.P_mo_252377
theorem OMA.solution : type_of% @OMA.S_mo_252377.main := by
  refine ⟨part1, part2, ?_, ?_, ?_, ?_, ⟨dim4a, dim4b⟩, smooth_iff, pl_iff, dualS, dualP,
    ⟨p2_mem_S, p2_not_P⟩, part9, part10, ⟨loc2_eq, p2_inv2_S, p2_not_inv2_P⟩⟩
  · intro p1 q1
    unfold hirzebruchL1
    ring
  · intro p1 p2 q1 q2
    unfold hirzebruchL1 hirzebruchL2
    ring
  · intro p1 p2 p3 q1 q2 q3
    unfold hirzebruchL1 hirzebruchL2 hirzebruchL3
    ring
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num [hirzebruchL1, hirzebruchL2, hirzebruchL3]
