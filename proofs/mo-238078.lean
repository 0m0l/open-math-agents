import OMAStatements.S_mo_238078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238078.main := by
  intro p _ R _ _ _ _ _ _ _ halg hp S hS
  have hpprime : p.Prime := Fact.out
  have : CharP (IsLocalRing.ResidueField R) p :=
    charP_of_injective_algebraMap
      (algebraMap (ZMod p) (IsLocalRing.ResidueField R)).injective p
  have hres_zero {x : R} :
      IsLocalRing.residue R x = 0 ↔ x ∈ Ideal.span {(p : R)} := by
    rw [IsLocalRing.residue_eq_zero_iff, hp]
  have hp_one : (1 : R) ∉ Ideal.span {(p : R)} := by
    intro h
    have hmem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [← hp]
      exact h
    have htop : IsLocalRing.maximalIdeal R = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top htop
  have hS_zero : ∀ s ∈ S, s ∈ Ideal.span {(p : R)} → s = 0 := by
    intro s hs hsp
    apply (hS.2 0).unique
    · refine ⟨hs, ?_⟩
      simpa using (Ideal.span {(p : R)}).neg_mem hsp
    · exact ⟨hS.1, by simp⟩
  have exists_order : ∀ α : IsLocalRing.ResidueField R,
      IsAlgebraic (ZMod p) α → α ≠ 0 →
      ∃ n : ℕ, n ≠ 0 ∧ ¬p ∣ n ∧ α ^ n = 1 := by
    intro α hα hα0
    have : FiniteDimensional (ZMod p)
        (↥(IntermediateField.adjoin (ZMod p) {α})) :=
      IntermediateField.adjoin.finiteDimensional hα.isIntegral
    have : Finite (↥(IntermediateField.adjoin (ZMod p) {α})) := by
      let b := Module.finBasis (ZMod p)
        (↥(IntermediateField.adjoin (ZMod p) {α}))
      exact Finite.of_injective b.repr b.repr.injective
    have : Fintype (↥(IntermediateField.adjoin (ZMod p) {α})) :=
      Fintype.ofFinite _
    obtain ⟨β, hβ⟩ :
        ∃ β : ↥(IntermediateField.adjoin (ZMod p) {α}),
          (β : IsLocalRing.ResidueField R) = α :=
      ⟨⟨α, IntermediateField.mem_adjoin_simple_self (ZMod p) α⟩, rfl⟩
    have hβ0 : β ≠ 0 := by
      intro h
      have hz : (0 : IsLocalRing.ResidueField R) = α := by
        simpa [h] using hβ
      exact hα0 hz.symm
    have hpowβ := FiniteField.pow_card_sub_one_eq_one β hβ0
    have hcard1 :
        1 < Fintype.card (↥(IntermediateField.adjoin (ZMod p) {α})) :=
      Fintype.one_lt_card
    obtain ⟨d, _, hcard⟩ :=
      FiniteField.card (↥(IntermediateField.adjoin (ZMod p) {α})) p
    have hpcard :
        p ∣ Fintype.card (↥(IntermediateField.adjoin (ZMod p) {α})) := by
      rw [hcard]
      exact dvd_pow_self p (Nat.ne_of_gt d.property)
    have hpnot :
        ¬p ∣ Fintype.card (↥(IntermediateField.adjoin (ZMod p) {α})) - 1 := by
      intro hdiv
      have hdone : p ∣ 1 := by
        have hdvd : p ∣
            Fintype.card (↥(IntermediateField.adjoin (ZMod p) {α})) -
              (Fintype.card (↥(IntermediateField.adjoin (ZMod p) {α})) - 1) :=
          Nat.dvd_sub hpcard hdiv
        have heq :
            Fintype.card (↥(IntermediateField.adjoin (ZMod p) {α})) -
              (Fintype.card (↥(IntermediateField.adjoin (ZMod p) {α})) - 1) = 1 := by
          have : 0 < Fintype.card
              (↥(IntermediateField.adjoin (ZMod p) {α})) := Fintype.card_pos
          omega
        rwa [heq] at hdvd
      exact hpprime.ne_one (Nat.dvd_one.mp hdone)
    refine ⟨Fintype.card (↥(IntermediateField.adjoin (ZMod p) {α})) - 1,
      by omega, hpnot, ?_⟩
    have hmap := congrArg
      (fun z : ↥(IntermediateField.adjoin (ZMod p) {α}) =>
        (z : IsLocalRing.ResidueField R)) hpowβ
    simpa [hβ] using hmap
  have hroot_inj : ∀ {x y : R} {n : ℕ},
      x ^ n = 1 → y ^ n = 1 → ¬p ∣ n →
      x - y ∈ Ideal.span {(p : R)} → x = y := by
    intro x y n hxn hyn hpn hxy
    have hn0 : n ≠ 0 := by
      intro hn
      apply hpn
      simp [hn]
    have hyres : IsLocalRing.residue R y ≠ 0 := by
      intro hy0
      have hpowres : IsLocalRing.residue R y ^ n = 1 := by
        rw [← map_pow, hyn, map_one]
      rw [hy0, zero_pow hn0] at hpowres
      exact zero_ne_one hpowres
    have hz : IsLocalRing.residue R (x - y) = 0 := hres_zero.mpr hxy
    have hresxy : IsLocalRing.residue R x = IsLocalRing.residue R y := by
      apply sub_eq_zero.mp
      simpa only [map_sub] using hz
    obtain ⟨c, hc⟩ : ∃ c : R,
        c = (Finset.range n).sum (fun i => x ^ i * y ^ (n - 1 - i)) := ⟨_, rfl⟩
    have hprod : c * (x - y) = 0 := by
      rw [hc, geom_sum₂_mul, hxn, hyn, sub_self]
    have hncast : (n : IsLocalRing.ResidueField R) ≠ 0 := by
      intro hn
      exact hpn ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) p n).mp hn)
    have hc_res : IsLocalRing.residue R c =
        (n : IsLocalRing.ResidueField R) * IsLocalRing.residue R y ^ (n - 1) := by
      calc
        IsLocalRing.residue R c =
            (Finset.range n).sum (fun i =>
              IsLocalRing.residue R x ^ i *
                IsLocalRing.residue R y ^ (n - 1 - i)) := by
          rw [hc]
          simp only [map_sum, map_mul, map_pow]
        _ = (Finset.range n).sum (fun _i =>
              IsLocalRing.residue R y ^ (n - 1)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < n := Finset.mem_range.mp hi
          have he : i + (n - 1 - i) = n - 1 := by omega
          rw [hresxy, ← pow_add, he]
        _ = _ := by simp
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hzero : IsLocalRing.residue R c = 0 := by
        rw [hc0, map_zero]
      rw [hc_res] at hzero
      exact (mul_ne_zero hncast (pow_ne_zero _ hyres)) hzero
    have hxy0 : x - y = 0 := by
      rcases mul_eq_zero.mp hprod with hc0 | hxy0
      · exact (hc_ne hc0).elim
      · exact hxy0
    exact sub_eq_zero.mp hxy0
  constructor
  · constructor
    · intro hmul
      rcases hS.2 1 with ⟨u, ⟨huS, huI⟩, _⟩
      have hu0 : u ≠ 0 := by
        intro hu0
        apply hp_one
        simpa [hu0] using huI
      have hu_sq_I : 1 - u * u ∈ Ideal.span {(p : R)} := by
        have hmem := (Ideal.span {(p : R)}).mul_mem_left (1 + u) huI
        convert hmem using 1 <;> ring
      have huu : u * u = u :=
        (hS.2 1).unique ⟨hmul u huS u huS, hu_sq_I⟩ ⟨huS, huI⟩
      have hu1 : u = 1 :=
        mul_left_cancel₀ hu0 (by simpa using huu)
      have h1S : 1 ∈ S := by
        simpa [hu1] using huS
      have hdigit_root : ∀ s : R, s ∈ S → s ≠ 0 →
          ∃ n : ℕ, n ≠ 0 ∧ ¬p ∣ n ∧ s ^ n = 1 := by
        intro s hs hs0
        have hsres : IsLocalRing.residue R s ≠ 0 := by
          intro h
          exact hs0 (hS_zero s hs (hres_zero.mp h))
        obtain ⟨n, hn0, hpn, hsnres⟩ :=
          exists_order (IsLocalRing.residue R s) (halg _) hsres
        have hpowmem : ∀ m : ℕ, s ^ m ∈ S := by
          intro m
          induction m with
          | zero => simpa using h1S
          | succ m ih =>
            simpa [pow_succ] using hmul _ ih _ hs
        have hcongr : 1 - s ^ n ∈ Ideal.span {(p : R)} := by
          apply hres_zero.mp
          rw [map_sub, map_one, map_pow, hsnres, sub_self]
        exact ⟨n, hn0, hpn,
          (hS.2 1).unique ⟨hpowmem n, hcongr⟩ ⟨h1S, by simp⟩⟩
      apply Set.Subset.antisymm
      · intro s hs
        by_cases hs0 : s = 0
        · exact Or.inl hs0
        · exact Or.inr (hdigit_root s hs hs0)
      · intro x hx
        rcases hx with hx0 | ⟨n, hn0, hpn, hxn⟩
        · rw [hx0]
          exact hS.1
        rcases hS.2 x with ⟨s, ⟨hsS, hxs⟩, _⟩
        have hxres : IsLocalRing.residue R x ≠ 0 := by
          intro hx0
          have hroot : IsLocalRing.residue R x ^ n = 1 := by
            rw [← map_pow, hxn, map_one]
          rw [hx0, zero_pow hn0] at hroot
          exact zero_ne_one hroot
        have hs0 : s ≠ 0 := by
          intro hs0
          apply hxres
          apply hres_zero.mpr
          simpa [hs0] using hxs
        obtain ⟨m, _, hpm, hsm⟩ := hdigit_root s hsS hs0
        have hpNm : ¬p ∣ n * m := by
          intro hdiv
          rcases hpprime.dvd_mul.mp hdiv with h | h
          · exact hpn h
          · exact hpm h
        have hxNm : x ^ (n * m) = 1 := by
          rw [pow_mul, hxn, one_pow]
        have hsNm : s ^ (n * m) = 1 := by
          calc
            s ^ (n * m) = (s ^ m) ^ n := by rw [mul_comm n m, pow_mul]
            _ = 1 := by rw [hsm, one_pow]
        have hxs_eq : x = s := hroot_inj hxNm hsNm hpNm hxs
        simpa [hxs_eq] using hsS
    · intro hseq
      rw [hseq]
      intro a ha b hb
      rcases ha with rfl | ⟨n, hn, hpn, ha⟩
      · exact Or.inl (zero_mul b)
      rcases hb with rfl | ⟨m, hm, hpm, hb⟩
      · exact Or.inl (mul_zero a)
      refine Or.inr ⟨n * m, Nat.mul_ne_zero hn hm, ?_, ?_⟩
      · intro hdiv
        rcases hpprime.dvd_mul.mp hdiv with h | h
        · exact hpn h
        · exact hpm h
      · calc
          (a * b) ^ (n * m) = (a ^ n) ^ m * (b ^ m) ^ n := by
            calc
              (a * b) ^ (n * m) = a ^ (n * m) * b ^ (n * m) := mul_pow _ _ _
              _ = (a ^ n) ^ m * (b ^ n) ^ m := by simp only [pow_mul]
              _ = (a ^ n) ^ m * (b ^ m) ^ n := by
                have hpow : (b ^ n) ^ m = (b ^ m) ^ n := by
                  rw [← pow_mul, ← pow_mul, Nat.mul_comm n m]
                rw [hpow]
          _ = 1 := by rw [ha, hb]; simp
  · intro hA
    have hpR : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hpprime.ne_zero
    have hcastmul : ∀ n : ℕ, ∀ s ∈ S, (n : R) * s ∈ S := by
      intro n
      induction n with
      | zero =>
        intro s hs
        simpa using hS.1
      | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul]
        exact hA _ (ih s hs) _ hs
    rcases hS.2 1 with ⟨t, ⟨htS, ht⟩, _⟩
    have hptS : (p : R) * t ∈ S := hcastmul p t htS
    have hptI : (p : R) * t ∈ Ideal.span {(p : R)} :=
      Ideal.mem_span_singleton.mpr ⟨t, rfl⟩
    have hpt0 : (p : R) * t = 0 := hS_zero _ hptS hptI
    have ht0 : t = 0 := (mul_eq_zero.mp hpt0).resolve_left hpR
    apply hp_one
    simpa [ht0] using ht
