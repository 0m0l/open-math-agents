import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R1

/-!
# Singer difference sets reduce the sub-BHP modular Sidon packing to prime-power gaps

The node asks that, for every exponent `0 < ε ≤ 21 / 40` and all large `m`, some modulus
`0 < M ≤ m²` carries a Sidon set `S ⊆ ℤ / M` with at least `m - m ^ ε` elements.

The main theorem proves this from short gaps between prime powers, with no loss in the
exponent. For a prime power `q`, Singer's perfect difference set in `ℤ / (q² + q + 1)` (built
from the projective plane over `𝔽_q`, i.e. the norm-one lines of the cubic extension
`𝔽_{q³} / 𝔽_q`) is a modular Sidon set with exactly `q + 1` elements. Given `m`, pick a prime
power `q ≤ m - 1` with `(m - 1) - (m - 1) ^ ε ≤ q`; then `M = q² + q + 1 ≤ m² - m + 1 ≤ m²`
and `|S| = q + 1 ≥ m - (m - 1) ^ ε ≥ m - m ^ ε`.

Compared with the parent's Bose construction (modulus `p² - 1`, `p` elements, prime `p`), the
Singer set gains one element and works for all prime powers, so the requirement becomes a pure
prime-power gap statement. The gap hypothesis is split at the square-root exponent:
* `H1`: prime-power gaps below `m` are at most `m ^ δ` for `0 < δ ≤ 1 / 2`
  (beyond the reach of the Riemann hypothesis);
* `H2`: the same for `1 / 2 < δ ≤ 21 / 40` (a consequence of the Riemann hypothesis, which gives
  gaps `O(√m log m)`).

The Singer construction is adapted from the merged reduction
`Erdos30.erdos_30.variants.O_one.R3.H2.R1` (credit: Lexovian).
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H2_R1

section SingerCyclicGap

open scoped LinearAlgebra.Projectivization
open Submodule

private theorem singer_extension (K L : Type) [Field K] [Field L] [Algebra K L]
    [Finite K] [Finite L] (hdegree : Module.finrank K L = 3) :
    ∃ S : Finset (ZMod (Nat.card K ^ 2 + Nat.card K + 1)),
      IsSidon (S : Set (ZMod (Nat.card K ^ 2 + Nat.card K + 1))) ∧ S.card = Nat.card K + 1 := by
  classical
  let T := Algebra.trace K L
  let U := LinearMap.ker T
  let scalars := Units.map (algebraMap K L).toMonoidHom
  let H := scalars.range
  let π := QuotientGroup.mk' H
  have sameClass {a b : Lˣ} : π a = π b ↔ ∃ c : K, c • (b : L) = (a : L) := by
    change (a : Lˣ ⧸ H) = b ↔ _
    rw [QuotientGroup.eq_iff_div_mem]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : scalars k * b = a := by rw [hk, div_mul_cancel]
      exact ⟨k, by
        simpa [Algebra.smul_def, scalars] using congrArg (fun u : Lˣ ↦ (u : L)) hk'⟩
    · rintro ⟨k, hk⟩
      have hk₀ : k ≠ 0 := by
        intro h
        rw [h, zero_smul] at hk
        exact a.ne_zero hk.symm
      have hmul : scalars (Units.mk0 k hk₀) * b = a :=
        Units.ext (by simpa [Algebra.smul_def, scalars] using hk)
      exact ⟨Units.mk0 k hk₀, by rw [← hmul, mul_div_cancel_right]⟩

  -- A non-scalar ratio determines a plane whose trace-orthogonal space is a line.
  have uniqueProduct {a b c d : Lˣ} (ha : T a = 0) (hb : T b = 0)
      (hc : T c = 0) (hd : T d = 0) (h : π a * π c = π b * π d) :
      π a = π b ∨ π c = π b := by
    by_cases hab : π a = π b
    · exact Or.inl hab
    right
    let r : Lˣ := a / b
    have hrb : (r : L) * (b : L) = (a : L) :=
      congrArg (fun u : Lˣ ↦ (u : L)) (div_mul_cancel a b)
    have hrc : π (r * c) = π d := by
      rw [map_mul, show r = a / b from rfl, map_div]
      calc
        _ = (π a * π c) / π b := div_mul_eq_mul_div _ _ _
        _ = _ := by rw [h, mul_comm (π b), mul_div_cancel_right]
    obtain ⟨k, hk⟩ := sameClass.mp hrc
    change k • (d : L) = (r : L) * (c : L) at hk
    have hr : (r : L) ∉ span K {(1 : L)} := by
      intro hr
      obtain ⟨s, hs⟩ := mem_span_singleton.mp hr
      apply hab
      refine sameClass.mpr ⟨s, ?_⟩
      rw [Algebra.smul_def, mul_one] at hs
      rw [Algebra.smul_def, hs, hrb]
    let W := span K {(1 : L)} ⊔ span K {(r : L)}
    let B := Algebra.traceForm K L
    have hW : Module.finrank K W = 2 := by
      change Module.finrank K (span K {(1 : L)} ⊔ span K {(r : L)} : Submodule K L) = 2
      rw [finrank_sup_span_singleton hr, finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)]
    have inOrthogonal {v : L} (hv : T v = 0) (hrv : T ((r : L) * v) = 0) :
        v ∈ B.orthogonal W := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      have hle : W ≤ LinearMap.ker (B.flip v) := by
        apply sup_le <;> rw [span_le, Set.singleton_subset_iff]
        · exact LinearMap.mem_ker.mpr (by simpa [B, Algebra.traceForm_apply, T] using hv)
        · exact LinearMap.mem_ker.mpr (by simpa [B, Algebra.traceForm_apply, T] using hrv)
      exact fun w hw ↦ hle hw
    have hb' := inOrthogonal hb (by rw [hrb, ha])
    have hc' := inOrthogonal hc (by rw [← hk, map_smul, hd, smul_zero])
    have hline : Module.finrank K (B.orthogonal W) = 1 := by
      rw [LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate K L), hdegree, hW]
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hline hb' b.ne_zero] at hc'
    exact sameClass.mpr (mem_span_singleton.mp hc')

  -- Each point of the trace-zero plane gives one distinct coset of the scalar units.
  let repr (x : ℙ K U) : Lˣ := Units.mk0 x.rep.val (by simpa using x.rep_nonzero)
  let q (x : ℙ K U) := π (repr x)
  have trace_repr (x : ℙ K U) : T (repr x) = 0 := LinearMap.mem_ker.mp x.rep.property
  have q_inj : Function.Injective q := by
    intro x y h
    obtain ⟨k, hk⟩ := sameClass.mp h
    have hrs : k • y.rep = x.rep := Subtype.ext hk
    simpa only [Projectivization.mk_rep] using
      (Projectivization.mk_eq_mk_iff' K _ _ x.rep_nonzero y.rep_nonzero).2 ⟨k, hrs⟩
  have hU : Module.finrank K U = 2 := by
    have hr := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L), finrank_top,
      Module.finrank_self] at hr
    change 1 + Module.finrank K U = Module.finrank K L at hr
    omega
  let M := Nat.card K ^ 2 + Nat.card K + 1
  have hH : Nat.card H = Nat.card K - 1 := by
    change Nat.card (Set.range scalars) = _
    rw [← Nat.card_congr (Equiv.ofInjective scalars
      (Units.map_injective (algebraMap K L).injective)), Nat.card_units]
  have hM : Nat.card (Lˣ ⧸ H) = M := by
    have hidx := H.index_mul_card
    have hL : Nat.card L = Nat.card K ^ 3 := by
      rw [Module.natCard_eq_pow_finrank (K := K), hdegree]
    rw [Subgroup.index_eq_card, hH, Nat.card_units, hL] at hidx
    have hk : 1 < Nat.card K := Finite.one_lt_card
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < Nat.card K - 1)
    rw [hidx]
    have hk3 : 1 ≤ Nat.card K ^ 3 := Nat.succ_le_of_lt (pow_pos (zero_lt_one.trans hk) _)
    zify [hk.le, hk3]
    dsimp [M]
    ring
  let : NeZero M := ⟨by dsimp [M]; omega⟩
  let : IsCyclic (Lˣ ⧸ H) := isCyclic_of_surjective π (QuotientGroup.mk'_surjective H)
  let e : Additive (Lˣ ⧸ H) ≃+ ZMod M :=
    (zmodAddCyclicAddEquiv (G := Additive (Lˣ ⧸ H)) inferInstance).symm.trans
      (ZMod.ringEquivCongr hM).toAddEquiv
  let code (x : ℙ K U) := e (Additive.ofMul (q x))
  let liftNat (x : ℙ K U) := (code x).val + 1

  have hcode_inj : Function.Injective code := fun x y h ↦ q_inj (e.injective h)
  let := Fintype.ofFinite (ℙ K U)
  refine ⟨Finset.univ.map ⟨code, hcode_inj⟩, ?_, ?_⟩
  · intro a ha b hb c hc d hd h
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hc)
    obtain ⟨d, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hd)
    change code a + code c = code b + code d at h
    have hq : q a * q c = q b * q d := by
      change Additive.ofMul (q a * q c) = Additive.ofMul (q b * q d)
      apply e.injective
      change e (Additive.ofMul (q a) + Additive.ofMul (q c)) =
        e (Additive.ofMul (q b) + Additive.ofMul (q d))
      simpa only [code, map_add] using h
    rcases uniqueProduct (trace_repr a) (trace_repr b) (trace_repr c) (trace_repr d) hq with h₁ | h₂
    · have hab := q_inj h₁
      subst b
      exact Or.inl ⟨rfl, add_left_cancel h⟩
    · have hcb := q_inj h₂
      subst b
      exact Or.inr ⟨add_right_cancel (h.trans (add_comm _ _)), rfl⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank_two K U hU]

private theorem singer_mod_sidon {q : ℕ} (hq : IsPrimePow q) :
    ∃ S : Finset (ZMod (q ^ 2 + q + 1)),
      IsSidon (S : Set (ZMod (q ^ 2 + q + 1))) ∧ S.card = q + 1 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let L := GaloisField p (k * 3)
  have hK : Module.finrank (ZMod p) K = k := GaloisField.finrank p hk.ne'
  have hL : Module.finrank (ZMod p) L = k * 3 :=
    GaloisField.finrank p (Nat.mul_ne_zero hk.ne' (by decide))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K) (L := L)
    (by rw [hK, hL]; exact dvd_mul_right k 3)
  let : Algebra K L := f.toRingHom.toAlgebra
  let : IsScalarTower (ZMod p) K L := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have hdegree : Module.finrank K L = 3 := by
    have h := Module.finrank_mul_finrank (ZMod p) K L
    rw [hK, hL] at h
    exact Nat.eq_of_mul_eq_mul_left hk h
  have hcardK : Nat.card K = p ^ k := by
    simpa [K] using GaloisField.card p k hk.ne'
  obtain ⟨S0, hS0_sid, hS0_card⟩ := singer_extension K L hdegree
  have hM_eq : Nat.card K ^ 2 + Nat.card K + 1 = (p ^ k) ^ 2 + p ^ k + 1 := by rw [hcardK]
  let eqv := ZMod.ringEquivCongr hM_eq
  refine ⟨S0.map eqv.toEquiv.toEmbedding, ?_, by simp [hS0_card, hcardK]⟩
  intro a ha b hb c hc d hd habcd
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
  obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
  obtain ⟨c0, hc0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hc)
  obtain ⟨d0, hd0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hd)
  have h0 : a0 + c0 = b0 + d0 := eqv.injective (by simpa [map_add] using habcd)
  rcases hS0_sid a0 ha0 b0 hb0 c0 hc0 d0 hd0 h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end SingerCyclicGap

/-- Prime-power gaps below `m` are at most `m ^ δ` for every exponent `0 < δ ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q

/-- Prime-power gaps below `m` are at most `m ^ δ` for every exponent `1 / 2 < δ ≤ 21 / 40`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 1 / 2 < δ → δ ≤ 21 / 40 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 ε hε hε'
  have gaps : ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ ε ≤ q := by
    rcases le_or_gt ε (1 / 2) with h | h
    · exact h1 ε hε h
    · exact h2 ε h hε'
  obtain ⟨K, hK⟩ := gaps
  refine ⟨K + 1, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q, hq, hqn, hgap⟩ := hK n (by omega)
  obtain ⟨S, hS_sid, hS_card⟩ := singer_mod_sidon hq
  refine ⟨q ^ 2 + q + 1, by positivity, ?_, S, hS_sid, ?_⟩
  · have : q ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hqn 2
    nlinarith
  · have hpow : (n : ℝ) ^ ε ≤ ((n + 1 : ℕ) : ℝ) ^ ε := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg n) (by push_cast; linarith) hε.le
    rw [hS_card]
    push_cast at hpow ⊢
    linarith

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H2_R1
