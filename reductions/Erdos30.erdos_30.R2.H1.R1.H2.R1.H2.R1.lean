import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1_H2_R1

/-!
# Singer difference sets reduce the small-exponent square deficit to prime-power gaps

The node asks that, for every exponent `0 < δ ≤ 21 / 40` and all large `m`, the interval
`[1, m²]` contains a Sidon set with at least `m - m ^ δ` elements.

The main theorem proves this from short gaps between prime powers. For a prime power `q`,
Singer's perfect difference set in `ℤ / (q² + q + 1)` (built from the projective plane over
`𝔽_q`, i.e. the norm-one lines of the cubic extension `𝔽_{q³} / 𝔽_q`) has `q + 1` elements. A
cyclic rotation places it inside `[1, q²]`, so `q + 1 ≤ h(q²)`. Since `h` is monotone, any prime
power `q ≤ m` with `m - m ^ δ ≤ q` gives `m ≤ h(m²) + m ^ δ`.

The gap hypothesis is split at the square-root exponent:
* `H1`: prime-power gaps below `m` are at most `m ^ δ` for `0 < δ ≤ 1 / 2`
  (beyond the reach of the Riemann hypothesis);
* `H2`: the same for `1 / 2 < δ ≤ 21 / 40` (a consequence of the Riemann hypothesis, which gives
  gaps `O(√m log m)`).

The Singer construction is adapted from the merged reduction
`Erdos30.erdos_30.variants.O_one.R3.H2.R1` (credit: @Lexovian).
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H2_R1

private lemma card_le_h {N : ℕ} {A : Finset ℕ} (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) : A.card ≤ Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hS⟩)

private lemma h_mono {M N : ℕ} (hMN : M ≤ N) : Erdos30.h M ≤ Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_mono
  intro B hB
  rw [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
  exact ⟨hB.1.trans (Finset.Icc_subset_Icc_right hMN), hB.2⟩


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

private lemma sum_Icc_one_mul_two (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.mul_add, ih]
    ring

private lemma exists_cyclic_shift_lt_sq {q : ℕ} (hq : 2 ≤ q)
    (S : Finset (ZMod (q ^ 2 + q + 1)))
    (hSid : IsSidon (S : Set (ZMod (q ^ 2 + q + 1))))
    (hcard : S.card = q + 1) :
    ∃ c : ZMod (q ^ 2 + q + 1), ∀ z ∈ S, (z - c).val < q ^ 2 := by
  let M : ℕ := q ^ 2 + q + 1
  have hM_pos : 0 < M := by dsimp [M]; nlinarith
  let : NeZero M := ⟨hM_pos.ne'⟩
  let valEmb : ZMod M ↪ ℕ := ⟨ZMod.val, ZMod.val_injective M⟩
  let T : Finset ℕ := S.map valEmb
  have hT_card : T.card = q + 1 := by rw [Finset.card_map, hcard]
  let f : Fin (q + 1) ↪o ℕ := T.orderEmbOfFin hT_card
  have hf_memS (i : Fin (q + 1)) : (f i : ZMod M) ∈ S := by
    have hmem : f i ∈ T := T.orderEmbOfFin_mem hT_card i
    obtain ⟨z, hz, hval⟩ := Finset.mem_map.mp hmem
    change z.val = f i at hval
    rwa [← hval, ZMod.natCast_zmod_val]
  have hf_lt_M (i : Fin (q + 1)) : f i < M := by
    have hmem : f i ∈ T := T.orderEmbOfFin_mem hT_card i
    obtain ⟨z, -, hval⟩ := Finset.mem_map.mp hmem
    change z.val = f i at hval
    rw [← hval]
    exact ZMod.val_lt z
  let nxt (i : Fin (q + 1)) : Fin (q + 1) :=
    if h : i.val + 1 < q + 1 then ⟨i.val + 1, h⟩ else 0
  let g (i : Fin (q + 1)) : ℕ :=
    if h : i.val + 1 < q + 1 then f ⟨i.val + 1, h⟩ - f i
    else M + f 0 - f i
  have hg_pos (i : Fin (q + 1)) : 1 ≤ g i := by
    dsimp [g]
    split_ifs with h
    · have hlt : f i < f ⟨i.val + 1, h⟩ := f.strictMono (by show i.val < i.val + 1; omega)
      omega
    · have hilt : f i < M := hf_lt_M i
      omega
  have hg_zmod (i : Fin (q + 1)) : (g i : ZMod M) = (f (nxt i) : ZMod M) - (f i : ZMod M) := by
    dsimp [g, nxt]
    split_ifs with h
    · have hle : f i ≤ f ⟨i.val + 1, h⟩ := (f.strictMono (by show i.val < i.val + 1; omega)).le
      rw [Nat.cast_sub hle]
    · have hle : f i ≤ M + f 0 := by have := hf_lt_M i; omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hz : (g i : ZMod M) = (g j : ZMod M) := congrArg Nat.cast hij
    rw [hg_zmod i, hg_zmod j] at hz
    have hz' : (f (nxt i) : ZMod M) + (f j : ZMod M) =
        (f i : ZMod M) + (f (nxt j) : ZMod M) := by linear_combination hz
    rcases hSid (f (nxt i)) (Finset.mem_coe.mpr (hf_memS _)) (f i) (Finset.mem_coe.mpr (hf_memS _))
        (f j) (Finset.mem_coe.mpr (hf_memS _)) (f (nxt j)) (Finset.mem_coe.mpr (hf_memS _)) hz'
        with ⟨h1, _⟩ | ⟨_, h2⟩
    · exfalso
      have hval_eq : f (nxt i) = f i := by
        have hmod := (ZMod.natCast_eq_natCast_iff (f (nxt i)) (f i) M).mp h1
        exact hmod.eq_of_lt_of_lt (hf_lt_M _) (hf_lt_M _)
      have hidx : nxt i = i := f.injective hval_eq
      have hval_idx : (nxt i).val = i.val := congrArg Fin.val hidx
      dsimp [nxt] at hval_idx
      split_ifs at hval_idx with h
      · simp at hval_idx
      · simp at hval_idx; omega
    · have hval_eq : f j = f i := by
        have hmod := (ZMod.natCast_eq_natCast_iff (f j) (f i) M).mp h2
        exact hmod.eq_of_lt_of_lt (hf_lt_M _) (hf_lt_M _)
      exact f.injective hval_eq.symm
  have hg_sum : ∑ i : Fin (q + 1), g i = M := by
    let gNat (j : ℕ) : ℕ := if h : j < q + 1 then g ⟨j, h⟩ else 0
    have hpartial : ∀ r : ℕ, (hr : r ≤ q) →
        (∑ j ∈ Finset.range r, gNat j) = f ⟨r, by omega⟩ - f 0 := by
      intro r hr
      induction r with
      | zero =>
        have h0eq : (⟨0, by omega⟩ : Fin (q + 1)) = 0 := rfl
        simp [h0eq]
      | succ r ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hg_r : gNat r = f ⟨r + 1, by omega⟩ - f ⟨r, by omega⟩ := by
          dsimp [gNat, g]
          rw [dif_pos (by omega : r < q + 1), dif_pos (by omega : r + 1 < q + 1)]
        rw [hg_r]
        have h0r : f 0 ≤ f ⟨r, by omega⟩ :=
          f.monotone (by show (0 : ℕ) ≤ r; omega)
        have hr1 : f ⟨r, by omega⟩ ≤ f ⟨r + 1, by omega⟩ :=
          (f.strictMono (by show r < r + 1; omega)).le
        omega
    have huniv : ∑ i : Fin (q + 1), g i = ∑ j ∈ Finset.range (q + 1), gNat j := by
      calc
        ∑ i : Fin (q + 1), g i = ∑ i : Fin (q + 1), gNat i.val := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [gNat]
          rw [if_pos i.isLt]
        _ = ∑ j ∈ Finset.range (q + 1), gNat j := Fin.sum_univ_eq_sum_range gNat (q + 1)
    rw [huniv, Finset.sum_range_succ, hpartial q le_rfl]
    have hg_q : gNat q = M + f 0 - f ⟨q, by omega⟩ := by
      dsimp [gNat, g]
      rw [dif_pos (by omega : q < q + 1), dif_neg (by omega : ¬ (q + 1 < q + 1))]
    rw [hg_q]
    have h0q : f 0 ≤ f ⟨q, by omega⟩ :=
      f.monotone (by show (0 : ℕ) ≤ q; omega)
    have hqM : f ⟨q, by omega⟩ < M := hf_lt_M _
    omega
  have hex_big : ∃ i : Fin (q + 1), q + 2 ≤ g i := by
    by_contra! hsmall
    let G : Finset ℕ := Finset.univ.map ⟨g, hg_inj⟩
    have hG_sub : G ⊆ Finset.Icc 1 (q + 1) := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_Icc.mpr ⟨hg_pos i, Nat.lt_succ_iff.mp (hsmall i)⟩
    have hsumG : ∑ x ∈ G, x = M := by
      rw [Finset.sum_map]
      exact hg_sum
    have hle : M ≤ ∑ x ∈ Finset.Icc 1 (q + 1), x := by
      rw [← hsumG]
      exact Finset.sum_le_sum_of_subset hG_sub
    have htri := sum_Icc_one_mul_two (q + 1)
    dsimp [M] at hle
    nlinarith
  obtain ⟨i, hgi⟩ := hex_big
  refine ⟨(f (nxt i) : ZMod M), fun z hz ↦ ?_⟩
  have hzT : z.val ∈ T := Finset.mem_map.mpr ⟨z, hz, rfl⟩
  have hzImg : z.val ∈ Finset.univ.image f := by
    rw [Finset.image_orderEmbOfFin_univ T hT_card]
    exact hzT
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hzImg
  have hz_eq : z = (f k : ZMod M) := by
    rw [hk, ZMod.natCast_zmod_val]
  rw [hz_eq]
  dsimp [nxt]
  split_ifs with hi
  · have hg_eq : f ⟨i.val + 1, hi⟩ - f i = g i := by dsimp [g]; rw [dif_pos hi]
    have hfi_lt : f i < f ⟨i.val + 1, hi⟩ := f.strictMono (by show i.val < i.val + 1; omega)
    by_cases hik : i.val + 1 ≤ k.val
    · have hfk_ge : f ⟨i.val + 1, hi⟩ ≤ f k := f.monotone hik
      have hfk_lt : f k < M := hf_lt_M k
      have hsub : ((f k - f ⟨i.val + 1, hi⟩ : ℕ) : ZMod M) =
          (f k : ZMod M) - (f ⟨i.val + 1, hi⟩ : ZMod M) := Nat.cast_sub hfk_ge
      rw [← hsub, ZMod.val_natCast_of_lt (by omega : f k - f ⟨i.val + 1, hi⟩ < M)]
      dsimp [M] at hfk_lt
      omega
    · have hki : k.val ≤ i.val := by omega
      have hfk_le : f k ≤ f i := f.monotone hki
      have hnxt_lt : f ⟨i.val + 1, hi⟩ < M := hf_lt_M _
      have hwrap_lt : M + f k - f ⟨i.val + 1, hi⟩ < M := by omega
      have hsub : ((M + f k - f ⟨i.val + 1, hi⟩ : ℕ) : ZMod M) =
          (f k : ZMod M) - (f ⟨i.val + 1, hi⟩ : ZMod M) := by
        rw [Nat.cast_sub (by omega : f ⟨i.val + 1, hi⟩ ≤ M + f k), Nat.cast_add,
          ZMod.natCast_self, zero_add]
      rw [← hsub, ZMod.val_natCast_of_lt hwrap_lt]
      dsimp [M]
      omega
  · have hi_val : i.val = q := by have := i.isLt; omega
    have hi_eq : i = ⟨q, by omega⟩ := Fin.ext hi_val
    rw [hi_eq] at hgi
    have hg_eq : M + f 0 - f ⟨q, by omega⟩ = g ⟨q, by omega⟩ := by
      dsimp [g]; rw [dif_neg (by omega : ¬ (q + 1 < q + 1))]
    have hfk_ge : f 0 ≤ f k := f.monotone (by show 0 ≤ k.val; omega)
    have hfk_le : f k ≤ f ⟨q, by omega⟩ := f.monotone (by show k.val ≤ q; have := k.isLt; omega)
    have hfq_lt : f ⟨q, by omega⟩ < M := hf_lt_M _
    have hsub : ((f k - f 0 : ℕ) : ZMod M) =
        (f k : ZMod M) - (f 0 : ZMod M) := Nat.cast_sub hfk_ge
    rw [← hsub, ZMod.val_natCast_of_lt (by omega : f k - f 0 < M)]
    dsimp [M] at hg_eq
    omega

private theorem singer_sidon_sq {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (q ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = q + 1 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hq2 : 2 ≤ p ^ k := by
    calc
      2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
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
  let M : ℕ := (p ^ k) ^ 2 + p ^ k + 1
  have hM_eq : Nat.card K ^ 2 + Nat.card K + 1 = M := by rw [hcardK]
  let eqv := ZMod.ringEquivCongr hM_eq
  let S : Finset (ZMod M) := S0.map eqv.toEquiv.toEmbedding
  have hS_card : S.card = p ^ k + 1 := by simp [S, hS0_card, hcardK]
  have hS_sid : IsSidon (S : Set (ZMod M)) := by
    intro a ha b hb c hc d hd habcd
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hc)
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hd)
    have h0 : a0 + c0 = b0 + d0 := eqv.injective (by simpa [map_add] using habcd)
    rcases hS0_sid a0 ha0 b0 hb0 c0 hc0 d0 hd0 h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  obtain ⟨c, hc⟩ := exists_cyclic_shift_lt_sq hq2 S hS_sid hS_card
  let : NeZero M := ⟨by dsimp [M]; nlinarith⟩
  let lift : ZMod M → ℕ := fun z ↦ (z - c).val + 1
  have hlift_inj : Set.InjOn lift (S : Set (ZMod M)) := by
    intro x _ y _ hxy
    have hv : (x - c).val = (y - c).val := Nat.add_right_cancel hxy
    exact sub_left_injective (ZMod.val_injective M hv)
  refine ⟨S.image lift, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by dsimp [lift]; omega, Nat.succ_le_of_lt (hc z hz)⟩
  · intro a ha b hb c' hc' d hd habcd
    obtain ⟨za, hza, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨zb, hzb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    obtain ⟨zc, hzc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    obtain ⟨zd, hzd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd)
    have hv : (za - c).val + (zc - c).val = (zb - c).val + (zd - c).val := by
      dsimp [lift] at habcd; omega
    have hz : (za - c) + (zc - c) = (zb - c) + (zd - c) := by
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
        congrArg (fun n : ℕ ↦ (n : ZMod M)) hv
    have hz0 : za + zc = zb + zd := by linear_combination hz
    rcases hS_sid za hza zb hzb zc hzc zd hzd hz0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injOn hlift_inj, hS_card]

private lemma singer_sq_le_h {q : ℕ} (hq : IsPrimePow q) :
    q + 1 ≤ Erdos30.h (q ^ 2) := by
  obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := singer_sidon_sq hq
  exact hA_card ▸ card_le_h hA_sid hA_sub

end SingerCyclicGap

/-- Prime-power gaps below `m` are at most `m ^ δ` for every exponent `0 < δ ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q

/-- Prime-power gaps below `m` are at most `m ^ δ` for every exponent `1 / 2 < δ ≤ 21 / 40`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 1 / 2 < δ → δ ≤ 21 / 40 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 δ hδ hδ'
  have gaps : ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q := by
    rcases le_or_gt δ (1 / 2) with h | h
    · exact h1 δ hδ h
    · exact h2 δ h hδ'
  obtain ⟨K, hK⟩ := gaps
  refine ⟨K, fun m hm => ?_⟩
  obtain ⟨q, hq, hqm, hgap⟩ := hK m hm
  have hsq : q ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hqm 2
  have hnat : q + 1 ≤ Erdos30.h (m ^ 2) := (singer_sq_le_h hq).trans (h_mono hsq)
  have hreal : (q : ℝ) + 1 ≤ (Erdos30.h (m ^ 2) : ℝ) := by exact_mod_cast hnat
  linarith

end OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H2_R1
