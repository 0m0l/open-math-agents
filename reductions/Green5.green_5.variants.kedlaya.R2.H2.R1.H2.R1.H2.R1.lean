import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1
import Mathlib

/-!
# The uniqueness theorem in a minimal simple group of odd order: only Lemma 9.5 is left

The proof follows Bender and Glauberman, *Local Analysis for the Odd Order Theorem*, Sections 5, 8
and 9.

* `H1` is a statement on solvable groups only (Section 5).
* `H2` is Theorem 8.1. A maximal subgroup with a large Fitting subgroup `F` has a subgroup `U` of
  `F` that is in only one maximal subgroup and centralizes an elementary abelian group of order at
  least `p ^ 3`.
* `H3` is Theorem 9.1.
* `H4` is Lemma 9.5, for a self-centralizing normal abelian subgroup `A` of a Sylow subgroup.

The other parts of Section 9 are proved in this file: the generation of a solvable group by the
centralizers of the elements of a noncyclic elementary abelian group of coprime order (`gen`),
Corollary 9.2 (`nine2`), Corollary 9.3 (`spread`), Corollary 9.4 (`all_of_one`), the subgroups of a
`p`-group that are necessary for them (`scn`), and the uniqueness theorem.

Credit: @bigdegenenergy
-/

open Subgroup
open scoped commutatorElement

namespace OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H2_R1


/-- A coset of a subgroup of order prime to `p` that is invariant under an element `b` with
`b ^ p = 1` contains an element that commutes with `b`. -/
theorem fix_coset {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) {b w : S}
    (hb : b ^ p = 1) (Q : Subgroup S) (hQ : ∀ x ∈ Q, b * x * b⁻¹ ∈ Q) (hpQ : ¬ p ∣ Nat.card Q)
    (hw : w⁻¹ * (b * w * b⁻¹) ∈ Q) : ∃ x, w⁻¹ * x ∈ Q ∧ b * x = x * b := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let X := {x : S // w⁻¹ * x ∈ Q}
  let _ : Fintype X := Fintype.ofFinite X
  have hf : ∀ x : S, w⁻¹ * x ∈ Q → w⁻¹ * (b * x * b⁻¹) ∈ Q := by
    intro x hx
    have h1 := Q.mul_mem hw (hQ _ hx)
    have h2 : w⁻¹ * (b * w * b⁻¹) * (b * (w⁻¹ * x) * b⁻¹) = w⁻¹ * (b * x * b⁻¹) := by group
    rwa [h2] at h1
  let f : X → X := fun x => ⟨b * x * b⁻¹, hf x x.2⟩
  have hinj : Function.Injective f := by
    intro x y h
    have h1 : b * (x : S) * b⁻¹ = b * y * b⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  let σ : Equiv.Perm X := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hs : ∀ (n : ℕ) (x : X), (((σ ^ n) x : X) : S) = b ^ n * x * (b ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply]
      change b * ((σ ^ n) x : X) * b⁻¹ = _
      rw [ih, pow_succ' b]; group
  have hσ : σ ^ p ^ 1 = 1 := by
    ext x
    rw [pow_one, hs, hb]; simp
  have hc : ¬ p ∣ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card]
    have e : X ≃ Q :=
      { toFun := fun x => ⟨w⁻¹ * x, x.2⟩
        invFun := fun y => ⟨w * y, by simp⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
    rwa [Nat.card_congr e]
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime hc hσ
  refine ⟨x, x.2, ?_⟩
  have h1 : b * (x : S) * b⁻¹ = x := congrArg Subtype.val hx
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- **Coprime generation.** A noncyclic elementary abelian `p`-group `B` acts on a solvable group
`K` of order prime to `p`. If `M` contains `B` and the centralizer in `K` of each nontrivial element
of `B`, then `M` contains `K`. -/
theorem gen {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (B M : Subgroup S)
    (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hBp : ∀ a ∈ B, a ^ p = 1) (hB : p ^ 2 ≤ Nat.card B)
    (hBM : B ≤ M) : ∀ (n : ℕ) (K : Subgroup S), Nat.card K = n → Group.IsSolvable K →
      (∀ b ∈ B, ∀ k ∈ K, b * k * b⁻¹ ∈ K) → ¬ p ∣ Nat.card K →
      (∀ b ∈ B, b ≠ 1 → ∀ k ∈ K, b * k = k * b → k ∈ M) → K ≤ M := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro K hn hsol hBK hpK hc
  by_contra hKM
  have hKb : K ≠ ⊥ := by rintro rfl; exact hKM bot_le
  have hnt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).2 hKb
  have hlt : ⁅K, K⁆ < K := by
    have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial K
    have h2 : (commutator K).map K.subtype = ⁅K, K⁆ := Subgroup.map_subtype_commutator K
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [← h2]; exact Subgroup.map_subtype_le _
    · refine h1.ne (Subgroup.map_injective K.subtype_injective ?_)
      rw [h2, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hKK : ⁅K, K⁆ ≤ M := by
    refine ih (Nat.card (⁅K, K⁆ : Subgroup S)) ?_ ⁅K, K⁆ rfl ?_ ?_ ?_ fun b hb hb1 k hk => hc b hb hb1 k (hlt.le hk)
    · rw [← hn]
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) fun h => hlt.ne ?_
      exact Subgroup.eq_of_le_of_card_ge hlt.le h.ge
    · have := hsol
      exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hlt.le)
    · intro b hb k hk
      have h1 : ⁅K, K⁆ ≤ (⁅K, K⁆).comap (MulAut.conj b).toMonoidHom := by
        rw [Subgroup.commutator_le]
        intro x hx y hy
        rw [Subgroup.mem_comap, map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (hBK b hb x hx) (hBK b hb y hy)
      exact h1 hk
    · exact fun h => hpK (h.trans (Subgroup.card_dvd_of_le hlt.le))
  let Q : Subgroup S := K ⊓ M
  have hQB : ∀ b ∈ B, ∀ x ∈ Q, b * x * b⁻¹ ∈ Q := fun b hb x hx =>
    ⟨hBK b hb x hx.1, M.mul_mem (M.mul_mem (hBM hb) hx.2) (M.inv_mem (hBM hb))⟩
  have hpQ : ¬ p ∣ Nat.card Q := fun h => hpK (h.trans (Subgroup.card_dvd_of_le inf_le_left))
  have hQK : ∀ x ∈ K, ∀ y ∈ K, x * y * x⁻¹ * y⁻¹ ∈ Q := fun x hx y hy =>
    ⟨K.mul_mem (K.mul_mem (K.mul_mem hx hy) (K.inv_mem hx)) (K.inv_mem hy),
      hKK (Subgroup.commutator_mem_commutator hx hy)⟩
  let Q' : Subgroup K := Q.subgroupOf K
  have hQn : Q'.Normal := ⟨fun x hx g => by
    have h1 := Q.mul_mem (hQK g g.2 x x.2) (Subgroup.mem_subgroupOf.1 hx)
    rw [inv_mul_cancel_right] at h1
    exact Subgroup.mem_subgroupOf.2 h1⟩
  let _ : CommGroup (K ⧸ Q') :=
    { (inferInstance : Group (K ⧸ Q')) with
      mul_comm := by
        intro a b
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        change ((a * b : K) : K ⧸ Q') = ((b * a : K) : K ⧸ Q')
        rw [QuotientGroup.eq]
        refine Subgroup.mem_subgroupOf.2 ?_
        have h1 := hQK _ (K.inv_mem b.2) _ (K.inv_mem a.2)
        have h2 : (((a * b)⁻¹ * (b * a) : K) : S) =
            (b : S)⁻¹ * (a : S)⁻¹ * ((b : S)⁻¹)⁻¹ * ((a : S)⁻¹)⁻¹ := by
          push_cast; group
        rw [h2]; exact h1 }
  let π : K →* K ⧸ Q' := QuotientGroup.mk' Q'
  have hπ : ∀ x : K, π x = 1 ↔ (x : S) ∈ Q := fun x => by
    rw [← Subgroup.mem_subgroupOf]; exact QuotientGroup.eq_one_iff x
  let a (b : B) : K →* K :=
    { toFun := fun k => ⟨b * k * (b : S)⁻¹, hBK b b.2 k k.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by push_cast; group) }
  have haa : ∀ (b c : B) (k : K), a b (a c k) = a (b * c) k := fun b c k =>
    Subtype.ext (by change (b : S) * (c * k * (c : S)⁻¹) * (b : S)⁻¹ = _ * k * _; push_cast; group)
  have ha1 : ∀ k : K, a 1 k = k := fun k => Subtype.ext (by change (1 : S) * k * (1 : S)⁻¹ = k; simp)
  let ψ (b : B) : (K ⧸ Q') →* (K ⧸ Q') := QuotientGroup.map Q' Q' (a b) fun x hx => by
    change a b x ∈ Q'
    exact Subgroup.mem_subgroupOf.2 (hQB b b.2 x (Subgroup.mem_subgroupOf.1 hx))
  have hψ : ∀ (b : B) (k : K), ψ b (π k) = π (a b k) := fun b k => rfl
  have hBp' : ∀ b : B, b ^ p = 1 := fun b => Subtype.ext (hBp b b.2)
  have hBc' : ∀ b c : B, b * c = c * b := fun b c => Subtype.ext (hBc b b.2 c c.2)
  have hN : ∀ b : B, b ≠ 1 → ∀ v : K, ∏ i ∈ Finset.range p, π (a (b ^ i) v) = 1 := by
    intro b hb v
    obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective Q' (∏ i ∈ Finset.range p, π (a (b ^ i) v))
    change π w = _ at hw
    have h1 : π (a b w) = π w := by
      rw [← hψ, hw, map_prod]
      have h2 := Finset.prod_range_succ (fun i => π (a (b ^ i) v)) p
      rw [Finset.prod_range_succ', hBp' b, pow_zero] at h2
      refine (Finset.prod_congr rfl fun i _ => ?_).trans (mul_right_cancel h2)
      rw [hψ, haa, ← pow_succ']
    have h3 : (w : S)⁻¹ * (b * w * (b : S)⁻¹) ∈ Q := by
      have h4 : π (w⁻¹ * a b w) = 1 := by rw [map_mul, h1, map_inv, inv_mul_cancel]
      exact (hπ _).1 h4
    obtain ⟨x, hx, hxb⟩ := fix_coset hp (hBp b b.2) Q (hQB b b.2) hpQ h3
    have hxK : x ∈ K := by
      have := K.mul_mem w.2 hx.1
      rwa [mul_inv_cancel_left] at this
    have hxM := hc b b.2 (fun h => hb (Subtype.ext h)) x hxK hxb
    rw [← hw, hπ]
    have h5 := Q.mul_mem (⟨hxK, hxM⟩ : x ∈ Q) (Q.inv_mem hx)
    have h6 : x * ((w : S)⁻¹ * x)⁻¹ = w := by group
    rwa [h6] at h5
  have hnt : Nontrivial B := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le (Nat.one_lt_pow two_ne_zero hp.one_lt) hB
  obtain ⟨t, ht⟩ := exists_ne (1 : B)
  have hot : orderOf t = p := orderOf_eq_prime (hBp' t) ht (hp := ⟨hp⟩)
  obtain ⟨s, hs⟩ : ∃ s : B, s ∉ Subgroup.zpowers t := by
    by_contra h
    push Not at h
    have h1 : Subgroup.zpowers t = ⊤ := top_unique fun x _ => h x
    have h2 := Nat.card_zpowers t
    rw [h1, Subgroup.card_top, hot] at h2
    rw [h2] at hB
    have := hp.one_lt
    nlinarith
  have hpow : ∀ v : K, (π v) ^ p = 1 := by
    intro v
    have h1 : ∏ i ∈ Finset.range p, ∏ k ∈ Finset.range p, π (a ((s * t ^ i) ^ k) v) = 1 :=
      Finset.prod_eq_one fun i _ => hN _ (fun h => hs (by
        rw [eq_inv_of_mul_eq_one_left h]
        exact inv_mem (pow_mem (Subgroup.mem_zpowers t) i))) v
    rw [Finset.prod_comm, Finset.prod_eq_single_of_mem 0 (Finset.mem_range.2 hp.pos)] at h1
    · simpa [ha1] using h1
    · intro k hk hk0
      have h2 := hN (t ^ k) (pow_ne_one_of_lt_orderOf hk0 (hot ▸ Finset.mem_range.1 hk)) v
      rw [← map_one (ψ (s ^ k)), ← h2, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcm : Commute s (t ^ i) := hBc' _ _
      rw [hcm.mul_pow, hψ, haa, ← pow_mul, ← pow_mul, mul_comm i k]
  refine hKM fun v hv => ?_
  have h1 : (⟨v, hv⟩ : K) ^ p ∈ Q' := by
    have := hpow ⟨v, hv⟩
    rw [← map_pow] at this
    exact (QuotientGroup.eq_one_iff _).1 this
  have h2 : Nat.Coprime p (orderOf (⟨v, hv⟩ : K)) :=
    (hp.coprime_iff_not_dvd).2 fun h => hpK (h.trans (orderOf_dvd_natCard _))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime h2
  have h3 := Q'.pow_mem h1 m
  rw [hm] at h3
  exact (Subgroup.mem_subgroupOf.1 h3).2

/-- **Corollary 9.2.** An elementary abelian group of order at least `q ^ 2` that centralizes a
subgroup in exactly one maximal subgroup is in exactly one maximal subgroup. -/
theorem nine2 {S : Type*} [Group S] [Finite S]
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K)
    (hz : ∀ x : S, x ≠ 1 → centralizer {x} ≠ ⊤)
    (h91 : ∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B →
      (∀ K : Subgroup S, B ≤ normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M) →
      ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L)
    {q : ℕ} (hq : q.Prime) (U B : Subgroup S) (hU : ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L)
    (hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hBp : ∀ a ∈ B, a ^ q = 1) (hB : q ^ 2 ≤ Nat.card B)
    (hBU : ∀ b ∈ B, ∀ u ∈ U, b * u = u * b) : ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  obtain ⟨L, ⟨hL, hUL⟩, huniq⟩ := hU
  have hc : ∀ b ∈ B, b ≠ 1 → centralizer {b} ≤ L := by
    intro b hb hb1
    obtain ⟨L', hL', hle⟩ := (eq_top_or_exists_le_coatom (centralizer {b})).resolve_left (hz b hb1)
    have h1 : U ≤ L' := fun u hu =>
      hle (Subgroup.mem_centralizer_singleton_iff.2 (hBU b hb u hu).symm)
    rwa [← huniq L' ⟨hL', h1⟩]
  have hnt : Nontrivial B := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le (Nat.one_lt_pow two_ne_zero hq.one_lt) hB
  obtain ⟨t, ht⟩ := exists_ne (1 : B)
  have ht1 : (t : S) ≠ 1 := fun h => ht (Subtype.ext h)
  have hBL : B ≤ L := fun b hb =>
    hc t t.2 ht1 (Subgroup.mem_centralizer_singleton_iff.2 (hBc b hb t t.2))
  refine h91 L q B hL hq hBL hBc hBp hB fun K hK hqK => ?_
  have hKt : K ≠ ⊤ := by
    rintro rfl
    refine hqK ?_
    rw [Subgroup.card_top, ← orderOf_eq_prime (hBp t t.2) ht1 (hp := ⟨hq⟩)]
    exact orderOf_dvd_natCard _
  exact gen hq B L hBc hBp hB hBL _ K rfl (hsol K hKt)
    (fun b hb k hk => (Subgroup.mem_normalizer_iff.1 (hK hb) k).1 hk) hqK
    fun b hb hb1 k _ hbk => hc b hb hb1 (Subgroup.mem_centralizer_singleton_iff.2 hbk.symm)



/-- In a nilpotent group, a subgroup `N` that is normalized by `R` and not contained in `K` has an
element outside `K` whose commutators with `R` are in `K`. -/
theorem hits {P : Type*} [Group P] (hnil : Group.IsNilpotent P) (R N K : Subgroup P)
    (hRN : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) (h : ¬ N ≤ K) :
    ∃ y ∈ N, y ∉ K ∧ ∀ g ∈ R, y * g * y⁻¹ * g⁻¹ ∈ K := by
  classical
  let L : ℕ → Subgroup P := fun i => (fun X : Subgroup P => ⁅X, R⁆)^[i] N
  have hL : ∀ i, L (i + 1) = ⁅L i, R⁆ := fun i => Function.iterate_succ_apply' _ _ _
  have h1 : ∀ i, L i ≤ N := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [hL, Subgroup.commutator_le]
      intro x hx r hr
      have h2 : ⁅x, r⁆ = x * (r * x⁻¹ * r⁻¹) := by rw [commutatorElement_def]; group
      rw [h2]
      exact N.mul_mem (ih hx) (hRN r hr _ (N.inv_mem (ih hx)))
  have h2 : ∀ i, L i ≤ (⊤ : Subgroup P).lowerCentralSeries i := by
    intro i
    induction i with
    | zero => exact le_top
    | succ i ih =>
      rw [hL, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono ih le_top
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hnil
  have h3 : ∃ i, L i ≤ K := ⟨n, (h2 n).trans (hn ▸ bot_le)⟩
  have h4 : Nat.find h3 ≠ 0 := fun h0 => h (by have := Nat.find_spec h3; rw [h0] at this; exact this)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h4
  have h5 : ¬ L m ≤ K := Nat.find_min h3 (by omega)
  have h6 : L (m + 1) ≤ K := by have := Nat.find_spec h3; rwa [hm] at this
  obtain ⟨y, hy, hyK⟩ := SetLike.not_le_iff_exists.1 h5
  refine ⟨y, h1 m hy, hyK, fun g hg => h6 ?_⟩
  rw [hL]
  exact Subgroup.commutator_mem_commutator hy hg

/-- A product of two elements of order `p`, `p` odd, that commute with their commutator. -/
theorem pow_mul_one {P : Type*} [Group P] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {y z : P}
    (hy : y ^ p = 1) (hz : z ^ p = 1) (h1 : Commute (z * y * z⁻¹ * y⁻¹) y)
    (h2 : Commute (z * y * z⁻¹ * y⁻¹) z) : (y * z) ^ p = 1 := by
  set c := z * y * z⁻¹ * y⁻¹ with hc
  have h0 : z * y = c * (y * z) := by rw [hc]; group
  have h3 : ∀ n : ℕ, z ^ n * y = c ^ n * (y * z ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc z ^ (n + 1) * y = z ^ n * (z * y) := by rw [pow_succ, mul_assoc]
        _ = (z ^ n * c) * y * z := by rw [h0]; simp only [mul_assoc]
        _ = c * (z ^ n * y) * z := by rw [← (h2.pow_right n).eq]; simp only [mul_assoc]
        _ = c ^ (n + 1) * (y * z ^ (n + 1)) := by
          rw [ih, pow_succ' c, pow_succ z]; simp only [mul_assoc]
  have h4 : ∀ n : ℕ, (y * z) ^ n = c ^ (n.choose 2) * (y ^ n * z ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h5 : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
      calc (y * z) ^ (n + 1) = c ^ (n.choose 2) * (y ^ n * (z ^ n * y) * z) := by
            rw [pow_succ, ih]; simp only [mul_assoc]
        _ = c ^ (n.choose 2) * ((y ^ n * c ^ n) * (y * z ^ n) * z) := by
            rw [h3]; simp only [mul_assoc]
        _ = c ^ (n.choose 2) * ((c ^ n * y ^ n) * (y * z ^ n) * z) := by
            rw [((h1.pow_left n).pow_right n).eq]
        _ = _ := by rw [h5, pow_add, pow_succ y, pow_succ z]; simp only [mul_assoc]
  have h6 : c ^ p = 1 := by
    have h7 := h3 p
    rw [hz, one_mul, mul_one] at h7
    exact (mul_eq_right.1 h7.symm)
  rw [h4, hy, hz, mul_one, mul_one]
  obtain ⟨k, hk⟩ := hp.dvd_choose_self (k := 2) two_ne_zero (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  rw [hk, pow_mul, h6, one_pow]

/-- `V` is normal in a `p`-group, `p` odd. If some element of order `p` outside `V` centralizes `V`,
then such an element exists that is central modulo `V`. -/
theorem ext_normal {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnil : Group.IsNilpotent P) (V : Subgroup P) [hVn : V.Normal]
    (_hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (_hVp : ∀ a ∈ V, a ^ p = 1) {x : P} (hx : x ∉ V) (hxp : x ^ p = 1)
    (hxV : ∀ v ∈ V, x * v = v * x) :
    ∃ y, y ∉ V ∧ y ^ p = 1 ∧ (∀ v ∈ V, y * v = v * y) ∧ ∀ g, y * g * y⁻¹ * g⁻¹ ∈ V := by
  classical
  let T : Subgroup P → Prop := fun N => V ≤ N ∧ ∃ y ∈ N, y ∉ V ∧ y ^ p = 1 ∧
    (∀ v ∈ V, y * v = v * y) ∧ ∀ g ∈ N, y * g * y⁻¹ * g⁻¹ ∈ V
  have h0 : T (V ⊔ zpowers x) := by
    refine ⟨le_sup_left, x, (le_sup_right : zpowers x ≤ _) (mem_zpowers x), hx, hxp, hxV, ?_⟩
    intro g hg
    have h1 : V ⊔ zpowers x ≤ centralizer {x} := by
      refine sup_le (fun v hv => ?_) ?_
      · exact mem_centralizer_singleton_iff.2 (hxV v hv).symm
      · rw [zpowers_le]; exact mem_centralizer_singleton_iff.2 rfl
    have h2 := mem_centralizer_singleton_iff.1 (h1 hg)
    rw [← h2, mul_inv_cancel_right, mul_inv_cancel]
    exact V.one_mem
  obtain ⟨N, -, hN⟩ := Finite.exists_le_maximal (p := T) h0
  obtain ⟨hVN, y, hyN, hyV, hyp, hyc, hyg⟩ := hN.prop
  by_cases hNt : N = ⊤
  · exact ⟨y, hyV, hyp, hyc, fun g => hyg g (hNt ▸ mem_top g)⟩
  exfalso
  have hlt : N < normalizer (N : Set P) :=
    Group.normalizerCondition_of_isNilpotent N (lt_top_iff_ne_top.2 hNt)
  let M : Subgroup P :=
    { carrier := {y | y ∈ N ∧ y ^ p = 1 ∧ (∀ v ∈ V, y * v = v * y) ∧
        ∀ g ∈ N, y * g * y⁻¹ * g⁻¹ ∈ V}
      one_mem' := ⟨N.one_mem, one_pow _, fun v _ => by simp, fun g _ => by simp⟩
      mul_mem' := by
        rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
        have hc := hb4 a ha1
        refine ⟨N.mul_mem ha1 hb1, ?_, fun v hv => ?_, fun g hg => ?_⟩
        · exact pow_mul_one hp hp2 ha2 hb2 (ha3 _ hc).symm (hb3 _ hc).symm
        · rw [mul_assoc, hb3 v hv, ← mul_assoc, ha3 v hv, mul_assoc]
        · have h1 := V.mul_mem (hVn.conj_mem _ (hb4 g hg) a) (ha4 g hg)
          have h2 : a * (b * g * b⁻¹ * g⁻¹) * a⁻¹ * (a * g * a⁻¹ * g⁻¹) =
              a * b * g * (a * b)⁻¹ * g⁻¹ := by group
          rwa [h2] at h1
      inv_mem' := by
        rintro a ⟨ha1, ha2, ha3, ha4⟩
        refine ⟨N.inv_mem ha1, by rw [inv_pow, ha2, inv_one], fun v hv => ?_, fun g hg => ?_⟩
        · exact ((show Commute a v from ha3 v hv).inv_left).eq
        · have h1 := hVn.conj_mem _ (V.inv_mem (ha4 g hg)) a⁻¹
          have h2 : a⁻¹ * (a * g * a⁻¹ * g⁻¹)⁻¹ * a⁻¹⁻¹ = a⁻¹ * g * a⁻¹⁻¹ * g⁻¹ := by group
          rwa [h2] at h1 }
  have hRM : ∀ r ∈ normalizer (N : Set P), ∀ m ∈ M, r * m * r⁻¹ ∈ M := by
    rintro r hr m ⟨h1, h2, h3, h4⟩
    refine ⟨(mem_normalizer_iff.1 hr m).1 h1, by rw [conj_pow, h2, mul_one, mul_inv_cancel],
      fun v hv => ?_, fun g hg => ?_⟩
    · have h5 := h3 (r⁻¹ * v * r⁻¹⁻¹) (hVn.conj_mem v hv r⁻¹)
      calc r * m * r⁻¹ * v = r * (m * (r⁻¹ * v * r⁻¹⁻¹)) * r⁻¹ := by group
        _ = v * (r * m * r⁻¹) := by rw [h5]; group
    · have h5 : r⁻¹ * g * r ∈ N := (mem_normalizer_iff''.1 hr g).1 hg
      have h6 := hVn.conj_mem _ (h4 _ h5) r
      have h7 : r * (m * (r⁻¹ * g * r) * m⁻¹ * (r⁻¹ * g * r)⁻¹) * r⁻¹ =
          r * m * r⁻¹ * g * (r * m * r⁻¹)⁻¹ * g⁻¹ := by group
      rwa [h7] at h6
  obtain ⟨z, ⟨hz1, hz2, hz3, hz4⟩, hzV, hzg⟩ := hits hnil _ M V hRM
    fun h => hyV (h ⟨hyN, hyp, hyc, hyg⟩)
  exact hlt.not_ge (hN.le_of_ge ⟨hVN.trans hlt.le, z, hlt.le hz1, hzV, hz2, hz3, hzg⟩ hlt.le)

/-- Adjoin one element to a normal elementary abelian subgroup. -/
theorem adj {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P)
    (V : Subgroup P) [hVn : V.Normal] (hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (hVp : ∀ a ∈ V, a ^ p = 1) {y : P} (hy : y ∉ V) (hyp : y ^ p = 1)
    (hyV : ∀ v ∈ V, y * v = v * y) (hyg : ∀ g, y * g * y⁻¹ * g⁻¹ ∈ V) :
    (V ⊔ zpowers y).Normal ∧ (∀ a ∈ V ⊔ zpowers y, ∀ b ∈ V ⊔ zpowers y, a * b = b * a) ∧
      (∀ a ∈ V ⊔ zpowers y, a ^ p = 1) ∧ p * Nat.card V ≤ Nat.card (V ⊔ zpowers y : Subgroup P) ∧
      Nat.card (V ⊔ zpowers y : Subgroup P) ≤ p * Nat.card V := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hyW : y ∈ V ⊔ zpowers y := (le_sup_right : zpowers y ≤ _) (mem_zpowers y)
  have hmem : ∀ a ∈ V ⊔ zpowers y, ∃ v ∈ V, ∃ i : ℤ, a = v * y ^ i := by
    intro a ha
    obtain ⟨v, hv, z, ⟨i, rfl⟩, h⟩ := mem_sup_of_normal_left.1 ha
    exact ⟨v, hv, i, h.symm⟩
  have hcz : ∀ (i : ℤ), ∀ v ∈ V, y ^ i * v = v * y ^ i := fun i v hv =>
    ((show Commute y v from hyV v hv).zpow_left i).eq
  refine ⟨⟨fun a ha g => ?_⟩, fun a ha b hb => ?_, fun a ha => ?_, ?_, ?_⟩
  · have h1 : V ⊔ zpowers y ≤ (V ⊔ zpowers y).comap (MulAut.conj g).toMonoidHom := by
      refine sup_le (fun v hv => ?_) ?_
      · exact (le_sup_left : V ≤ V ⊔ zpowers y) (hVn.conj_mem v hv g)
      · rw [zpowers_le]
        change g * y * g⁻¹ ∈ V ⊔ zpowers y
        have h2 := mul_mem ((le_sup_left : V ≤ V ⊔ zpowers y) (V.inv_mem (hyg g))) hyW
        have h3 : (y * g * y⁻¹ * g⁻¹)⁻¹ * y = g * y * g⁻¹ := by group
        rwa [h3] at h2
    exact h1 ha
  · obtain ⟨v, hv, i, rfl⟩ := hmem a ha
    obtain ⟨w, hw, j, rfl⟩ := hmem b hb
    calc v * y ^ i * (w * y ^ j) = v * (y ^ i * w) * y ^ j := by group
      _ = (v * w) * (y ^ i * y ^ j) := by rw [hcz i w hw]; simp only [mul_assoc]
      _ = w * (v * y ^ j) * y ^ i := by
        rw [hVc v hv w hw, ← zpow_add, add_comm, zpow_add]; simp only [mul_assoc]
      _ = _ := by rw [← hcz j v hv]; simp only [mul_assoc]
  · obtain ⟨v, hv, i, rfl⟩ := hmem a ha
    have h1 : Commute v (y ^ i) := (hcz i v hv).symm
    rw [h1.mul_pow, hVp v hv, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hyp, one_zpow]
  · obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (hP.to_subgroup V)
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 (hP.to_subgroup (V ⊔ zpowers y))
    have hlt : Nat.card V < Nat.card (V ⊔ zpowers y : Subgroup P) := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le le_sup_left) fun h => hy ?_
      rw [Subgroup.eq_of_le_of_card_ge (le_sup_left : V ≤ V ⊔ zpowers y) h.ge]
      exact hyW
    rw [ha, hb] at hlt ⊢
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp.pos ((Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt)
  · have h1 : Nat.card (zpowers y) ≤ p := by
      rw [Nat.card_zpowers]; exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hyp)
    let f : zpowers y × V → (V ⊔ zpowers y : Subgroup P) := fun t =>
      ⟨t.2 * t.1, mul_mem ((le_sup_left : V ≤ _) t.2.2) ((le_sup_right : zpowers y ≤ _) t.1.2)⟩
    have hf : Function.Surjective f := by
      rintro ⟨a, ha⟩
      obtain ⟨v, hv, i, rfl⟩ := hmem a ha
      exact ⟨(⟨y ^ i, i, rfl⟩, ⟨v, hv⟩), rfl⟩
    refine (Nat.card_le_card_of_surjective f hf).trans ?_
    rw [Nat.card_prod]
    exact Nat.mul_le_mul_right _ h1

/-- A `p`-group, `p` odd, that has an elementary abelian subgroup of order `p ^ 3` has a normal
abelian subgroup `A` that is its own centralizer and contains elementary abelian subgroups `V ≤ W`
of order at least `p ^ 2` and `p ^ 3`. The centralizer of `V` meets each large elementary abelian
subgroup in a subgroup of order at least `p ^ 2`. -/
theorem scn {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hP : IsPGroup p P) (E : Subgroup P) (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hEp : ∀ a ∈ E, a ^ p = 1) (hE : p ^ 3 ≤ Nat.card E) :
    ∃ V W A : Subgroup P, V ≤ W ∧ W ≤ A ∧ A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      centralizer (A : Set P) ≤ A ∧ (∀ a ∈ W, a ^ p = 1) ∧ p ^ 2 ≤ Nat.card V ∧
      p ^ 3 ≤ Nat.card W ∧
      ∀ B : Subgroup P, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → p ^ 2 ≤ Nat.card (B ⊓ centralizer (V : Set P) : Subgroup P) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have hp1 := hp.one_lt
  have hout : ∀ (E V : Subgroup P), Nat.card V < Nat.card E → ∃ x ∈ E, x ∉ V := by
    intro E V h
    by_contra hcon
    push Not at hcon
    exact absurd (Subgroup.card_le_of_le (show E ≤ V from hcon)) (not_le.2 h)
  -- a central subgroup of order `p`
  obtain ⟨x, hxE, hx⟩ := hout E ⊥ (by
    rw [Subgroup.card_bot]; exact lt_of_lt_of_le (Nat.one_lt_pow (by norm_num) hp1) hE)
  obtain ⟨y1, hy1, hy1p, hy1V, hy1g⟩ := ext_normal hp hp2 hnil ⊥ (by simp) (by simp) hx (hEp x hxE)
    (by simp)
  obtain ⟨n1, c1, p1, l1, u1⟩ := adj hp hP ⊥ (by simp) (by simp) hy1 hy1p hy1V hy1g
  set V1 : Subgroup P := ⊥ ⊔ zpowers y1 with hV1
  rw [Subgroup.card_bot, mul_one] at l1 u1
  have hV1c : ∀ v ∈ V1, ∀ g, v * g = g * v := by
    have h1 : V1 ≤ center P := by
      rw [hV1, bot_sup_eq, zpowers_le, mem_center_iff]
      intro g
      have := mem_bot.1 (hy1g g)
      exact (mul_inv_eq_iff_eq_mul.1 (by rwa [mul_inv_eq_one] at this)).symm
    exact fun v hv g => (mem_center_iff.1 (h1 hv) g).symm
  -- a normal subgroup of order `p ^ 2`
  obtain ⟨x, hxE, hx⟩ := hout E V1 (lt_of_le_of_lt u1 (lt_of_lt_of_le
    (lt_self_pow₀ hp1 (by norm_num)) hE))
  obtain ⟨y2, hy2, hy2p, hy2V, hy2g⟩ := ext_normal hp hp2 hnil V1 c1 p1 hx (hEp x hxE)
    (fun v hv => (hV1c v hv x).symm)
  obtain ⟨n2, c2, p2, l2, u2⟩ := adj hp hP V1 c1 p1 hy2 hy2p hy2V hy2g
  set V : Subgroup P := V1 ⊔ zpowers y2 with hV
  have hV2 : p ^ 2 ≤ Nat.card V := by nlinarith
  have hV2' : Nat.card V ≤ p ^ 2 := by nlinarith
  have hB : ∀ B : Subgroup P, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → p ^ 2 ≤ Nat.card (B ⊓ centralizer (V : Set P) : Subgroup P) := by
    intro B _ _ hB3
    let f : B →* V1 := MonoidHom.mk' (fun b => ⟨y2 * b * y2⁻¹ * (b : P)⁻¹, hy2g b⟩) (by
      intro b c
      refine Subtype.ext ?_
      change y2 * ((b * c : B) : P) * y2⁻¹ * ((b * c : B) : P)⁻¹ =
        (y2 * b * y2⁻¹ * (b : P)⁻¹) * (y2 * c * y2⁻¹ * (c : P)⁻¹)
      have h1 := hV1c _ (hy2g c) (b : P)⁻¹
      calc y2 * ((b * c : B) : P) * y2⁻¹ * ((b * c : B) : P)⁻¹
          = (y2 * b * y2⁻¹) * ((y2 * c * y2⁻¹ * (c : P)⁻¹) * (b : P)⁻¹) := by push_cast; group
        _ = _ := by rw [h1]; group)
    have h1 := f.ker.index_mul_card
    have h2 : f.ker.index ≤ p := by
      rw [Subgroup.index_ker]; exact (Subgroup.card_le_card_group _).trans u1
    have h3 : f.ker.map B.subtype ≤ B ⊓ centralizer (V : Set P) := by
      rintro _ ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      have h4 : y2 * b * y2⁻¹ * (b : P)⁻¹ = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hb)
      have h5 : y2 * b = b * y2 := by
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4; exact h4
      have h6 : V ≤ centralizer {(b : P)} := by
        rw [hV]
        refine sup_le (fun v hv => mem_centralizer_singleton_iff.2 (hV1c v hv b)) ?_
        rw [zpowers_le]; exact mem_centralizer_singleton_iff.2 h5
      exact mem_centralizer_iff.2 fun v hv => mem_centralizer_singleton_iff.1 (h6 hv)
    have h4 := Subgroup.card_le_of_le h3
    rw [Subgroup.card_map_of_injective B.subtype_injective] at h4
    refine le_trans ?_ h4
    have h5 : p * p ^ 2 ≤ p * Nat.card f.ker := by
      calc p * p ^ 2 = p ^ 3 := by ring
        _ ≤ Nat.card B := hB3
        _ = f.ker.index * Nat.card f.ker := h1.symm
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    exact Nat.le_of_mul_le_mul_left h5 hp.pos
  -- a normal subgroup of order `p ^ 3`
  obtain ⟨x, hx, hxV, hxp⟩ : ∃ x, x ∉ V ∧ (∀ v ∈ V, x * v = v * x) ∧ x ^ p = 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : E ⊓ centralizer (V : Set P) ≤ V := by
      intro x hx
      by_contra hxV
      exact hcon x hxV (fun v hv => (mem_centralizer_iff.1 hx.2 v hv).symm) (hEp x hx.1)
    have h2 := Subgroup.eq_of_le_of_card_ge h1 (hV2'.trans (hB E hEc hEp hE))
    have h3 : V ≤ E := h2 ▸ inf_le_left
    obtain ⟨x, hxE, hx⟩ := hout E V (lt_of_le_of_lt hV2'
      (lt_of_lt_of_le (Nat.pow_lt_pow_right hp1 (by norm_num)) hE))
    exact hcon x hx (fun v hv => hEc x hxE v (h3 hv)) (hEp x hxE)
  obtain ⟨y3, hy3, hy3p, hy3V, hy3g⟩ := ext_normal hp hp2 hnil V c2 p2 hx hxp hxV
  obtain ⟨n3, c3, p3, l3, -⟩ := adj hp hP V c2 p2 hy3 hy3p hy3V hy3g
  -- a maximal normal abelian subgroup
  obtain ⟨A, hWA, hA⟩ := Finite.exists_le_maximal
    (p := fun A : Subgroup P => A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ⟨n3, c3⟩
  have hAn := hA.prop.1
  refine ⟨V, V ⊔ zpowers y3, A, le_sup_left, hWA, hAn, hA.prop.2, ?_, p3, hV2, by nlinarith, hB⟩
  by_contra hcon
  obtain ⟨y, hy, hyA, hyg⟩ := hits hnil ⊤ (centralizer (A : Set P)) A
    (fun r _ n hn => (inferInstance : (centralizer (A : Set P)).Normal).conj_mem n hn r) hcon
  have hyc : ∀ a ∈ A, y * a = a * y := fun a ha => (mem_centralizer_iff.1 hy a ha).symm
  have hyW : y ∈ A ⊔ zpowers y := (le_sup_right : zpowers y ≤ _) (mem_zpowers y)
  have h1 : (A ⊔ zpowers y).Normal := ⟨fun a ha g => by
    have h1 : A ⊔ zpowers y ≤ (A ⊔ zpowers y).comap (MulAut.conj g).toMonoidHom := by
      refine sup_le (fun v hv => ?_) ?_
      · exact (le_sup_left : A ≤ A ⊔ zpowers y) (hAn.conj_mem v hv g)
      · rw [zpowers_le]
        change g * y * g⁻¹ ∈ A ⊔ zpowers y
        have h2 := mul_mem ((le_sup_left : A ≤ A ⊔ zpowers y) (A.inv_mem (hyg g (mem_top g)))) hyW
        have h3 : (y * g * y⁻¹ * g⁻¹)⁻¹ * y = g * y * g⁻¹ := by group
        rwa [h3] at h2
    exact h1 ha⟩
  have h2 : ∀ a ∈ A ⊔ zpowers y, ∀ b ∈ A ⊔ zpowers y, a * b = b * a := by
    have h3 : A ⊔ zpowers y ≤ centralizer ((A ⊔ zpowers y : Subgroup P) : Set P) := by
      have h4 : A ⊔ zpowers y ≤ centralizer {y} := by
        refine sup_le (fun v hv => mem_centralizer_singleton_iff.2 (hyc v hv).symm) ?_
        rw [zpowers_le]; exact mem_centralizer_singleton_iff.2 rfl
      refine sup_le (fun v hv => mem_centralizer_iff.2 fun w hw => ?_) ?_
      · have h5 : A ⊔ zpowers y ≤ centralizer {v} := by
          refine sup_le (fun u hu => mem_centralizer_singleton_iff.2 (hA.prop.2 u hu v hv)) ?_
          rw [zpowers_le]; exact mem_centralizer_singleton_iff.2 (hyc v hv)
        exact mem_centralizer_singleton_iff.1 (h5 hw)
      · rw [zpowers_le]
        exact mem_centralizer_iff.2 fun w hw => mem_centralizer_singleton_iff.1 (h4 hw)
    exact fun a ha b hb => (mem_centralizer_iff.1 (h3 ha) b hb).symm
  exact hyA (hA.le_of_ge ⟨h1, h2⟩ le_sup_left hyW)



/-- Conjugation keeps the number of maximal overgroups. -/
theorem uniq_conj {S : Type*} [Group S] (g : S) (B : Subgroup S)
    (h : ∃! L : Subgroup S, IsCoatom L ∧ B.map (MulAut.conj g).toMonoidHom ≤ L) :
    ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  let e : Subgroup S ≃o Subgroup S := (MulAut.conj g).mapSubgroup
  have he : ∀ L : Subgroup S, B ≤ L ↔ B.map (MulAut.conj g).toMonoidHom ≤ e L := fun L =>
    (e.le_iff_le (x := B) (y := L)).symm
  obtain ⟨L, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨e.symm L, ⟨(e.symm.isCoatom_iff L).2 h1, (he _).2 (by rwa [e.apply_symm_apply])⟩, ?_⟩
  rintro L' ⟨h4, h5⟩
  rw [← h3 (e L') ⟨(e.isCoatom_iff L').2 h4, (he _).1 h5⟩, e.symm_apply_apply]

theorem pgroup_of_pow {S : Type*} [Group S] {p : ℕ} (B : Subgroup S) (h : ∀ a ∈ B, a ^ p = 1) :
    IsPGroup p B := fun a => ⟨1, by rw [pow_one]; exact Subtype.ext (h a a.2)⟩

/-- The subgroups of `scn` in a Sylow subgroup. -/
theorem scnS {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (P : Sylow p S)
    (E : Subgroup S) (hEP : E ≤ P) (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hEp : ∀ a ∈ E, a ^ p = 1) (hE : p ^ 3 ≤ Nat.card E) :
    ∃ V W A : Subgroup S, V ≤ W ∧ W ≤ A ∧ A ≤ P ∧ (P : Subgroup S) ≤ normalizer (A : Set S) ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A ∧
      (∀ a ∈ W, a ^ p = 1) ∧ p ^ 2 ≤ Nat.card V ∧ p ^ 3 ≤ Nat.card W ∧
      ∀ B : Subgroup S, B ≤ P → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → p ^ 2 ≤ Nat.card (B ⊓ centralizer (V : Set S) : Subgroup S) := by
  have hsub : ∀ B : Subgroup S, B ≤ P → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      (∀ a ∈ B, a ^ p = 1) → p ^ 3 ≤ Nat.card B →
      (∀ a ∈ B.subgroupOf P, ∀ b ∈ B.subgroupOf P, a * b = b * a) ∧
      (∀ a ∈ B.subgroupOf P, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card (B.subgroupOf P) := by
    intro B hBP h1 h2 h3
    refine ⟨fun a ha b hb => Subtype.ext (h1 a (mem_subgroupOf.1 ha) b (mem_subgroupOf.1 hb)),
      fun a ha => Subtype.ext (h2 a (mem_subgroupOf.1 ha)), ?_⟩
    rwa [Nat.card_congr (subgroupOfEquivOfLe hBP).toEquiv]
  obtain ⟨e1, e2, e3⟩ := hsub E hEP hEc hEp hE
  obtain ⟨V, W, A, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := scn hp hp2 P.isPGroup' _ e1 e2 e3
  have hc : ∀ X : Subgroup P, Nat.card (X.map (P : Subgroup S).subtype) = Nat.card X := fun X =>
    Subgroup.card_map_of_injective (P : Subgroup S).subtype_injective
  refine ⟨V.map (P : Subgroup S).subtype, W.map (P : Subgroup S).subtype,
    A.map (P : Subgroup S).subtype, map_mono h1, map_mono h2, map_subtype_le _, ?_, ?_, ?_, ?_,
    by rwa [hc], by rwa [hc], ?_⟩
  · have := h3
    have h10 := le_normalizer_map (H := A) (P : Subgroup S).subtype
    rwa [normalizer_eq_top_iff.2 h3, ← MonoidHom.range_eq_map, range_subtype] at h10
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (h4 a ha b hb)
  · rintro x ⟨hx, hxA⟩
    refine ⟨⟨x, hx⟩, h5 (mem_centralizer_iff.2 fun a ha => Subtype.ext ?_), rfl⟩
    exact mem_centralizer_iff.1 hxA _ ⟨a, ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (h6 a ha)
  · intro B hBP b1 b2 b3
    obtain ⟨e1, e2, e3⟩ := hsub B hBP b1 b2 b3
    refine (h9 _ e1 e2 e3).trans ?_
    rw [← hc]
    refine Subgroup.card_le_of_le ?_
    rintro _ ⟨a, ⟨ha, haV⟩, rfl⟩
    refine ⟨mem_subgroupOf.1 ha, mem_centralizer_iff.2 ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact congrArg Subtype.val (mem_centralizer_iff.1 haV v hv)

/-- **Corollary 9.3.** If the normal subgroup `V` of order at least `p ^ 2` is in exactly one maximal
subgroup, then so is each elementary abelian group of order at least `p ^ 3`. -/
theorem spread {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (hn2 : (∀ (q : ℕ) (U B : Subgroup S), q.Prime →
      (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      (∀ a ∈ B, a ^ q = 1) → q ^ 2 ≤ Nat.card B → (∀ b ∈ B, ∀ u ∈ U, b * u = u * b) →
      ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L))
    (P : Sylow p S) (V : Subgroup S) (hV : ∃! L : Subgroup S, IsCoatom L ∧ V ≤ L)
    (hVB : ∀ B : Subgroup S, B ≤ P → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → p ^ 2 ≤ Nat.card (B ⊓ centralizer (V : Set S) : Subgroup S))
    (B : Subgroup S) (h1 : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (h2 : ∀ a ∈ B, a ^ p = 1)
    (h3 : p ^ 3 ≤ Nat.card B) : ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ B : Subgroup S, B ≤ P → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
      p ^ 3 ≤ Nat.card B → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
    intro B hBP h1 h2 h3
    have h4 := hn2 p V (B ⊓ centralizer (V : Set S)) hp hV
      (fun a ha b hb => h1 a ha.1 b hb.1) (fun a ha => h2 a ha.1) (hVB B hBP h1 h2 h3)
      (fun b hb v hv => (mem_centralizer_iff.1 hb.2 v hv).symm)
    exact hn2 p _ B hp h4 h1 h2 ((Nat.pow_le_pow_right hp.pos (by norm_num)).trans h3)
      (fun b hb u hu => h1 b hb u hu.1)
  obtain ⟨Q, hQ⟩ := (pgroup_of_pow B h2).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S Q P
  refine uniq_conj g B (key _ ?_ ?_ ?_ ?_)
  · rw [← hg]
    exact map_mono hQ
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, h1 a ha b hb, map_mul]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, h2 a ha, map_one]
  · rwa [Subgroup.card_map_of_injective (MulAut.conj g).injective]

/-- If one elementary abelian group of order at least `p ^ 3` is in exactly one maximal subgroup,
then so are all. -/
theorem all_of_one {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn2 : (∀ (q : ℕ) (U B : Subgroup S), q.Prime →
      (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      (∀ a ∈ B, a ^ q = 1) → q ^ 2 ≤ Nat.card B → (∀ b ∈ B, ∀ u ∈ U, b * u = u * b) →
      ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L)) (E : Subgroup S) (hE : ∃! L : Subgroup S, IsCoatom L ∧ E ≤ L)
    (hEc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hEp : ∀ a ∈ E, a ^ p = 1) (hE3 : p ^ 3 ≤ Nat.card E)
    (B : Subgroup S) (h1 : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (h2 : ∀ a ∈ B, a ^ p = 1)
    (h3 : p ^ 3 ≤ Nat.card B) : ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := (pgroup_of_pow E hEp).exists_le_sylow
  obtain ⟨V, W, A, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := scnS hp hp2 P E hP hEc hEp hE3
  have h4 := hn2 p E (E ⊓ centralizer (V : Set S)) hp hE
    (fun a ha b hb => hEc a ha.1 b hb.1) (fun a ha => hEp a ha.1) (a10 E hP hEc hEp hE3)
    (fun b hb v hv => hEc b hb.1 v hv)
  have h5 := hn2 p _ V hp h4 (fun a ha b hb => a5 a (a2 (a1 ha)) b (a2 (a1 hb)))
    (fun a ha => a7 a (a1 ha)) a8 (fun b hb u hu => mem_centralizer_iff.1 hu.2 b hb)
  exact spread hp hn2 P V h5 a10 B h1 h2 h3

theorem ne_two {S : Type*} [Group S] [Finite S] (hodd : Odd (Nat.card S)) {p : ℕ} (hp : p.Prime)
    (E : Subgroup S) (hEp : ∀ a ∈ E, a ^ p = 1) (hE : p ^ 3 ≤ Nat.card E) : p ≠ 2 := by
  rintro rfl
  have hnt : Nontrivial E := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    omega
  obtain ⟨t, ht⟩ := exists_ne (1 : E)
  have h1 : orderOf (t : S) = 2 :=
    orderOf_eq_prime (hEp t t.2) (fun h => ht (Subtype.ext h)) (hp := ⟨hp⟩)
  have h2 := h1 ▸ orderOf_dvd_natCard (t : S)
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

theorem cent_ne_top {S : Type*} [Group S] [IsSimpleGroup S] (hnc : ∃ a b : S, a * b ≠ b * a) (x : S)
    (hx : x ≠ 1) : centralizer {x} ≠ ⊤ := by
  intro h
  have h1 : x ∈ center S := mem_center_iff.2 fun g =>
    mem_centralizer_singleton_iff.1 (h ▸ mem_top g)
  rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with h2 | h2
  · rw [h2] at h1; exact hx (mem_bot.1 h1)
  · obtain ⟨a, b, hab⟩ := hnc
    exact hab (mem_center_iff.1 (h2 ▸ mem_top b) a)


/-- A finite solvable group of odd order whose Fitting subgroup `F` has rank at most two has its
commutator subgroup in `F`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
    ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
    (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
    (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) →
    commutator G ≤ F

/-- **Theorem 8.1.** If a maximal subgroup `M` has a normal nilpotent subgroup of `p`-rank at least
three, then some subgroup `U` of the Fitting subgroup of `M` is in exactly one maximal subgroup, and
`U` centralizes an elementary abelian group `D` of order at least `p ^ 3`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) →
  (∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) →
  ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    ∃ U F D : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) ∧ (∀ a ∈ D, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card D ∧
      (∀ a ∈ D, ∀ u ∈ U, a * u = u * a) ∧ ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L

/-- **Theorem 9.1.** A noncyclic elementary abelian `p`-subgroup `B` of a maximal subgroup `M` is in
no other maximal subgroup, if `M` contains each `B`-invariant subgroup of order prime to `p`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) →
  (∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) →
  (∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
    ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
    (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
    (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) →
    commutator G ≤ F) →
  (∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    ∃ U F : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) →
  ∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B →
    (∀ K : Subgroup S, B ≤ normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M) →
    ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L

/-- **Lemma 9.5.** A self-centralizing normal abelian subgroup `A` of a Sylow `p`-subgroup, of rank at
least three, is in exactly one maximal subgroup. The hypotheses are the transitivity theorem, `H1`,
Corollary 9.4 and Theorem 9.1. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) → (∀ K : Subgroup S, K ≠
    ⊤ → Group.IsSolvable K) → (∃ a b : S, a * b ≠ b * a) → (∀ (p q : ℕ) (P : Sylow p S) (A E Q R
    : Subgroup S), p.Prime → q.Prime → q ≠ p → A ≤ P → P.1 ≤ normalizer A → (∀ a ∈ A, ∀ b ∈ A, a
    * b = b * a) → P.1 ⊓ centralizer A ≤ A → E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer Q ∧ ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer T → Q ≤ T
    → T = Q) → (IsPGroup q R ∧ A ≤ normalizer R ∧ ∀ T : Subgroup S, IsPGroup q T → A ≤
    normalizer T → R ≤ T → T = R) → ∃ K : Subgroup S, K ≤ centralizer A ∧ centralizer A ≤
    normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧ ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q) → (∀ (G :
    Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G → ∀ F : Subgroup G,
    F.Normal → Group.IsNilpotent F → (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F)
    → (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈
    E, a ^ p = 1) → Nat.card E < p ^ 3) → commutator G ≤ F) → (∀ (M N : Subgroup S) (p : ℕ) (E :
    Subgroup S), IsCoatom M → N ≤ M → M ≤ normalizer N → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E → ∀ B :
    Subgroup S, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 3 ≤ Nat.card B →
    ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L) → (∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S),
    IsCoatom M → p.Prime → B ≤ M → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p
    ^ 2 ≤ Nat.card B → (∀ K : Subgroup S, B ≤ normalizer K → ¬ p ∣ Nat.card K → K ≤ M) → ∃! L :
    Subgroup S, IsCoatom L ∧ B ≤ L) → ∀ (p : ℕ) (P : Sylow p S) (A E : Subgroup S), p.Prime → A
    ≤ P → P.1 ≤ normalizer A → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → P.1 ⊓ centralizer A ≤ A → E ≤
    A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E → ∃! L : Subgroup S, IsCoatom L ∧ A ≤ L

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 S _ _ _ hodd hsol hnc ht p q A B hp hq a1 a2 a3 b1 b2 b3 hAB
  have h2' := h2 S hodd hsol hnc ht
  have h91 := h3 S hodd hsol hnc ht h1 fun M N p E c1 c2 c3 c4 c5 c6 c7 c8 c9 => by
    obtain ⟨U, F, D, d1, d2, d3, d4, -, -, -, -, d5⟩ := h2' M N p E c1 c2 c3 c4 c5 c6 c7 c8 c9
    exact ⟨U, F, d1, d2, d3, d4, d5⟩
  have hn2 : (∀ (q : ℕ) (U B : Subgroup S), q.Prime →
      (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      (∀ a ∈ B, a ^ q = 1) → q ^ 2 ≤ Nat.card B → (∀ b ∈ B, ∀ u ∈ U, b * u = u * b) →
      ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L) := fun q U B hq hU e1 e2 e3 e4 =>
    nine2 hsol (cent_ne_top hnc) h91 hq U B hU e1 e2 e3 e4
  have h94 : ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
      M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
      ∀ B : Subgroup S, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) →
        p ^ 3 ≤ Nat.card B → ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
    intro M N p E c1 c2 c3 c4 c5 c6 c7 c8 c9
    obtain ⟨U, F, D, -, -, -, -, e1, e2, e3, e4, e5⟩ := h2' M N p E c1 c2 c3 c4 c5 c6 c7 c8 c9
    exact all_of_one c5 (ne_two hodd c5 D e2 e3) hn2 D
      (hn2 p U D c5 e5 e1 e2 ((Nat.pow_le_pow_right c5.pos (by norm_num)).trans e3) e4) e1 e2 e3
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := ne_two hodd hp A a2 a3
  obtain ⟨P, hP⟩ := (pgroup_of_pow A a2).exists_le_sylow
  obtain ⟨V, W, X, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := scnS hp hp2 P A hP a1 a2 a3
  have hX := h4 S hodd hsol hnc ht h1 h94 h91 p P X W hp x3 x4 x5 x6 x2 x7 x9
  have hV := hn2 p X V hp hX (fun a ha b hb => x5 a (x2 (x1 ha)) b (x2 (x1 hb)))
    (fun a ha => x7 a (x1 ha)) x8 (fun b hb u hu => x5 b (x2 (x1 hb)) u hu)
  exact hn2 q A B hq (spread hp hn2 P V hV x10 A a1 a2 a3) b1 b2 b3
    fun b hb a ha => mem_centralizer_iff.1 (hAB ha) b hb

end OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H2_R1
