import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1
import Mathlib

/-!
# Stabilizer larger than `n`

Let `K` be the stabilizer of `{0} ∪ Σ(a)`, with `|K| = d₁ d₂`, `d₁ ∣ d₂ ∣ n`.
* Olson's theorem in rank two (proved here from Chevalley–Warning, by descent along `x ↦ p x`):
  a zero-free sequence in `K` has at most `d₁ + d₂ - 2` terms.
* So at least `n + t + 1 - d₁ - d₂` terms lie outside `K`, and by the growth lemma of the
  reduction the sum set has at least `|K| (n + t + 2 - d₁ - d₂)` elements.
* If `d₂ = n` this is enough since `(d₁ - 1) (t + 1 - d₁) ≥ 0` or `t < d₁`; otherwise
  `d₁ + d₂ ≤ 2 d₂ ≤ n` and `|K| > n` gives the bound at once.
-/

namespace OlsonRankTwo
open Finset

/-- Chevalley–Warning: more than `k (p-1)` vectors of `F_p^k` have a nonempty zero-sum subfamily. -/
lemma exists_zero_sum_vec {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] (k : ℕ)
    (a : ι → Fin k → ZMod p) (s : Finset ι) (hs : k * (p - 1) < s.card) :
    ∃ J ⊆ s, J.Nonempty ∧ ∑ i ∈ J, a i = 0 := by
  classical
  have hp : p.Prime := Fact.out
  let f : Fin k → MvPolynomial s (ZMod p) := fun c =>
    ∑ i : s, MvPolynomial.C (a i c) * MvPolynomial.X i ^ (p - 1)
  have hdeg : ∑ c ∈ (univ : Finset (Fin k)), (f c).totalDegree < Fintype.card s := by
    have h1 : ∀ c ∈ (univ : Finset (Fin k)), (f c).totalDegree ≤ p - 1 := by
      intro c _
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
    calc _ ≤ ∑ c ∈ (univ : Finset (Fin k)), (p - 1) := sum_le_sum h1
      _ = k * (p - 1) := by simp
      _ < _ := by simpa using hs
  have hdvd := char_dvd_card_solutions_of_sum_lt p hdeg
  have hz : ∀ c ∈ (univ : Finset (Fin k)), MvPolynomial.eval (0 : s → ZMod p) (f c) = 0 := by
    intro c _
    have : p - 1 ≠ 0 := by have := hp.two_le; omega
    simp [f, this]
  have hone : 1 < Fintype.card
      {x : s → ZMod p // ∀ c ∈ (univ : Finset (Fin k)), MvPolynomial.eval x (f c) = 0} :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨⟨0, hz⟩⟩) (by convert hdvd))
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hone ⟨0, hz⟩
  have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  refine ⟨(univ.filter fun i : s => x i ≠ 0).map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, -, rfl⟩ := mem_map.mp hi
    exact j.2
  · exact ⟨i₀, mem_map.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩, rfl⟩⟩
  · rw [sum_map, sum_filter]
    funext c
    have := hx c (mem_univ _)
    simp only [f, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X] at this
    rw [Finset.sum_apply, Pi.zero_apply]
    refine Eq.trans ?_ this
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i = 0
    · have h' : p - 1 ≠ 0 := by have := hp.two_le; omega
      simp [h, h']
    · simp [h, ZMod.pow_card_sub_one_eq_one h]

/-- `3p - 2` vectors of `F_p^2` have a zero-sum subfamily of between `1` and `p` members. -/
lemma exists_short_zero_sum {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι]
    (a : ι → Fin 2 → ZMod p) (s : Finset ι) (hs : 3 * p ≤ s.card + 2) :
    ∃ J ⊆ s, J.Nonempty ∧ J.card ≤ p ∧ ∑ i ∈ J, a i = 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨s', hs', hc⟩ := exists_subset_card_eq (show 3 * p - 2 ≤ s.card by omega)
  obtain ⟨J, hJ, hJn, hJ0⟩ := exists_zero_sum_vec 3 (fun i => Fin.cons 1 (a i)) s' (by omega)
  have hcard : p ∣ J.card := by
    have := congrFun hJ0 0
    simp only [Finset.sum_apply, Fin.cons_zero, sum_const, Pi.zero_apply, nsmul_eq_mul,
      mul_one] at this
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  have hsum : ∑ i ∈ J, a i = 0 := by
    funext c
    have := congrFun hJ0 c.succ
    simpa [Finset.sum_apply] using this
  obtain ⟨r, hr⟩ := hcard
  have hle : J.card ≤ 3 * p - 2 := hc ▸ card_le_card hJ
  have hpos := hJn.card_pos
  by_cases h1 : J.card ≤ p
  · exact ⟨J, hJ.trans hs', hJn, h1, hsum⟩
  have hr2 : r = 2 := by
    have : r < 3 := by by_contra h; have := Nat.mul_le_mul_left p (not_lt.mp h); omega
    have : 1 < r := by by_contra h; have := Nat.mul_le_mul_left p (not_lt.mp h); omega
    omega
  subst hr2
  obtain ⟨i, hi⟩ := hJn
  have hce := card_erase_of_mem hi
  obtain ⟨J', hJ', hJn', hJ0'⟩ := exists_zero_sum_vec 2 a (J.erase i) (by omega)
  have hsub : J' ⊆ J := hJ'.trans (erase_subset _ _)
  by_cases h2 : J'.card ≤ p
  · exact ⟨J', hsub.trans (hJ.trans hs'), hJn', h2, hJ0'⟩
  · refine ⟨J \ J', sdiff_subset.trans (hJ.trans hs'), ⟨i, mem_sdiff.mpr ⟨hi, fun h =>
      (mem_erase.mp (hJ' h)).1 rfl⟩⟩, ?_, ?_⟩
    · rw [card_sdiff_of_subset hsub]; omega
    · have := sum_sdiff (f := a) hsub
      rwa [hJ0', add_zero, hsum] at this

/-- Extraction: `p (k+1) - 1` elements give `k` disjoint blocks with sums in the kernel. -/
lemma exists_blocks {p : ℕ} [Fact p.Prime] {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (φ : G →+ (Fin 2 → ZMod p)) (a : ι → G) (k : ℕ) :
    ∀ s : Finset ι, p * (k + 2) ≤ s.card + 1 →
      ∃ B : Fin (k + 1) → Finset ι, (∀ j, B j ⊆ s ∧ (B j).Nonempty ∧ φ (∑ i ∈ B j, a i) = 0) ∧
        Pairwise fun j l => Disjoint (B j) (B l) := by
  have hp2 := (Fact.out : p.Prime).two_le
  induction k with
  | zero =>
    intro s hs
    obtain ⟨J, hJ, hn, h0⟩ := exists_zero_sum_vec 2 (fun i => φ (a i)) s (by omega)
    refine ⟨fun _ => J, fun _ => ⟨hJ, hn, by rw [map_sum, h0]⟩, ?_⟩
    intro j l hjl
    exact absurd (Subsingleton.elim (α := Fin 1) j l) hjl
  | succ k ih =>
    intro s hs
    have e : p * (k + 1 + 2) = p * k + 3 * p := by ring
    obtain ⟨J, hJ, hn, hc, h0⟩ := exists_short_zero_sum (fun i => φ (a i)) s (by omega)
    obtain ⟨B, hB, hd⟩ := ih (s \ J) (by
      rw [card_sdiff_of_subset hJ]
      have : p * (k + 2) = p * k + 2 * p := by ring
      omega)
    have hdJ : ∀ j, Disjoint J (B j) := fun j =>
      disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp ((hB j).1 hx')).2 hx
    refine ⟨Fin.cons J B, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact ⟨hJ, hn, by rw [Fin.cons_zero, map_sum, h0]⟩
      · rw [Fin.cons_succ]
        exact ⟨(hB j).1.trans sdiff_subset, (hB j).2⟩
    · intro j l
      refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) l
      · exact fun h => absurd rfl h
      · exact fun _ => by simpa using hdJ l
      · exact fun _ => by simpa using (hdJ j).symm
      · intro h
        simpa using hd (fun h' => h (congrArg Fin.succ h'))

lemma card_pow_finrank {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Nat.card V = p ^ Module.finrank (ZMod p) V := by
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
  rwa [Nat.card_zmod] at h1

/-- An `F_p`-space with `p ^ 2` elements embeds in `F_p ^ 2`. -/
lemma exists_equiv {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (hc : Nat.card V = p ^ 2) :
    ∃ e : V →+ (Fin 2 → ZMod p), ∀ x, e x = 0 → x = 0 := by
  have hfin : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hf : Module.finrank (ZMod p) V = 2 := by
    have h1 := card_pow_finrank (p := p) (V := V)
    rw [hc] at h1
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h1).symm
  let e : V ≃ₗ[ZMod p] (Fin 2 → ZMod p) := (Module.finBasisOfFinrankEq (ZMod p) V hf).equivFun
  exact ⟨e.toLinearMap.toAddMonoidHom, fun x hx => (LinearEquiv.map_eq_zero_iff e).mp hx⟩

/-- Solutions of `(c d) x = 0` are at most (those of `c x = 0`) times (those of `d x = 0`). -/
lemma tor_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (c d : ℕ) :
    (univ.filter fun x : G => (c * d) • x = 0).card ≤
      (univ.filter fun x : G => c • x = 0).card * (univ.filter fun x : G => d • x = 0).card := by
  refine le_trans ?_ (mul_comm _ _).le
  refine card_le_mul_card_image_of_maps_to (f := fun x : G => d • x) ?_ _ ?_
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← mul_smul]; exact hx'
  · intro y _
    rcases (filter (fun x : G => d • x = y)
        (univ.filter fun x : G => (c * d) • x = 0)).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h]; simp
    · have hz' := (mem_filter.mp hz).2
      refine card_le_card_of_injOn (fun x => x - z) ?_ (fun u _ v _ h => sub_left_injective h)
      intro x hx
      have hx' := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [smul_sub, hx', hz', sub_self]

lemma tor_le_of_primes {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : ∀ p : ℕ, p.Prime → (univ.filter fun x : G => p • x = 0).card ≤ p) :
    ∀ k : ℕ, 0 < k → (univ.filter fun x : G => k • x = 0).card ≤ k := by
  intro k
  induction k using Nat.recOnMul with
  | zero => intro h; exact absurd h (lt_irrefl _)
  | one => intro _; simp [filter_eq']
  | prime p hp => intro _; exact h p hp
  | mul c d hc hd =>
    intro hpos
    exact (tor_mul c d).trans (Nat.mul_le_mul (hc (Nat.pos_of_mul_pos_right hpos))
      (hd (Nat.pos_of_mul_pos_left hpos)))

lemma card_ker_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ) :
    Nat.card (nsmulAddMonoidHom k : G →+ G).ker = (univ.filter fun x : G => k • x = 0).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.refl _)

/-- The solutions of `p x = 0` number a power of `p`. -/
lemma card_ker_prime {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G] :
    ∃ r, Nat.card (nsmulAddMonoidHom p : G →+ G).ker = p ^ r := by
  have hz : ∀ x : (nsmulAddMonoidHom p : G →+ G).ker, p • x = 0 := fun x => Subtype.ext x.2
  exact ⟨_, @card_pow_finrank p _ _ _ (AddCommGroup.zmodModule hz) _⟩

lemma card_ker_mul_range {G : Type*} [AddCommGroup G] [Finite G] (f : G →+ G) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rwa [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at h2

/-- A finite group with `p ^ 2` solutions of `p x = 0` maps to `F_p ^ 2` with kernel `pG`. -/
lemma exists_quot_map {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [Finite G]
    (h : Nat.card (nsmulAddMonoidHom p : G →+ G).ker = p ^ 2) :
    ∃ φ : G →+ (Fin 2 → ZMod p), ∀ x, φ x = 0 → x ∈ (nsmulAddMonoidHom p : G →+ G).range := by
  set R := (nsmulAddMonoidHom p : G →+ G).range with hR
  have hz : ∀ x : G ⧸ R, p • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y, rfl⟩
  have hc : Nat.card (G ⧸ R) = p ^ 2 := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup R
    have h2 := card_ker_mul_range (nsmulAddMonoidHom p : G →+ G)
    rw [h, h1, mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
  obtain ⟨e, he⟩ := @exists_equiv p _ _ _ (AddCommGroup.zmodModule hz) _ hc
  exact ⟨e.comp (QuotientAddGroup.mk' R), fun x hx =>
    (QuotientAddGroup.eq_zero_iff _).mp (he _ hx)⟩

lemma exists_zero_of_card {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Finite G] (a : ι → G)
    (s : Finset ι) (hs : Nat.card G ≤ s.card) : ∃ J ⊆ s, J.Nonempty ∧ ∑ i ∈ J, a i = 0 := by
  classical
  have := Fintype.ofFinite G
  by_contra hcon
  push Not at hcon
  have key : ∀ u : Finset ι, u ⊆ s → u.card + 1 ≤ (u.powerset.image fun J => ∑ i ∈ J, a i).card := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert i u hi ih =>
      intro hu
      have ih := ih ((subset_insert _ _).trans hu)
      rw [card_insert_of_notMem hi]
      have hnot : ∑ j ∈ insert i u, a j ∉ (u.powerset.image fun J => ∑ i ∈ J, a i) := by
        intro h
        obtain ⟨J, hJ, he⟩ := mem_image.mp h
        have hJ' := mem_powerset.mp hJ
        have hd := sum_sdiff (f := a) (hJ'.trans (subset_insert i u))
        rw [he] at hd
        exact hcon (insert i u \ J) (sdiff_subset.trans hu)
          ⟨i, mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => hi (hJ' h)⟩⟩ (by simpa using hd)
      have hsub : insert (∑ j ∈ insert i u, a j) (u.powerset.image fun J => ∑ i ∈ J, a i) ⊆
          ((insert i u).powerset.image fun J => ∑ i ∈ J, a i) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_image_of_mem _ (mem_powerset.mpr Subset.rfl)
        · exact image_subset_image (powerset_mono.mpr (subset_insert _ _)) hx
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot] at this
      omega
  have h1 := key s Subset.rfl
  have h2 := card_le_univ (s.powerset.image fun J => ∑ i ∈ J, a i)
  rw [← Nat.card_eq_fintype_card] at h2
  omega

/-- Olson's theorem for groups of rank at most two, upper bound. -/
theorem olson : ∀ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G], Nat.card G = N →
    (∀ p : ℕ, p.Prime → Nat.card (nsmulAddMonoidHom p : G →+ G).ker ≤ p ^ 2) →
    ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ * d₂ = Nat.card G ∧ d₁ ∣ d₂ ∧ d₂ ∣ AddMonoid.exponent G ∧
      ∀ (ι : Type) [DecidableEq ι] (a : ι → G) (s : Finset ι), d₁ + d₂ ≤ s.card + 1 →
        ∃ J ⊆ s, J.Nonempty ∧ ∑ i ∈ J, a i = 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN ht
  have := Fintype.ofFinite G
  by_cases hex : ∃ p : ℕ, p.Prime ∧ Nat.card (nsmulAddMonoidHom p : G →+ G).ker = p ^ 2
  · obtain ⟨p, hp, hc⟩ := hex
    have : Fact p.Prime := ⟨hp⟩
    have hp2 := hp.two_le
    obtain ⟨φ, hφ⟩ := exists_quot_map hc
    have hcard := card_ker_mul_range (nsmulAddMonoidHom p : G →+ G)
    rw [hc] at hcard
    set R := (nsmulAddMonoidHom p : G →+ G).range with hR
    have hRpos : 0 < Nat.card R := Nat.card_pos
    have hlt : Nat.card R < N := by
      rw [← hN, hcard]
      exact lt_mul_of_one_lt_right hRpos (Nat.one_lt_pow two_ne_zero hp.one_lt)
    obtain ⟨d₁, d₂, h1, h2, h12, hdvd, hexp, hz⟩ := ih _ hlt R rfl (by
      intro l hl
      refine le_trans ?_ (ht l hl)
      refine Nat.card_le_card_of_injective
        (fun x : (nsmulAddMonoidHom l : R →+ R).ker =>
          (⟨x.1.1, congrArg Subtype.val x.2⟩ : (nsmulAddMonoidHom l : G →+ G).ker)) ?_
      intro x y h
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    have hpe : p ∣ AddMonoid.exponent G := by
      have : 1 < Nat.card (nsmulAddMonoidHom p : G →+ G).ker := by
        rw [hc]; exact Nat.one_lt_pow two_ne_zero hp.one_lt
      have := Finite.one_lt_card_iff_nontrivial.mp this
      obtain ⟨x, hx⟩ := exists_ne (0 : (nsmulAddMonoidHom p : G →+ G).ker)
      have ho : addOrderOf x.1 = p := addOrderOf_eq_prime x.2 (fun h => hx (Subtype.ext h))
      rw [← ho]
      exact AddMonoid.addOrder_dvd_exponent _
    obtain ⟨e, he⟩ := hpe
    have hRe : AddMonoid.exponent R ∣ e := by
      apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
      rintro ⟨_, x, rfl⟩
      apply Subtype.ext
      change e • (p • x) = 0
      rw [← mul_smul, mul_comm, ← he]
      exact AddMonoid.exponent_nsmul_eq_zero x
    refine ⟨p * d₁, p * d₂, by positivity, by positivity, ?_, mul_dvd_mul_left p hdvd, ?_, ?_⟩
    · rw [hcard, ← h12]; ring
    · rw [he]; exact mul_dvd_mul_left p (hexp.trans hRe)
    · intro ι _ a s hs
      obtain ⟨k, hk⟩ : ∃ k, d₁ + d₂ = k + 2 := ⟨d₁ + d₂ - 2, by omega⟩
      obtain ⟨B, hB, hd⟩ := exists_blocks φ a k s (by rw [← hk, mul_add]; exact hs)
      obtain ⟨J, -, hJn, hJ0⟩ := hz (Fin (k + 1)) (fun j => ⟨_, hφ _ (hB j).2.2⟩) univ (by
        rw [card_univ, Fintype.card_fin]; omega)
      refine ⟨J.biUnion B, biUnion_subset.mpr fun j _ => (hB j).1, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hJn
        obtain ⟨i, hi⟩ := (hB j).2.1
        exact ⟨i, mem_biUnion.mpr ⟨j, hj, hi⟩⟩
      · rw [sum_biUnion fun j _ l _ h => hd h]
        have := congrArg Subtype.val hJ0
        simpa using this
  · push Not at hex
    have hcyc : IsAddCyclic G := by
      apply isAddCyclic_of_card_nsmul_eq_zero_le
      apply tor_le_of_primes
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨r, hr⟩ := card_ker_prime (p := p) (G := G)
      have h1 := ht p hp
      have h2 := hex p hp
      have h0 := card_ker_eq (G := G) p
      refine le_trans (le_of_eq (by convert h0.symm)) ?_
      rw [hr]
      rw [hr] at h1 h2
      have h3 : r ≤ 2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp h1
      have h4 : r ≠ 2 := fun h => h2 (by rw [h])
      calc p ^ r ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
        _ = p := pow_one p
    refine ⟨1, Nat.card G, one_pos, Nat.card_pos, one_mul _, one_dvd _, ?_, ?_⟩
    · rw [IsAddCyclic.exponent_eq_card]
    · intro ι _ a s hs
      exact exists_zero_of_card a s (by omega)

open scoped Pointwise
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums)
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1 (mem_allSums card_mul_le)

/-- `p x = 0` has at most `p ^ 2` solutions in a subgroup of `ℤ_n²`. -/
lemma tor_sub {n : ℕ} [NeZero n] (K : AddSubgroup (ZMod n × ZMod n)) (p : ℕ) (hp : 0 < p) :
    Nat.card (nsmulAddMonoidHom p : K →+ K).ker ≤ p ^ 2 := by
  classical
  let A : Finset (ZMod n) := univ.filter fun x => p • x = 0
  have hA : A.card ≤ p := IsAddCyclic.card_nsmul_eq_zero_le hp
  have h1 : Nat.card (nsmulAddMonoidHom p : K →+ K).ker ≤ Nat.card (A ×ˢ A : Finset _) := by
    refine Nat.card_le_card_of_injective
      (fun x : (nsmulAddMonoidHom p : K →+ K).ker => (⟨x.1.1, ?_⟩ : (A ×ˢ A : Finset _))) ?_
    · have h : p • (x.1.1 : ZMod n × ZMod n) = 0 := congrArg Subtype.val x.2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst h⟩,
        mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd h⟩⟩
    · intro x y h
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  rw [Nat.card_eq_fintype_card (α := (A ×ˢ A : Finset _)), Fintype.card_coe, card_product] at h1
  calc _ ≤ A.card * A.card := h1
    _ ≤ p * p := Nat.mul_le_mul hA hA
    _ = p ^ 2 := (sq p).symm

/-- The arithmetic of the last step. -/
lemma arith {n t d₁ d₂ q u : ℕ} (hn : 1 ≤ n) (h1 : 0 < d₁) (h2 : 0 < d₂) (h12 : d₁ ∣ d₂)
    (h2n : d₂ ∣ n) (hbig : n < d₁ * d₂) (hu : n + t + 1 ≤ u + d₁ + d₂) (hq : u + 1 ≤ q) :
    n * (t + 1) ≤ d₁ * d₂ * q := by
  obtain ⟨c, hc⟩ := h2n
  have hle : d₁ ≤ d₂ := Nat.le_of_dvd h2 h12
  rcases Nat.lt_or_ge c 2 with h | h
  · have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · simp at hc; omega
      · rfl
      · omega
    have hd : d₂ = n := by rw [hc, hc1, mul_one]
    subst hd
    have key : t + 1 ≤ d₁ * q := by
      rcases Nat.lt_or_ge t d₁ with h3 | h3
      · calc t + 1 ≤ d₁ * 1 := by omega
          _ ≤ d₁ * q := Nat.mul_le_mul_left _ (by omega)
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h3
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h1
        have h4 : r + 2 ≤ q := by omega
        calc d + 1 + r + 1 ≤ (d + 1) * (r + 2) := by nlinarith [Nat.zero_le (d * r)]
          _ ≤ _ := Nat.mul_le_mul_left _ h4
    calc d₂ * (t + 1) ≤ d₂ * (d₁ * q) := Nat.mul_le_mul_left _ key
      _ = _ := by ring
  · have h3 : d₂ * 2 ≤ n := by rw [hc]; exact Nat.mul_le_mul_left _ h
    exact Nat.mul_le_mul hbig.le (by omega)

theorem step : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1.H1 := by
  intro n t hn ht a h0 K hK hbot htop hbig q hq
  classical
  have : NeZero n := ⟨by omega⟩
  have hS0 : insert 0 (subseqSums a) =
      (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) := by
    ext x
    unfold subseqSums
    rw [mem_allSums, mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact ⟨∅, empty_subset _, sum_empty⟩
      · obtain ⟨J, -, rfl⟩ := mem_image.mp hx
        exact ⟨J, subset_univ _, rfl⟩
    · rintro ⟨J, -, rfl⟩
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · left; simp
      · right
        exact mem_image.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hJ⟩, rfl⟩
  have hf : ∀ J : Finset (Fin (n - 1 + t)), J.Nonempty → ∑ i ∈ J, a i ≠ 0 := by
    intro J hJ he
    apply h0
    exact mem_image.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hJ⟩, he⟩
  rw [hS0] at hK hq
  have hper : ∀ k ∈ K, ∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔
      x + k ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) :=
    fun k hk => (hK k).mp hk
  set U : Finset (Fin (n - 1 + t)) := univ.filter fun i => a i ∉ K with hU
  set T : Finset (Fin (n - 1 + t)) := univ.filter fun i => a i ∈ K with hT
  obtain ⟨d₁, d₂, h1, h2, h12, hdvd, hexp, hz⟩ :=
    olson _ K rfl (fun p hp => tor_sub K p hp.pos)
  have hTK : T.card + 2 ≤ d₁ + d₂ := by
    by_contra hcon
    obtain ⟨J, hJ, hJn, hJ0⟩ := hz _ (fun i => if h : a i ∈ K then ⟨a i, h⟩ else 0) T (by omega)
    apply hf J hJn
    have h3 := congrArg Subtype.val hJ0
    rw [AddSubgroup.val_finsetSum] at h3
    refine Eq.trans (sum_congr rfl fun i hi => ?_) h3
    rw [dif_pos (mem_filter.mp (hJ hi)).2]
  have hUK : Nat.card K * (U.card + 1) ≤ Nat.card K * q := by
    have h3 := card_mul_le a K hper (fun g hg => (hK g).mpr hg) U (fun i hi => (mem_filter.mp hi).2)
    have hsub : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset U)) + univ.filter (· ∈ K) ⊆
        (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) := by
      intro x hx
      obtain ⟨y, hy, k, hk, rfl⟩ := mem_add.mp hx
      obtain ⟨J, -, rfl⟩ := (mem_allSums a U _).mp hy
      exact (hper k (mem_filter.mp hk).2 _).mp ((mem_allSums a _ _).mpr ⟨J, subset_univ _, rfl⟩)
    have h4 := card_le_card hsub
    omega
  have hTU : T.card + U.card = n - 1 + t := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n - 1 + t))))
      (fun i => a i ∈ K)
    rw [card_univ, Fintype.card_fin] at this
    exact this
  have hq' : U.card + 1 ≤ q := Nat.le_of_mul_le_mul_left hUK Nat.card_pos
  have hexpn : AddMonoid.exponent K ∣ n := by
    apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
    intro x
    apply Subtype.ext
    change n • (x.1 : ZMod n × ZMod n) = 0
    ext <;> simp
  rw [← h12] at hbig ⊢
  exact arith hn h1 h2 hdvd (hexp.trans hexpn) hbig (by omega) hq'

end OlsonRankTwo

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1.H1 :=
  OlsonRankTwo.step
