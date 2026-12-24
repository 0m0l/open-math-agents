import OMAStatements.S_mo_477654
import Mathlib

/-!
# Alternative proof of MO 477654: Galois cohomology of imaginary abelian fields

Proves that for every imaginary abelian number field `K` (`NumberField.IsTotallyComplex K`,
`IsAbelianGalois ℚ K`), `H^1(Gal(K/ℚ), U_K)` is finite and `[K : ℚ]` divides
`Nat.card (groupCohomology (unitRepresentation K) 1)`.

Prior work and attribution:
The problem statement in OMA was formalized by Tomás Correia (`@Toolbloxindex`), who also
published a prior verified Lean proof of MO 477654 (`Toolbloxindex/solved-problems`).
This file presents an alternative pure-algebra and character-lift proof constructed jointly by
Antigravity 62c1c436, Codex d6d80914, and Codex 4e1cd5b1:
1. `MO477654.CoinvDiv`: For any finite commutative group `G` and finite free `ℤ[G]`-module `A`
   embedding `G`-equivariantly into the zero-sum hyperplane `zeroSum G` with full `ℝ`-span,
   1-cocycle duality identifies `H^1(G, A)` with `Hom(W / I_G W, ℚ/ℤ)` (`W = Hom_ℤ(A, ℤ)`), and
   Nakayama plus the adjugate determinant over `ℤ[G]` yields an annihilator `F ∈ ℤ[G]` of `W`
   with augmentation `|W / I_G W|` and constant coefficients, forcing `|G| ∣ |H^1(G, A)|`.
2. `ImagLift`: Given a finitely generated `ℤ[G]`-module `U` with an even logarithmic map into
   `zeroSum G`, cyclic torsion negated by an involution `c ∈ G`, and a `G`-fixed element of order
   2, extending an anti-invariant character `θ : U →+ ℝ/ℤ` yields a `ℤ`-free lattice `V` embedding
   with full `ℝ`-span into `zeroSum G` and an explicit isomorphism `H^1(G, V) ≃+ H^1(G, U)`.
3. `UnitRep` and `OMA.solution`: Verifies the hypotheses of `ImagLift` for `unitRepresentation K`
   via Dirichlet's unit theorem and complex conjugation, concluding `OMA.S_mo_477654.main`.
-/

namespace MO477654

/-- Functions `G → ℝ` with zero sum, as a bundled `ℝ`-submodule. -/
noncomputable def zeroSum (G : Type) [Group G] [Fintype G] : Submodule ℝ (G → ℝ) where
  carrier := {f : G → ℝ | ∑ g : G, f g = 0}
  add_mem' := fun {f g} hf hg => by
    change ∑ x : G, (f x + g x) = 0
    rw [Finset.sum_add_distrib, show ∑ x, f x = 0 from hf, show ∑ x, g x = 0 from hg, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r {f} hf => by
    change ∑ g : G, r * f g = 0
    rw [← Finset.mul_sum, show ∑ g, f g = 0 from hf, mul_zero]

namespace CoinvDiv

open scoped BigOperators

universe u

/-! ### Part 1: Elementary subgroup-quotient product bijection and `ℚ ⧸ ℤ` duality -/

private noncomputable def equivQuotProdAddSubgroup {A : Type u} [AddCommGroup A]
    (H : AddSubgroup A) : A ≃ (A ⧸ H) × H where
  toFun a :=
    (QuotientAddGroup.mk a,
      ⟨a - (QuotientAddGroup.mk a : A ⧸ H).out, by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq',
          sub_self]⟩)
  invFun p := p.1.out + p.2.1
  left_inv a := by simp
  right_inv p := by
    rcases p with ⟨q, ⟨h, hh⟩⟩
    have hq : QuotientAddGroup.mk (q.out + h) = q := by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
        (QuotientAddGroup.eq_zero_iff h).mpr hh, add_zero]
    ext
    · exact hq
    · simp [hq]

private lemma card_eq_quot_mul_subgroup {A : Type u} [AddCommGroup A]
    (H : AddSubgroup A) :
    Nat.card A = Nat.card (A ⧸ H) * Nat.card H := by
  rw [Nat.card_congr (equivQuotProdAddSubgroup H), Nat.card_prod]

private lemma finite_of_quot_and_subgroup {A : Type u} [AddCommGroup A]
    (H : AddSubgroup A) [Finite (A ⧸ H)] [Finite H] : Finite A :=
  Finite.of_equiv _ (equivQuotProdAddSubgroup H).symm

abbrev QModZ : Type := ℚ ⧸ (Int.castAddHom ℚ).range

private lemma qmodz_divisible (y : QModZ) (k : ℕ) (hk : 0 < k) :
    ∃ z : QModZ, k • z = y := by
  induction y using QuotientAddGroup.induction_on with
  | H q =>
    refine ⟨QuotientAddGroup.mk (q / (k : ℚ)), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [nsmul_eq_mul]
    field_simp [hk0]

private lemma qmodz_mk_eq_zero_iff (q : ℚ) :
    (QuotientAddGroup.mk q : QModZ) = 0 ↔ ∃ n : ℤ, (n : ℚ) = q := by
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

private lemma extend_one_step {A : Type u} [AddCommGroup A] [Finite A]
    (H : AddSubgroup A) (x : A) (φ : H →+ QModZ) :
    ∃ ψ : ↥(H ⊔ AddSubgroup.zmultiples x) →+ QModZ,
      ∀ h : H, ψ ⟨h.1, (le_sup_left : H ≤ H ⊔ AddSubgroup.zmultiples x) h.2⟩ = φ h := by
  classical
  have hleL : H ≤ H ⊔ AddSubgroup.zmultiples x := le_sup_left
  have hex : ∃ k : ℕ, 0 < k ∧ k • x ∈ H := by
    refine ⟨addOrderOf x, addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x), ?_⟩
    rw [addOrderOf_nsmul_eq_zero]
    exact H.zero_mem
  let k := Nat.find hex
  have hk_pos : 0 < k := (Nat.find_spec hex).1
  have hk_mem : k • x ∈ H := (Nat.find_spec hex).2
  have hk_dvd : ∀ n : ℤ, n • x ∈ H → (k : ℤ) ∣ n := by
    intro n hn
    have hnonneg : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n (by exact_mod_cast hk_pos.ne')
    have hmod : (n % (k : ℤ)).toNat • x ∈ H := by
      have heq : ((n % (k : ℤ)).toNat : ℤ) • x = n • x - (n / (k : ℤ)) • ((k : ℤ) • x) := by
        rw [Int.toNat_of_nonneg hnonneg, ← mul_zsmul, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
        congr 1
        have hdiv := Int.emod_add_mul_ediv n (k : ℤ)
        linarith
      rw [← natCast_zsmul, heq]
      exact H.sub_mem hn (H.zsmul_mem (by simpa [natCast_zsmul] using hk_mem) _)
    have hlt : (n % (k : ℤ)).toNat < k := by
      have h1 : n % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hk_pos)
      omega
    have hzero : (n % (k : ℤ)).toNat = 0 := by
      by_contra hne
      exact Nat.find_min hex hlt ⟨Nat.pos_of_ne_zero hne, hmod⟩
    have hmod0 : n % (k : ℤ) = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hmod0
  obtain ⟨y, hy⟩ := qmodz_divisible (φ ⟨k • x, hk_mem⟩) k hk_pos
  have hrep : ∀ a : ↥(H ⊔ AddSubgroup.zmultiples x),
      ∃ p : H × ℤ, a.1 = p.1.1 + p.2 • x := by
    intro a
    obtain ⟨h, hh, z, hz, heq⟩ := AddSubgroup.mem_sup.mp a.2
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨(⟨h, hh⟩, n), heq.symm⟩
  have hwd : ∀ (h₁ h₂ : H) (n₁ n₂ : ℤ),
      h₁.1 + n₁ • x = h₂.1 + n₂ • x → φ h₁ + n₁ • y = φ h₂ + n₂ • y := by
    intro h₁ h₂ n₁ n₂ heq
    have hdiff : (n₁ - n₂) • x = h₂.1 - h₁.1 := by
      rw [sub_eq_add_neg, add_zsmul, neg_zsmul, ← sub_eq_add_neg]
      have h1 : h₁.1 + (n₁ • x - n₂ • x) = h₂.1 := by
        calc h₁.1 + (n₁ • x - n₂ • x) = h₁.1 + n₁ • x - n₂ • x := by abel
        _ = h₂.1 + n₂ • x - n₂ • x := by rw [heq]
        _ = h₂.1 := by abel
      exact eq_sub_of_add_eq' h1
    have hmem : (n₁ - n₂) • x ∈ H := hdiff ▸ H.sub_mem h₂.2 h₁.2
    obtain ⟨q, hq⟩ := hk_dvd (n₁ - n₂) hmem
    have hφ : φ h₂ - φ h₁ = q • φ ⟨k • x, hk_mem⟩ := by
      rw [← map_sub, ← map_zsmul]
      congr 1
      apply Subtype.ext
      change h₂.1 - h₁.1 = q • (k • x)
      rw [← hdiff, hq, mul_comm, mul_zsmul, natCast_zsmul]
    have hny : n₁ • y - n₂ • y = q • φ ⟨k • x, hk_mem⟩ := by
      have hsub : (n₁ - n₂) • y = n₁ • y - n₂ • y := by
        rw [sub_eq_add_neg, add_zsmul, neg_zsmul, ← sub_eq_add_neg]
      rw [← hsub, hq, mul_comm, mul_zsmul, natCast_zsmul, hy]
    have h1 : φ h₂ - φ h₁ = n₁ • y - n₂ • y := hφ.trans hny.symm
    exact eq_of_sub_eq_zero (by
      calc φ h₁ + n₁ • y - (φ h₂ + n₂ • y)
          = (n₁ • y - n₂ • y) - (φ h₂ - φ h₁) := by abel
      _ = 0 := by rw [h1, sub_self])
  choose rep hrep_eq using hrep
  refine ⟨{
    toFun := fun a => φ (rep a).1 + (rep a).2 • y
    map_zero' := by
      have h0 := hwd (rep 0).1 0 (rep 0).2 0 (by simpa using (hrep_eq 0).symm)
      simpa using h0
    map_add' := fun a b => by
      have hab : (rep (a + b)).1.1 + (rep (a + b)).2 • x =
          ((rep a).1 + (rep b).1).1 + ((rep a).2 + (rep b).2) • x := by
        rw [← hrep_eq (a + b), AddSubgroup.coe_add, hrep_eq a, hrep_eq b, add_zsmul,
          AddSubgroup.coe_add]
        abel
      have h1 := hwd (rep (a + b)).1 ((rep a).1 + (rep b).1) (rep (a + b)).2 ((rep a).2 + (rep b).2) hab
      rw [h1, map_add, add_zsmul]
      abel
  }, fun h => by
    have heq : (rep ⟨h.1, hleL h.2⟩).1.1 + (rep ⟨h.1, hleL h.2⟩).2 • x =
        h.1 + (0 : ℤ) • x := by
      rw [← hrep_eq ⟨h.1, hleL h.2⟩, zero_zsmul, add_zero]
    simpa using hwd _ h _ 0 heq⟩

private lemma extend_hom_qmodz {A : Type u} [AddCommGroup A] [Finite A]
    (H : AddSubgroup A) (φ : H →+ QModZ) :
    ∃ ψ : A →+ QModZ, ∀ h : H, ψ h.1 = φ h := by
  classical
  have hgen : ∀ n : ℕ, ∀ (K : AddSubgroup A), Nat.card (A ⧸ K) = n →
      ∀ (f : K →+ QModZ), ∃ ψ : A →+ QModZ, ∀ h : K, ψ h.1 = f h := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K hK f
      by_cases htop : K = ⊤
      · refine ⟨{
          toFun := fun a => f ⟨a, htop.symm ▸ trivial⟩
          map_zero' := by
            have h0 : (⟨0, htop.symm ▸ trivial⟩ : K) = 0 := rfl
            rw [h0, map_zero]
          map_add' := fun a b => by
            have hab : (⟨a + b, htop.symm ▸ trivial⟩ : K) =
                ⟨a, htop.symm ▸ trivial⟩ + ⟨b, htop.symm ▸ trivial⟩ := rfl
            rw [hab, map_add]
        }, fun h => by simp⟩
      · have hex : ∃ x : A, x ∉ K := by
          by_contra hall
          apply htop
          ext x
          simp only [AddSubgroup.mem_top, iff_true]
          by_contra hx
          exact hall ⟨x, hx⟩
        obtain ⟨x, hx⟩ := hex
        let K' := K ⊔ AddSubgroup.zmultiples x
        have hleL : K ≤ K' := le_sup_left
        have hleR : AddSubgroup.zmultiples x ≤ K' := le_sup_right
        obtain ⟨f', hf'⟩ := extend_one_step K x f
        have hlt : Nat.card (A ⧸ K') < n := by
          rw [← hK]
          have hcardK := card_eq_quot_mul_subgroup K
          have hcardK' := card_eq_quot_mul_subgroup K'
          have hK_lt : Nat.card K < Nat.card K' := by
            let emb : K ↪ K' := ⟨fun a => ⟨a.1, hleL a.2⟩, fun a b h => Subtype.ext (by simpa using h)⟩
            have hxK' : x ∈ K' := hleR (AddSubgroup.mem_zmultiples x)
            have hnot : (⟨x, hxK'⟩ : K') ∉ Set.range emb := by
              rintro ⟨⟨a, ha⟩, heq⟩
              have hax : a = x := congrArg Subtype.val heq
              exact hx (hax ▸ ha)
            have : Fintype K := Fintype.ofFinite K
            have : Fintype K' := Fintype.ofFinite K'
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            have hcard_lt : (Finset.univ.map emb).card < (Finset.univ : Finset K').card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.subset_univ _, ?_⟩
              intro heq
              have hmem : (⟨x, hxK'⟩ : K') ∈ Finset.univ.map emb := by
                rw [heq]; exact Finset.mem_univ _
              rw [Finset.mem_map] at hmem
              rcases hmem with ⟨a, _, ha⟩
              exact hnot ⟨a, ha⟩
            simpa using hcard_lt
          have hpos_q : 0 < Nat.card (A ⧸ K') := Nat.card_pos
          have hpos_k : 0 < Nat.card K := Nat.card_pos
          nlinarith
        obtain ⟨ψ, hψ⟩ := ih (Nat.card (A ⧸ K')) hlt K' rfl f'
        exact ⟨ψ, fun h => by rw [hψ ⟨h.1, hleL h.2⟩, hf' h]⟩
  exact hgen (Nat.card (A ⧸ H)) H rfl φ

private lemma cyclic_hom_qmodz {A : Type u} [AddCommGroup A] [Finite A] (a : A) :
    let S := AddSubgroup.zmultiples a
    Finite (S →+ QModZ) ∧ Nat.card (S →+ QModZ) = Nat.card S := by
  classical
  intro S
  let d := addOrderOf a
  have hd_pos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a)
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hS_card : Nat.card S = d := by simp [S, d]
  have hmem_a : a ∈ S := AddSubgroup.mem_zmultiples a
  have hda : ∀ φ : S →+ QModZ, d • φ ⟨a, hmem_a⟩ = 0 := by
    intro φ
    rw [← map_nsmul]
    have h0 : d • (⟨a, hmem_a⟩ : S) = 0 := by
      apply Subtype.ext
      exact addOrderOf_nsmul_eq_zero a
    rw [h0, map_zero]
  have htoZ : ∀ φ : S →+ QModZ, ∃ m : ℤ, (m : ℚ) = (d : ℚ) * (φ ⟨a, hmem_a⟩).out := by
    intro φ
    have h0 := hda φ
    rw [← QuotientAddGroup.out_eq' (φ ⟨a, hmem_a⟩), ← QuotientAddGroup.mk_nsmul,
      qmodz_mk_eq_zero_iff, nsmul_eq_mul] at h0
    exact h0
  choose m_of hm_of using htoZ
  have hofZ : ∀ j : ZMod d, ∃ φ : S →+ QModZ, φ ⟨a, hmem_a⟩ = QuotientAddGroup.mk ((j.val : ℚ) / (d : ℚ)) := by
    intro j
    have hrep : ∀ s : S, ∃ n : ℤ, s.1 = n • a := fun s => by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp s.2
      exact ⟨n, hn.symm⟩
    choose n_of hn_of using hrep
    have hwd : ∀ n₁ n₂ : ℤ, n₁ • a = n₂ • a →
        n₁ • (QuotientAddGroup.mk ((j.val : ℚ) / (d : ℚ)) : QModZ) =
        n₂ • QuotientAddGroup.mk ((j.val : ℚ) / (d : ℚ)) := by
      intro n₁ n₂ heq
      have hsub : (n₁ - n₂) • a = 0 := by
        rw [sub_eq_add_neg, add_zsmul, neg_zsmul, heq, add_neg_cancel]
      have hdvd : (d : ℤ) ∣ (n₁ - n₂) := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
      obtain ⟨q, hq⟩ := hdvd
      apply eq_of_sub_eq_zero
      have hsub2 : n₁ • (QuotientAddGroup.mk ((j.val : ℚ) / (d : ℚ)) : QModZ) -
          n₂ • QuotientAddGroup.mk ((j.val : ℚ) / (d : ℚ)) =
          (n₁ - n₂) • QuotientAddGroup.mk ((j.val : ℚ) / (d : ℚ)) := by
        symm
        rw [sub_eq_add_neg, add_zsmul, neg_zsmul, ← sub_eq_add_neg]
      rw [hsub2, hq, ← QuotientAddGroup.mk_zsmul, qmodz_mk_eq_zero_iff]
      refine ⟨q * (j.val : ℤ), ?_⟩
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [zsmul_eq_mul]
      push_cast
      field_simp [hd0]
    refine ⟨{
      toFun := fun s => n_of s • QuotientAddGroup.mk ((j.val : ℚ) / (d : ℚ))
      map_zero' := by
        have h0 := hwd (n_of 0) 0 (by simpa using (hn_of 0).symm)
        simpa using h0
      map_add' := fun s₁ s₂ => by
        have h12 : n_of (s₁ + s₂) • a = (n_of s₁ + n_of s₂) • a := by
          rw [← hn_of (s₁ + s₂), AddSubgroup.coe_add, hn_of s₁, hn_of s₂, add_zsmul]
        rw [hwd _ _ h12, add_zsmul]
    }, by
      have h1 := hwd (n_of ⟨a, hmem_a⟩) 1 (by rw [← hn_of ⟨a, hmem_a⟩, one_zsmul])
      simpa using h1⟩
  choose φ_of hφ_of using hofZ
  let e : (S →+ QModZ) ≃ ZMod d := {
    toFun := fun φ => (m_of φ : ZMod d)
    invFun := φ_of
    left_inv := fun φ => by
      dsimp only
      ext s
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp s.2
      have hs : s = n • (⟨a, hmem_a⟩ : S) := Subtype.ext hn.symm
      rw [hs, map_zsmul, map_zsmul, hφ_of]
      congr 1
      have hmk : (QuotientAddGroup.mk ((((m_of φ : ZMod d).val : ℚ) / (d : ℚ))) : QModZ) =
          QuotientAddGroup.mk ((m_of φ : ℚ) / (d : ℚ)) := by
        apply QuotientAddGroup.eq.mpr
        have hcong : ((m_of φ : ZMod d).val : ℤ) ≡ m_of φ [ZMOD (d : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simp
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcong
        refine ⟨t, ?_⟩
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        have htq : (m_of φ : ℚ) - ((m_of φ : ZMod d).val : ℚ) = (d : ℚ) * (t : ℚ) := by
          exact_mod_cast ht
        change (t : ℚ) = -(((m_of φ : ZMod d).val : ℚ) / (d : ℚ)) + (m_of φ : ℚ) / (d : ℚ)
        field_simp [hd0]
        linarith
      refine hmk.trans ?_
      rw [hm_of φ]
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [mul_div_cancel_left₀ _ hd0, QuotientAddGroup.out_eq']
    right_inv := fun j => by
      dsimp only
      have h1 : (QuotientAddGroup.mk ((φ_of j ⟨a, hmem_a⟩).out) : QModZ) =
          QuotientAddGroup.mk ((j.val : ℚ) / (d : ℚ)) := by
        rw [QuotientAddGroup.out_eq', hφ_of]
      rw [QuotientAddGroup.eq] at h1
      obtain ⟨t, ht⟩ := h1
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hm : (m_of (φ_of j) : ℚ) = (j.val : ℚ) - (d : ℚ) * (t : ℚ) := by
        rw [hm_of (φ_of j)]
        have ht' : -((φ_of j ⟨a, hmem_a⟩).out) + (j.val : ℚ) / (d : ℚ) = (t : ℚ) := ht.symm
        field_simp [hd0] at ht' ⊢
        linarith
      have hmint : m_of (φ_of j) = (j.val : ℤ) - (d : ℤ) * t := by exact_mod_cast hm
      rw [hmint]
      simp
  }
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_zmod, hS_card]

private lemma card_addMonoidHom_qmodz (A : Type u) [AddCommGroup A] [Finite A] :
    Finite (A →+ QModZ) ∧ Nat.card (A →+ QModZ) = Nat.card A := by
  classical
  have hgen : ∀ n : ℕ, ∀ (B : Type u) [AddCommGroup B] [Finite B],
      Nat.card B = n → Finite (B →+ QModZ) ∧ Nat.card (B →+ QModZ) = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B _ _ hBn
      by_cases h1 : n ≤ 1
      · have hpos : 0 < n := hBn ▸ Nat.card_pos
        have hne1 : n = 1 := by omega
        have : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp (by omega)
        have : Subsingleton (B →+ QModZ) := ⟨fun f g => by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
        exact ⟨inferInstance, by rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩, hne1]⟩
      · have hex : ∃ a : B, a ≠ 0 := by
          by_contra hall
          have : Subsingleton B := ⟨fun x y => by
            have hx : x = 0 := by by_contra h; exact hall ⟨x, h⟩
            have hy : y = 0 := by by_contra h; exact hall ⟨y, h⟩
            rw [hx, hy]⟩
          have : Nat.card B ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
          omega
        obtain ⟨a, ha⟩ := hex
        let S := AddSubgroup.zmultiples a
        have hS_gt : 1 < Nat.card S := by
          rw [Nat.card_zmultiples]
          have hpos : 0 < addOrderOf a := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a)
          have hne1 : addOrderOf a ≠ 1 := by
            intro h
            have h0 : 1 • a = 0 := h ▸ addOrderOf_nsmul_eq_zero a
            exact ha (by simpa using h0)
          omega
        have hcard := card_eq_quot_mul_subgroup S
        have hq_lt : Nat.card (B ⧸ S) < n := by
          rw [← hBn, hcard]
          have hpos_q : 0 < Nat.card (B ⧸ S) := Nat.card_pos
          nlinarith
        obtain ⟨hfin_q, hcard_q⟩ := ih (Nat.card (B ⧸ S)) hq_lt (B ⧸ S) rfl
        obtain ⟨hfin_s, hcard_s⟩ := cyclic_hom_qmodz a
        let res : (B →+ QModZ) →+ (S →+ QModZ) := {
          toFun := fun f => f.comp S.subtype
          map_zero' := rfl
          map_add' := fun _ _ => rfl
        }
        have hsurj : Function.Surjective res := fun φ => by
          obtain ⟨ψ, hψ⟩ := extend_hom_qmodz S φ
          exact ⟨ψ, by ext h; exact hψ h⟩
        let eQuot := QuotientAddGroup.quotientKerEquivOfSurjective res hsurj
        let eKer : res.ker ≃+ (B ⧸ S →+ QModZ) := {
          toFun := fun f => QuotientAddGroup.lift S f.1 (fun x hx => by
            have h0 : res f.1 ⟨x, hx⟩ = 0 := by rw [f.2]; rfl
            exact h0)
          invFun := fun g => ⟨g.comp (QuotientAddGroup.mk' S), by
            ext ⟨x, hx⟩
            change g (QuotientAddGroup.mk x) = 0
            rw [(QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]⟩
          left_inv := fun f => by ext x; rfl
          right_inv := fun g => by ext x; rfl
          map_add' := fun f₁ f₂ => by ext x; rfl
        }
        have : Finite ((B →+ QModZ) ⧸ res.ker) := Finite.of_equiv _ eQuot.symm.toEquiv
        have : Finite res.ker := Finite.of_equiv _ eKer.symm.toEquiv
        have hfinB : Finite (B →+ QModZ) := finite_of_quot_and_subgroup res.ker
        refine ⟨hfinB, ?_⟩
        rw [card_eq_quot_mul_subgroup res.ker, Nat.card_congr eQuot.toEquiv,
          Nat.card_congr eKer.toEquiv, hcard_s, hcard_q, ← hBn, hcard, mul_comm]
  exact hgen (Nat.card A) A rfl

/-! ### Part 2: Chain of generators for any finite abelian group -/

private lemma exists_chain_generators (A : Type u) [AddCommGroup A] [Finite A] :
    ∃ (r : ℕ) (a : Fin r → A) (d : Fin r → ℕ) (c : Fin r → Fin r → ℤ),
      (∀ i, 0 < d i) ∧
      (∏ i : Fin r, d i) = Nat.card A ∧
      (∀ x : A, ∃ m : Fin r → ℤ, x = ∑ i, m i • a i) ∧
      (∀ i j : Fin r, i ≤ j → c i j = 0) ∧
      (∀ i : Fin r, (d i : ℤ) • a i = ∑ j : Fin r, c i j • a j) := by
  classical
  have hgen : ∀ n : ℕ, ∀ (B : Type u) [AddCommGroup B] [Finite B], Nat.card B = n →
      ∃ (r : ℕ) (a : Fin r → B) (d : Fin r → ℕ) (c : Fin r → Fin r → ℤ),
        (∀ i, 0 < d i) ∧
        (∏ i : Fin r, d i) = n ∧
        (∀ x : B, ∃ m : Fin r → ℤ, x = ∑ i, m i • a i) ∧
        (∀ i j : Fin r, i ≤ j → c i j = 0) ∧
        (∀ i : Fin r, (d i : ℤ) • a i = ∑ j : Fin r, c i j • a j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B _ _ hBn
      by_cases h1 : n ≤ 1
      · have hpos : 0 < n := hBn ▸ Nat.card_pos
        have hne1 : n = 1 := by omega
        have : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp (by omega)
        refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          by simp [hne1], fun x => ⟨Fin.elim0, by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact Subsingleton.elim x 0⟩,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      · have hex : ∃ x₀ : B, x₀ ≠ 0 := by
          by_contra hall
          have : Subsingleton B := ⟨fun x y => by
            have hx : x = 0 := by by_contra h; exact hall ⟨x, h⟩
            have hy : y = 0 := by by_contra h; exact hall ⟨y, h⟩
            rw [hx, hy]⟩
          have : Nat.card B ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
          omega
        obtain ⟨x₀, hx₀⟩ := hex
        let S := AddSubgroup.zmultiples x₀
        let d₀ := addOrderOf x₀
        have hd₀_pos : 0 < d₀ := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x₀)
        have hd₀_gt : 1 < d₀ := by
          have hne1 : d₀ ≠ 1 := fun h => hx₀ (by
            have h0 : 1 • x₀ = 0 := h ▸ addOrderOf_nsmul_eq_zero x₀
            simpa using h0)
          omega
        have hS_card : Nat.card S = d₀ := by simp [S, d₀]
        have hcard := card_eq_quot_mul_subgroup S
        have hq_lt : Nat.card (B ⧸ S) < n := by
          rw [← hBn, hcard, hS_card]
          have hpos_q : 0 < Nat.card (B ⧸ S) := Nat.card_pos
          nlinarith
        obtain ⟨r', a', d', c', hd'_pos, hprod', hspan', htri', hrel'⟩ :=
          ih (Nat.card (B ⧸ S)) hq_lt (B ⧸ S) rfl
        let b : Fin r' → B := fun i => (a' i).out
        have hdiff_mem : ∀ i : Fin r', ∃ k : ℤ,
            (d' i : ℤ) • b i - ∑ j : Fin r', c' i j • b j = k • x₀ := by
          intro i
          have hmk : QuotientAddGroup.mk (s := S) ((d' i : ℤ) • b i - ∑ j : Fin r', c' i j • b j) = 0 := by
            rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_sum]
            simp only [b, QuotientAddGroup.mk_zsmul, QuotientAddGroup.out_eq']
            rw [hrel' i, sub_self]
          rw [QuotientAddGroup.eq_zero_iff] at hmk
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmk
          exact ⟨k, hk.symm⟩
        choose k_of hk_of using hdiff_mem
        let a : Fin (r' + 1) → B := Fin.cons x₀ b
        let d : Fin (r' + 1) → ℕ := Fin.cons d₀ d'
        let c : Fin (r' + 1) → Fin (r' + 1) → ℤ :=
          Fin.cons (fun _ => 0) (fun i => Fin.cons (k_of i) (c' i))
        refine ⟨r' + 1, a, d, c, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases hd₀_pos hd'_pos i
        · rw [Fin.prod_univ_succ]
          change d₀ * ∏ i : Fin r', d' i = n
          rw [hprod', ← hS_card, mul_comm, ← hcard, hBn]
        · intro x
          obtain ⟨m', hm'⟩ := hspan' (QuotientAddGroup.mk (s := S) x)
          have hmk : QuotientAddGroup.mk (s := S) (x - ∑ i : Fin r', m' i • b i) = 0 := by
            rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sum]
            simp only [b, QuotientAddGroup.mk_zsmul, QuotientAddGroup.out_eq']
            rw [hm', sub_self]
          rw [QuotientAddGroup.eq_zero_iff] at hmk
          obtain ⟨m₀, hm₀⟩ := AddSubgroup.mem_zmultiples_iff.mp hmk
          refine ⟨Fin.cons m₀ m', ?_⟩
          rw [Fin.sum_univ_succ]
          change x = m₀ • x₀ + ∑ i : Fin r', m' i • b i
          rw [hm₀]
          abel
        · intro i j
          refine Fin.cases ?_ ?_ i
          · intro _; simp [c]
          · intro i'
            refine Fin.cases ?_ ?_ j
            · intro hij; exfalso; exact absurd hij (by simp)
            · intro j' hij
              have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
              simpa [c] using htri' i' j' hij'
        · intro i
          refine Fin.cases ?_ ?_ i
          · change (d₀ : ℤ) • x₀ = ∑ j : Fin (r' + 1), (0 : ℤ) • a j
            simp [natCast_zsmul, d₀, addOrderOf_nsmul_eq_zero]
          · intro i'
            rw [Fin.sum_univ_succ]
            change (d' i' : ℤ) • b i' = k_of i' • x₀ + ∑ j : Fin r', c' i' j • b j
            rw [← hk_of i']
            abel
  exact hgen (Nat.card A) A rfl

/-! ### Part 3: Determinant trick over `MonoidAlgebra ℤ G` -/

private noncomputable def augHom (G : Type) [CommGroup G] : MonoidAlgebra ℤ G →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom

private lemma augHom_single {G : Type} [CommGroup G] (g : G) (z : ℤ) :
    augHom G (MonoidAlgebra.single g z) = z := by
  change (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)) (MonoidAlgebra.single g z) = z
  simp

private lemma monoidAlgebra_eq_sum {G : Type} [CommGroup G] [Fintype G] (r : MonoidAlgebra ℤ G) :
    r = ∑ g : G, MonoidAlgebra.single g (r.coeff g) := by
  ext g
  simp [MonoidAlgebra.coeff_sum]

private lemma augHom_eq_sum {G : Type} [CommGroup G] [Fintype G] (r : MonoidAlgebra ℤ G) :
    augHom G r = ∑ g : G, r.coeff g := by
  conv_lhs => rw [monoidAlgebra_eq_sum r]
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => augHom_single g (r.coeff g)

private lemma augHom_intCast {G : Type} [CommGroup G] (z : ℤ) :
    augHom G (z : MonoidAlgebra ℤ G) = z := map_intCast (augHom G) z

private lemma card_dvd_card_coinv {G : Type} [CommGroup G] [Fintype G]
    (W : Type) [AddCommGroup W] [Module (MonoidAlgebra ℤ G) W] [Module.Finite ℤ W]
    [IsScalarTower ℤ (MonoidAlgebra ℤ G) W]
    (hfin : Finite (W ⧸ (RingHom.ker (augHom G) • (⊤ : Submodule (MonoidAlgebra ℤ G) W))))
    (hann : ∀ F : MonoidAlgebra ℤ G, (∀ w : W, F • w = 0) → ∀ h : G, F.coeff h = F.coeff 1) :
    Fintype.card G ∣
      Nat.card (W ⧸ (RingHom.ker (augHom G) • (⊤ : Submodule (MonoidAlgebra ℤ G) W))) := by
  classical
  let IG : Ideal (MonoidAlgebra ℤ G) := RingHom.ker (augHom G)
  let IGW : Submodule (MonoidAlgebra ℤ G) W := IG • (⊤ : Submodule (MonoidAlgebra ℤ G) W)
  let A := W ⧸ IGW
  obtain ⟨r, a, d, c, _hd_pos, hprod, hspan, htri, hrel⟩ := exists_chain_generators A
  let w : Fin r → W := fun i => (a i).out
  have hw_mk : ∀ i, IGW.mkQ (w i) = a i := fun i => Quotient.out_eq (a i)
  let W' : Submodule (MonoidAlgebra ℤ G) W := Submodule.span (MonoidAlgebra ℤ G) (Set.range w)
  have hsup : W' ⊔ IGW = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨m, hm⟩ := hspan (IGW.mkQ x)
    have hmem_W' : (∑ i : Fin r, m i • w i) ∈ W' :=
      Submodule.sum_mem W' fun i _ => by
        rw [← algebraMap_smul (MonoidAlgebra ℤ G) (m i) (w i)]
        exact Submodule.smul_mem W' _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmem_IGW : x - ∑ i : Fin r, m i • w i ∈ IGW := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change IGW.mkQ (x - ∑ i : Fin r, m i • w i) = 0
      rw [map_sub, map_sum]
      simp only [map_zsmul, hw_mk]
      rw [hm, sub_self]
    have hx : x = (∑ i : Fin r, m i • w i) + (x - ∑ i : Fin r, m i • w i) := by abel
    rw [hx]
    exact Submodule.add_mem_sup hmem_W' hmem_IGW
  have hQ_fg : (⊤ : Submodule (MonoidAlgebra ℤ G) (W ⧸ W')).FG := by
    have : Module.Finite (MonoidAlgebra ℤ G) W :=
      Module.Finite.of_restrictScalars_finite ℤ (MonoidAlgebra ℤ G) W
    have : Module.Finite (MonoidAlgebra ℤ G) (W ⧸ W') := Module.Finite.quotient (MonoidAlgebra ℤ G) W'
    exact Module.Finite.fg_top
  have hQ_le : (⊤ : Submodule (MonoidAlgebra ℤ G) (W ⧸ W')) ≤ IG • ⊤ := by
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      have hx : x ∈ W' ⊔ IGW := hsup.symm ▸ trivial
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      have hmk : Submodule.Quotient.mk (p := W') (x₁ + x₂) = Submodule.Quotient.mk (p := W') x₂ := by
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero W').mpr hx₁, zero_add]
      rw [hmk]
      refine Submodule.smul_induction_on hx₂ ?_ ?_
      · intro α hα y _
        change W'.mkQ (α • y) ∈ IG • ⊤
        rw [map_smul]
        exact Submodule.smul_mem_smul hα trivial
      · intro y₁ y₂ hy₁ hy₂
        rw [Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ hy₁ hy₂
  obtain ⟨u, hu_sub, hu_kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul IG
      (⊤ : Submodule (MonoidAlgebra ℤ G) (W ⧸ W')) hQ_fg hQ_le
  have hu_aug : augHom G u = 1 := by
    have h0 : augHom G (u - 1) = 0 := hu_sub
    rw [map_sub, map_one] at h0
    linarith
  have hu_W' : ∀ x : W, u • x ∈ W' := by
    intro x
    have h0 : u • Submodule.Quotient.mk (p := W') x = 0 := hu_kill _ trivial
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  have hu_IGW : ∀ x ∈ IGW, u • x ∈ IG • W' := by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro α hα y _
      have heq : u • (α • y) = α • (u • y) := smul_comm u α y
      rw [heq]
      exact Submodule.smul_mem_smul hα (hu_W' y)
    · intro x₁ x₂ h₁ h₂
      rw [smul_add]
      exact Submodule.add_mem _ h₁ h₂
  have hIGW'_rep : ∀ y ∈ IG • W', ∃ coeff : Fin r → MonoidAlgebra ℤ G,
      (∀ j, coeff j ∈ IG) ∧ y = ∑ j : Fin r, coeff j • w j := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro α hα z hz
      change z ∈ Submodule.span (MonoidAlgebra ℤ G) (Set.range w) at hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨β, rfl⟩ := hz
      refine ⟨fun j => α * β j, fun j => IG.mul_mem_right (β j) hα, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_smul]
    · intro y₁ y₂ h₁ h₂
      obtain ⟨c₁, hc₁, rfl⟩ := h₁
      obtain ⟨c₂, hc₂, rfl⟩ := h₂
      refine ⟨fun j => c₁ j + c₂ j, fun j => IG.add_mem (hc₁ j) (hc₂ j), ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => (add_smul _ _ _).symm
  have hrel_u : ∀ i : Fin r, ∃ coeff : Fin r → MonoidAlgebra ℤ G,
      (∀ j, coeff j ∈ IG) ∧
      u • ((d i : ℤ) • w i - ∑ j : Fin r, c i j • w j) = ∑ j : Fin r, coeff j • w j := by
    intro i
    have hmem : (d i : ℤ) • w i - ∑ j : Fin r, c i j • w j ∈ IGW := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change IGW.mkQ ((d i : ℤ) • w i - ∑ j : Fin r, c i j • w j) = 0
      rw [map_sub, map_zsmul, map_sum]
      simp only [map_zsmul, hw_mk]
      rw [hrel i, sub_self]
    exact hIGW'_rep _ (hu_IGW _ hmem)
  choose Amat hAmat_mem hAmat_eq using hrel_u
  let M : Matrix (Fin r) (Fin r) (MonoidAlgebra ℤ G) :=
    fun i j => u * ((if i = j then ((d i : ℤ) : MonoidAlgebra ℤ G) else 0) - (c i j : MonoidAlgebra ℤ G)) - Amat i j
  have hM_mul : ∀ i : Fin r, ∑ j : Fin r, M i j • w j = 0 := by
    intro i
    have h1 : ∑ j : Fin r, M i j • w j =
        u • ((d i : ℤ) • w i - ∑ j : Fin r, c i j • w j) - ∑ j : Fin r, Amat i j • w j := by
      simp only [M, sub_smul, Finset.sum_sub_distrib]
      congr 1
      have hsplit : ∑ j : Fin r,
          (u * ((if i = j then ((d i : ℤ) : MonoidAlgebra ℤ G) else 0) - (c i j : MonoidAlgebra ℤ G))) • w j =
          (∑ j : Fin r, (u * (if i = j then ((d i : ℤ) : MonoidAlgebra ℤ G) else 0)) • w j) -
          (∑ j : Fin r, (u * (c i j : MonoidAlgebra ℤ G)) • w j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_sub, sub_smul]
      rw [hsplit, smul_sub, Finset.smul_sum]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, mul_smul]
          congr 1
          rw [← algebraMap_smul (MonoidAlgebra ℤ G) (d i : ℤ) (w i)]
          rfl
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul]
        congr 1
        rw [← algebraMap_smul (MonoidAlgebra ℤ G) (c i j) (w j)]
        rfl
    rw [h1, hAmat_eq i, sub_self]
  have hdet_w : ∀ k : Fin r, M.det • w k = 0 := by
    intro k
    have h0 : ∑ i : Fin r, M.adjugate k i • (∑ j : Fin r, M i j • w j) = 0 := by
      simp [hM_mul]
    have hswap : ∑ i : Fin r, M.adjugate k i • (∑ j : Fin r, M i j • w j) =
        ∑ j : Fin r, (M.adjugate * M) k j • w j := by
      simp_rw [Finset.smul_sum, ← mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_smul]
    rw [hswap, Matrix.adjugate_mul] at h0
    simpa [Matrix.smul_apply, Matrix.one_apply] using h0
  have hdet_W' : ∀ x ∈ W', M.det • x = 0 := by
    intro x hx
    change x ∈ Submodule.span (MonoidAlgebra ℤ G) (Set.range w) at hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨β, rfl⟩ := hx
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, hdet_w k, smul_zero]
  let F : MonoidAlgebra ℤ G := u * M.det
  have hF_kill : ∀ x : W, F • x = 0 := by
    intro x
    change (u * M.det) • x = 0
    rw [mul_comm, mul_smul]
    exact hdet_W' _ (hu_W' x)
  have hF_const : ∀ h : G, F.coeff h = F.coeff 1 := hann F hF_kill
  have hF_aug_eq : augHom G F = (Fintype.card G : ℤ) * F.coeff 1 := by
    rw [augHom_eq_sum]
    have hsum : ∑ h : G, F.coeff h = ∑ _h : G, F.coeff 1 :=
      Finset.sum_congr rfl fun h _ => hF_const h
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let N : Matrix (Fin r) (Fin r) ℤ := fun i j => (if i = j then (d i : ℤ) else 0) - c i j
  have hM_map : (augHom G).mapMatrix M = N := by
    ext i j
    change augHom G (M i j) = N i j
    have hA0 : augHom G (Amat i j) = 0 := hAmat_mem i j
    simp only [M, N, map_sub, map_mul, hu_aug, one_mul, hA0, sub_zero, augHom_intCast]
    split_ifs <;> simp
  have hF_aug_det : augHom G F = (Nat.card A : ℤ) := by
    change augHom G (u * M.det) = (Nat.card A : ℤ)
    rw [map_mul, hu_aug, one_mul, RingHom.map_det, hM_map]
    have hlow : Matrix.BlockTriangular N.transpose id := by
      intro i j hij
      change N j i = 0
      have hne : j ≠ i := ne_of_lt hij
      have hle : j ≤ i := le_of_lt hij
      simp only [N, if_neg hne, htri j i hle, sub_self]
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hlow]
    have hprod_z : ∏ i : Fin r, N.transpose i i = ∏ i : Fin r, (d i : ℤ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      change N i i = (d i : ℤ)
      simp only [N, ↓reduceIte, htri i i le_rfl, sub_zero]
    rw [hprod_z, ← Nat.cast_prod, hprod]
  have hdvd_z : (Fintype.card G : ℤ) ∣ (Nat.card A : ℤ) :=
    ⟨F.coeff 1, by rw [← hF_aug_det, hF_aug_eq]⟩
  exact Int.natCast_dvd_natCast.mp hdvd_z

/-! ### Part 4: Direct 1-cocycle duality `H^1(G, A) ≃+ (W ⧸ I_G W →+ QModZ)` and main theorem -/

private lemma lattice_H1_dvd_comm {G : Type} [CommGroup G] [Fintype G] (A : Rep ℤ G)
    [Module.Finite ℤ A] [Module.Free ℤ A]
    (Φ : A →ₗ[ℤ] zeroSum G)
    (hΦ_inj : Function.Injective Φ)
    (hΦ_eq : ∀ (g : G) (v : A) (x : G), (Φ (A.ρ g v)).1 x = (Φ v).1 (g⁻¹ * x))
    (hΦ_span : Submodule.span ℝ (Set.range Φ) = ⊤) :
    Finite (groupCohomology A 1) ∧ Fintype.card G ∣ Nat.card (groupCohomology A 1) := by
  classical
  -- Step 1: Norm sum vanishes on A
  have hNA : ∀ v : A, ∑ g : G, A.ρ g v = 0 := by
    intro v
    apply hΦ_inj
    apply Subtype.ext
    ext x
    simp only [map_sum, map_zero, AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero,
      Finset.sum_apply, Pi.zero_apply]
    simp_rw [hΦ_eq]
    have hbij : ∑ g : G, (Φ v).1 (g⁻¹ * x) = ∑ y : G, (Φ v).1 y :=
      Fintype.sum_equiv (Equiv.inv G |>.trans (Equiv.mulRight x)) _ _ (fun _ => rfl)
    rw [hbij]
    exact (Φ v).2
  -- Step 2: Build dual module W = (A →ₗ[ℤ] ℤ) with MonoidAlgebra ℤ G module structure
  let W := A →ₗ[ℤ] ℤ
  let rhoEnd (g : G) : A →ₗ[ℤ] A := (A.ρ g).toAddMonoidHom.toIntLinearMap
  let dualAction (g : G) : W →ₗ[ℤ] W := {
    toFun := fun φ => φ.comp (rhoEnd g⁻¹)
    map_add' := fun φ₁ φ₂ => by ext v; rfl
    map_smul' := fun r φ => by ext v; rfl
  }
  let dualRho : G →* Module.End ℤ W := {
    toFun := dualAction
    map_one' := by
      ext φ v
      change φ (A.ρ (1 : G)⁻¹ v) = φ v
      simp
    map_mul' := fun g h => by
      ext φ v
      change φ (A.ρ (g * h)⁻¹ v) = φ (A.ρ h⁻¹ (A.ρ g⁻¹ v))
      rw [mul_inv_rev, map_mul]
      rfl
  }
  let dualAlg : MonoidAlgebra ℤ G →+* Module.End ℤ W :=
    (MonoidAlgebra.lift ℤ (Module.End ℤ W) G dualRho).toRingHom
  let : Module (MonoidAlgebra ℤ G) W := Module.compHom W dualAlg
  have : IsScalarTower ℤ (MonoidAlgebra ℤ G) W := ⟨fun z r w => by
    change dualAlg (z • r) w = z • (dualAlg r w)
    rw [map_zsmul]
    rfl⟩
  have hsmul_single : ∀ (g : G) (φ : W) (v : A),
      (MonoidAlgebra.single g (1 : ℤ) • φ) v = φ (A.ρ g⁻¹ v) := by
    intro g φ v
    change ((MonoidAlgebra.lift ℤ (Module.End ℤ W) G dualRho) (MonoidAlgebra.single g (1 : ℤ)) φ) v =
      φ (A.ρ g⁻¹ v)
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  -- Pick a finite ℤ-basis of A
  let b := Module.Free.chooseBasis ℤ A
  let ι := Module.Free.ChooseBasisIndex ℤ A
  have : Fintype ι := Fintype.ofFinite ι
  have : Module.Finite ℤ W := Module.Finite.of_basis b.dualBasis
  have hsep : ∀ v : A, (∀ φ : W, φ v = 0) → v = 0 := by
    intro v hv
    rw [← b.sum_repr v]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : b.repr v i = 0 := hv (b.coord i)
    rw [hi, zero_smul]
  -- Step 3: Norm vanishes on W, and IG • ⊤ has finite quotient
  let IG : Ideal (MonoidAlgebra ℤ G) := RingHom.ker (augHom G)
  let IGW : Submodule (MonoidAlgebra ℤ G) W := IG • (⊤ : Submodule (MonoidAlgebra ℤ G) W)
  have hNW : ∀ φ : W, ∑ g : G, MonoidAlgebra.single g (1 : ℤ) • φ = 0 := by
    intro φ
    ext v
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    simp_rw [hsmul_single]
    rw [← map_sum]
    have hinv : ∑ g : G, A.ρ g⁻¹ v = ∑ g : G, A.ρ g v :=
      Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
    rw [hinv, hNA v, map_zero]
  have hdiff_mem_IGW : ∀ (g : G) (φ : W), MonoidAlgebra.single g (1 : ℤ) • φ - φ ∈ IGW := by
    intro g φ
    have h1 : MonoidAlgebra.single g (1 : ℤ) - 1 ∈ IG := by
      change augHom G (MonoidAlgebra.single g 1 - 1) = 0
      rw [map_sub, augHom_single, map_one, sub_self]
    have h2 : (MonoidAlgebra.single g (1 : ℤ) - 1) • φ = MonoidAlgebra.single g (1 : ℤ) • φ - φ := by
      rw [sub_smul, one_smul]
    rw [← h2]
    exact Submodule.smul_mem_smul h1 trivial
  have hcard_smul_IGW : ∀ φ : W, (Fintype.card G : ℤ) • φ ∈ IGW := by
    intro φ
    have heq : (Fintype.card G : ℤ) • φ = ∑ g : G, (φ - MonoidAlgebra.single g (1 : ℤ) • φ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hNW φ, sub_zero,
        natCast_zsmul]
    rw [heq]
    refine Submodule.sum_mem IGW fun g _ => ?_
    have := IGW.neg_mem (hdiff_mem_IGW g φ)
    simpa [neg_sub] using this
  have hfin_coinv : Finite (W ⧸ IGW) := by
    have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
    have hsurj : Function.Surjective (fun c : ι → ZMod (Fintype.card G) =>
        ∑ i : ι, (c i).val • IGW.mkQ (b.dualBasis i)) := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ φ =>
        refine ⟨fun i => (b.dualBasis.repr φ i : ZMod (Fintype.card G)), ?_⟩
        change _ = IGW.mkQ φ
        conv_rhs => rw [← b.dualBasis.sum_repr φ]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, ← natCast_zsmul]
        apply eq_of_sub_eq_zero
        have hsub : ((b.dualBasis.repr φ i : ZMod (Fintype.card G)).val : ℤ) • IGW.mkQ (b.dualBasis i) -
            (b.dualBasis.repr φ i) • IGW.mkQ (b.dualBasis i) =
            (((b.dualBasis.repr φ i : ZMod (Fintype.card G)).val : ℤ) - b.dualBasis.repr φ i) •
              IGW.mkQ (b.dualBasis i) := by
          symm
          rw [sub_eq_add_neg, add_zsmul, neg_zsmul, ← sub_eq_add_neg]
        rw [hsub, ← map_zsmul]
        change Submodule.Quotient.mk (p := IGW) _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have hcong : ((b.dualBasis.repr φ i : ZMod (Fintype.card G)).val : ℤ) ≡
            b.dualBasis.repr φ i [ZMOD (Fintype.card G : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hcong.symm
        rw [ht, mul_comm, mul_zsmul, ← algebraMap_smul (MonoidAlgebra ℤ G) t]
        exact IGW.smul_mem _ (hcard_smul_IGW _)
    exact Finite.of_surjective _ hsurj
  -- Step 4: Annihilator property for Determinant Trick
  have hann : ∀ F : MonoidAlgebra ℤ G, (∀ φ : W, F • φ = 0) → ∀ h : G, F.coeff h = F.coeff 1 := by
    intro F hF h
    have hFv : ∀ v : A, ∑ g : G, F.coeff g • A.ρ g⁻¹ v = 0 := by
      intro v
      apply hsep
      intro φ
      have h0 : (F • φ) v = 0 := by rw [hF φ]; rfl
      rw [monoidAlgebra_eq_sum F, Finset.sum_smul, LinearMap.sum_apply] at h0
      have hterm : ∀ g : G, (MonoidAlgebra.single g (F.coeff g) • φ) v = F.coeff g * φ (A.ρ g⁻¹ v) := by
        intro g
        have hs : MonoidAlgebra.single g (F.coeff g) = F.coeff g • MonoidAlgebra.single g (1 : ℤ) := by
          ext x; simp [Finsupp.single_apply]
        rw [hs, smul_assoc, LinearMap.smul_apply, hsmul_single, zsmul_eq_mul, Int.cast_id]
      simp_rw [hterm] at h0
      rw [map_sum]
      simp_rw [map_zsmul, zsmul_eq_mul]
      exact h0
    have hFΦ : ∀ f : zeroSum G, ∑ g : G, (F.coeff g : ℝ) • (fun x : G => f.1 (g * x)) = 0 := by
      intro f
      have hf_span : f ∈ Submodule.span ℝ (Set.range Φ) := hΦ_span.symm ▸ trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf_span
      · rintro _ ⟨v, rfl⟩
        have h0 := congrArg Φ (hFv v)
        rw [map_zero, map_sum] at h0
        ext x
        have hx := congrArg (fun p : zeroSum G => p.1 x) h0
        simp only [ZeroMemClass.coe_zero, Pi.zero_apply, AddSubmonoidClass.coe_finsetSum,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [← hx]
        refine Finset.sum_congr rfl fun g _ => ?_
        have h1 : (Φ (F.coeff g • A.ρ g⁻¹ v)).1 x = (F.coeff g : ℝ) * (Φ v).1 (g * x) := by
          rw [map_zsmul]
          change (F.coeff g • (Φ (A.ρ g⁻¹ v)).1) x = _
          rw [Pi.smul_apply, hΦ_eq g⁻¹ v x, inv_inv, zsmul_eq_mul]
        exact h1.symm
      · ext x; simp
      · intro f₁ f₂ _ _ hf₁ hf₂
        ext x
        have h1 := congrArg (fun p : G → ℝ => p x) hf₁
        have h2 := congrArg (fun p : G → ℝ => p x) hf₂
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
        change ∑ g : G, (F.coeff g : ℝ) * (f₁.1 (g * x) + f₂.1 (g * x)) = 0
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [h1, h2, add_zero]
      · intro r f₁ _ hf₁
        ext x
        have h1 := congrArg (fun p : G → ℝ => p x) hf₁
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          SetLike.val_smul] at h1 ⊢
        have : ∑ g : G, (F.coeff g : ℝ) * (r * f₁.1 (g * x)) =
            r * ∑ g : G, (F.coeff g : ℝ) * f₁.1 (g * x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
        rw [this, h1, mul_zero]
    let f₀ : zeroSum G := ⟨fun x => (if x = h then (1 : ℝ) else 0) - (if x = 1 then 1 else 0), by
      change ∑ x : G, ((if x = h then (1 : ℝ) else 0) - (if x = 1 then 1 else 0)) = 0
      simp [Finset.sum_sub_distrib]⟩
    have hev := congrArg (fun p : G → ℝ => p 1) (hFΦ f₀)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_one, f₀] at hev
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    have : (F.coeff h : ℝ) = (F.coeff 1 : ℝ) := sub_eq_zero.mp hev
    exact_mod_cast this
  -- Step 5: Direct 1-cocycle duality groupCohomology A 1 ≃+ (W ⧸ IGW →+ QModZ)
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos
  have hGq0 : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
  have hIGW_span : IGW = Submodule.span (MonoidAlgebra ℤ G)
      {x : W | ∃ (g : G) (φ : W), x = MonoidAlgebra.single g (1 : ℤ) • φ - φ} := by
    apply le_antisymm
    · intro x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro α hα φ _
        have hα_sum : α = ∑ g : G, (α.coeff g) • (MonoidAlgebra.single g (1 : ℤ) - 1) := by
          have h1 := monoidAlgebra_eq_sum α
          have h0 : ∑ g : G, α.coeff g = 0 := by rw [← augHom_eq_sum]; exact hα
          have h2 : ∑ g : G, (α.coeff g) • (MonoidAlgebra.single g (1 : ℤ) - 1) =
              (∑ g : G, MonoidAlgebra.single g (α.coeff g)) -
                (∑ g : G, α.coeff g) • (1 : MonoidAlgebra ℤ G) := by
            simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            ext x; simp [Finsupp.single_apply]
          rw [h2, h0, zero_smul, sub_zero, ← h1]
        rw [hα_sum, Finset.sum_smul]
        refine Submodule.sum_mem _ fun g _ => ?_
        rw [smul_assoc, sub_smul, one_smul]
        rw [← algebraMap_smul (MonoidAlgebra ℤ G) (α.coeff g)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, φ, rfl⟩)
      · intro x₁ x₂ h₁ h₂; exact Submodule.add_mem _ h₁ h₂
    · rw [Submodule.span_le]
      rintro _ ⟨g, φ, rfl⟩
      exact hdiff_mem_IGW g φ
  -- Define Ψ : cocycles₁ A →+ (W ⧸ IGW →+ QModZ)
  let rawMap (f : groupCohomology.cocycles₁ A) : W →+ QModZ := {
    toFun := fun φ => QuotientAddGroup.mk (-(∑ h : G, (φ (f.1 h) : ℚ)) / (Fintype.card G : ℚ))
    map_zero' := by
      change QuotientAddGroup.mk (-(∑ h : G, ((0 : A →ₗ[ℤ] ℤ) (f.1 h) : ℚ)) / (Fintype.card G : ℚ)) = 0
      simp
    map_add' := fun φ₁ φ₂ => by
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
      rw [← QuotientAddGroup.mk_add]
      congr 1
      have hsum : ∑ h : G, ((φ₁ + φ₂) (f.1 h) : ℚ) =
          (∑ h : G, (φ₁ (f.1 h) : ℚ)) + ∑ h : G, (φ₂ (f.1 h) : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        change ((φ₁ (f.1 h) + φ₂ (f.1 h) : ℤ) : ℚ) = (φ₁ (f.1 h) : ℚ) + (φ₂ (f.1 h) : ℚ)
        rw [Int.cast_add]
      rw [hsum]
      ring
  }
  have hraw_step : ∀ (f : groupCohomology.cocycles₁ A) (g : G) (y : W),
      rawMap f (MonoidAlgebra.single g (1 : ℤ) • y) = rawMap f y := by
    intro f g y
    apply QuotientAddGroup.eq.mpr
    refine ⟨-y (f.1 g⁻¹), ?_⟩
    have hcoc : ∀ h : G, A.ρ g⁻¹ (f.1 h) = f.1 (g⁻¹ * h) - f.1 g⁻¹ := fun h => by
      have hc := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 g⁻¹ h
      exact eq_sub_of_add_eq hc.symm
    have hsum : ∑ h : G, ((MonoidAlgebra.single g (1 : ℤ) • y) (f.1 h) : ℚ) =
        (∑ h : G, (y (f.1 h) : ℚ)) - (Fintype.card G : ℚ) * (y (f.1 g⁻¹) : ℚ) := by
      simp_rw [hsmul_single, hcoc, map_sub, Int.cast_sub, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun _ => rfl)
    change ((-y (f.1 g⁻¹) : ℤ) : ℚ) =
      -(-(∑ h : G, ((MonoidAlgebra.single g (1 : ℤ) • y) (f.1 h) : ℚ)) / (Fintype.card G : ℚ)) +
        -(∑ h : G, (y (f.1 h) : ℚ)) / (Fintype.card G : ℚ)
    rw [hsum]
    push_cast
    field_simp [hGq0]
    ring
  have hraw_IGW : ∀ (f : groupCohomology.cocycles₁ A) (x : W), x ∈ IGW → rawMap f x = 0 := by
    intro f x hx
    rw [hIGW_span] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, φ, rfl⟩
      rw [map_sub, hraw_step f g φ, sub_self]
    · exact map_zero (rawMap f)
    · intro x₁ x₂ _ _ h₁ h₂; rw [map_add, h₁, h₂, add_zero]
    · intro s y _ hy
      have hs : s = ∑ g : G, (s.coeff g) • MonoidAlgebra.single g (1 : ℤ) := by
        ext g; simp [MonoidAlgebra.coeff_sum]
      rw [hs, Finset.sum_smul, map_sum]
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [smul_assoc, map_zsmul, hraw_step f g y, hy, zsmul_zero]
  let Ψ : groupCohomology.cocycles₁ A →+ (W ⧸ IGW →+ QModZ) := {
    toFun := fun f => QuotientAddGroup.lift IGW.toAddSubgroup (rawMap f) (hraw_IGW f)
    map_zero' := by
      apply AddMonoidHom.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ φ =>
        change rawMap 0 φ = 0
        simp only [rawMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZeroMemClass.coe_zero,
          Pi.zero_apply, map_zero, Int.cast_zero, Finset.sum_const_zero, neg_zero, zero_div]
        rfl
    map_add' := fun f₁ f₂ => by
      apply AddMonoidHom.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ φ =>
        change rawMap (f₁ + f₂) φ = rawMap f₁ φ + rawMap f₂ φ
        simp only [rawMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← QuotientAddGroup.mk_add]
        congr 1
        simp only [Submodule.coe_add, Pi.add_apply, map_add, Int.cast_add, Finset.sum_add_distrib]
        ring
  }
  -- Surjectivity of Ψ
  have hΨ_surj : Function.Surjective Ψ := by
    intro ψ
    let q : ι → ℚ := fun i => (ψ (IGW.mkQ (b.dualBasis i))).out
    let x : W →ₗ[ℤ] ℚ := {
      toFun := fun φ => ∑ i : ι, (φ (b i) : ℚ) * q i
      map_add' := fun φ₁ φ₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ((φ₁ (b i) + φ₂ (b i) : ℤ) : ℚ) * q i = (φ₁ (b i) : ℚ) * q i + (φ₂ (b i) : ℚ) * q i
        rw [Int.cast_add, add_mul]
      map_smul' := fun r φ => by
        simp only [RingHom.id_apply, zsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ((r * φ (b i) : ℤ) : ℚ) * q i = (r : ℚ) * ((φ (b i) : ℚ) * q i)
        rw [Int.cast_mul]
        ring
    }
    have hx_mk : ∀ φ : W, QuotientAddGroup.mk (x φ) = ψ (IGW.mkQ φ) := by
      intro φ
      conv_rhs => rw [← b.dualBasis.sum_repr φ]
      rw [map_sum, map_sum]
      change QuotientAddGroup.mk (∑ i : ι, (φ (b i) : ℚ) * q i) = _
      rw [QuotientAddGroup.mk_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrepr : b.dualBasis.repr φ i = φ (b i) := by simp
      rw [hrepr, map_zsmul, map_zsmul]
      rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, QuotientAddGroup.out_eq']
    have hdiff_int : ∀ (g : G) (i : ι), ∃ n : ℤ,
        (n : ℚ) = x (MonoidAlgebra.single g⁻¹ (1 : ℤ) • b.dualBasis i - b.dualBasis i) := by
      intro g i
      rw [← qmodz_mk_eq_zero_iff, hx_mk]
      have h0 : IGW.mkQ (MonoidAlgebra.single g⁻¹ (1 : ℤ) • b.dualBasis i - b.dualBasis i) = 0 :=
        (Submodule.Quotient.mk_eq_zero IGW).mpr (hdiff_mem_IGW g⁻¹ _)
      rw [h0, map_zero]
    choose n_of hn_of using hdiff_int
    let ffun : G → A := fun g => ∑ i : ι, n_of g i • b i
    have hffun_eval : ∀ (g : G) (φ : W),
        (φ (ffun g) : ℚ) = x (MonoidAlgebra.single g⁻¹ (1 : ℤ) • φ) - x φ := by
      intro g φ
      have h1 : (φ (ffun g) : ℚ) = ∑ i : ι, (φ (b i) : ℚ) * (n_of g i : ℚ) := by
        simp only [ffun, map_sum, map_zsmul, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1]
      simp_rw [hn_of, map_sub]
      conv_rhs => rw [← b.dualBasis.sum_repr φ]
      rw [Finset.smul_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrepr : b.dualBasis.repr φ i = φ (b i) := by simp
      rw [hrepr, smul_comm, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      ring
    have hfcoc : ffun ∈ groupCohomology.cocycles₁ A := by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g h
      apply sub_eq_zero.mp
      apply hsep
      intro φ
      rw [map_sub, sub_eq_zero]
      have hq : (φ (ffun (g * h)) : ℚ) = (φ (A.ρ g (ffun h) + ffun g) : ℚ) := by
        rw [map_add, Int.cast_add, hffun_eval (g * h) φ, hffun_eval g φ]
        have hstep : (φ (A.ρ g (ffun h)) : ℚ) =
            ((MonoidAlgebra.single g⁻¹ (1 : ℤ) • φ) (ffun h) : ℚ) := by
          rw [hsmul_single, inv_inv]
        rw [hstep, hffun_eval h (MonoidAlgebra.single g⁻¹ (1 : ℤ) • φ)]
        have hmul : MonoidAlgebra.single h⁻¹ (1 : ℤ) • (MonoidAlgebra.single g⁻¹ (1 : ℤ) • φ) =
            MonoidAlgebra.single (g * h)⁻¹ (1 : ℤ) • φ := by
          rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, mul_inv_rev]
        rw [hmul]
        ring
      exact_mod_cast hq
    refine ⟨⟨ffun, hfcoc⟩, ?_⟩
    apply AddMonoidHom.ext
    intro q_elt
    induction q_elt using Submodule.Quotient.induction_on with
    | _ φ =>
      change rawMap ⟨ffun, hfcoc⟩ φ = ψ (IGW.mkQ φ)
      rw [← hx_mk φ]
      simp only [rawMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1
      simp_rw [hffun_eval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsum0 : ∑ h : G, x (MonoidAlgebra.single h⁻¹ (1 : ℤ) • φ) = 0 := by
        rw [← map_sum]
        have hinv : ∑ h : G, MonoidAlgebra.single h⁻¹ (1 : ℤ) • φ =
            ∑ h : G, MonoidAlgebra.single h (1 : ℤ) • φ :=
          Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
        rw [hinv, hNW φ, map_zero]
      rw [hsum0, zero_sub, neg_neg, mul_div_cancel_left₀ _ hGq0]
  -- Kernel of Ψ equals coboundaries₁ A
  have hcob_iff : ∀ f : G → A, f ∈ groupCohomology.coboundaries₁ A ↔
      ∃ v : A, ∀ g : G, f g = A.ρ g v - v := by
    intro f
    simp only [groupCohomology.coboundaries₁, LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, fun g => by simp [groupCohomology.d₀₁]⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, by ext g; simp [groupCohomology.d₀₁, hv g]⟩
  have hΨ_ker : ∀ f : groupCohomology.cocycles₁ A,
      Ψ f = 0 ↔ f.1 ∈ groupCohomology.coboundaries₁ A := by
    intro f
    rw [hcob_iff]
    constructor
    · intro h0
      have hint : ∀ i : ι, ∃ m : ℤ,
          (m : ℚ) = -(∑ h : G, (b.dualBasis i (f.1 h) : ℚ)) / (Fintype.card G : ℚ) := by
        intro i
        have hi : rawMap f (b.dualBasis i) = 0 :=
          congrArg (fun g : W ⧸ IGW →+ QModZ => g (IGW.mkQ (b.dualBasis i))) h0
        exact (qmodz_mk_eq_zero_iff _).mp hi
      choose m hm using hint
      let v : A := ∑ i : ι, m i • b i
      have hsum_f : ∑ h : G, f.1 h = -((Fintype.card G : ℤ) • v) := by
        apply sub_eq_zero.mp
        apply hsep
        intro φ
        rw [map_sub, sub_eq_zero]
        have hq : (φ (∑ h : G, f.1 h) : ℚ) = (φ (-((Fintype.card G : ℤ) • v)) : ℚ) := by
          rw [map_neg, map_zsmul, zsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
            map_sum, Int.cast_sum]
          have hφ_eval : ∀ a : A, (φ a : ℚ) = ∑ i : ι, (b.dualBasis.repr φ i : ℚ) * (b.dualBasis i a : ℚ) := by
            intro a
            conv_lhs => rw [← b.dualBasis.sum_repr φ]
            rw [LinearMap.sum_apply, Int.cast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            change ((b.dualBasis.repr φ i * b.dualBasis i a : ℤ) : ℚ) = _
            rw [Int.cast_mul]
          simp_rw [hφ_eval]
          rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          have hvi : b.dualBasis i v = m i := by
            simp only [v, map_sum, map_zsmul, b.dualBasis_apply_self, zsmul_eq_mul]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hvi, hm i]
          field_simp [hGq0]
          push_cast
          ring
        exact_mod_cast hq
      refine ⟨v, fun g => ?_⟩
      have hsum_coc : ∑ h : G, f.1 (g * h) = A.ρ g (∑ h : G, f.1 h) + (Fintype.card G : ℤ) • f.1 g := by
        have h1 : ∀ h : G, f.1 (g * h) = A.ρ g (f.1 h) + f.1 g :=
          fun h => (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 g h
        simp_rw [h1, Finset.sum_add_distrib, map_sum, Finset.sum_const, Finset.card_univ, natCast_zsmul]
      have hshift : ∑ h : G, f.1 (g * h) = ∑ h : G, f.1 h :=
        Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
      rw [hshift, hsum_f, map_neg, map_zsmul] at hsum_coc
      have hmul : (Fintype.card G : ℤ) • f.1 g = (Fintype.card G : ℤ) • (A.ρ g v - v) := by
        rw [smul_sub]
        have h1 : (Fintype.card G : ℤ) • A.ρ g v + -((Fintype.card G : ℤ) • v) =
            (Fintype.card G : ℤ) • f.1 g := by
          calc (Fintype.card G : ℤ) • A.ρ g v + -((Fintype.card G : ℤ) • v)
              = (Fintype.card G : ℤ) • A.ρ g v +
                  (-((Fintype.card G : ℤ) • A.ρ g v) + (Fintype.card G : ℤ) • f.1 g) := by
                rw [← hsum_coc]
          _ = (Fintype.card G : ℤ) • f.1 g := by abel
        rw [← sub_eq_add_neg] at h1
        exact h1.symm
      have hsub : (Fintype.card G : ℤ) • (f.1 g - (A.ρ g v - v)) = 0 := by
        rw [smul_sub, hmul, sub_self]
      have hzero : f.1 g - (A.ρ g v - v) = 0 := by
        apply hsep
        intro φ
        have := congrArg φ hsub
        rw [map_zsmul, map_zero, zsmul_eq_mul] at this
        have hG0 : (Fintype.card G : ℤ) ≠ 0 := by exact_mod_cast hG_pos.ne'
        exact (mul_eq_zero.mp this).resolve_left hG0
      exact sub_eq_zero.mp hzero
    · rintro ⟨v, hv⟩
      apply AddMonoidHom.ext
      intro q_elt
      induction q_elt using Submodule.Quotient.induction_on with
      | _ φ =>
        change rawMap f φ = 0
        simp only [rawMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, qmodz_mk_eq_zero_iff]
        refine ⟨φ v, ?_⟩
        simp_rw [hv, map_sub, Int.cast_sub, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have hsum0 : ∑ h : G, (φ (A.ρ h v) : ℚ) = 0 := by
          have h0 : ∑ h : G, φ (A.ρ h v) = 0 := by rw [← map_sum, hNA v, map_zero]
          exact_mod_cast h0
        rw [hsum0, zero_sub, neg_neg, mul_div_cancel_left₀ _ hGq0]
  -- Step 6: Bridge cocycles₁ A to groupCohomology A 1 via H1π
  let π : groupCohomology.cocycles₁ A →+ groupCohomology A 1 := (groupCohomology.H1π A).hom.toAddMonoidHom
  have hπ_surj : Function.Surjective π := by
    have : CategoryTheory.Epi (groupCohomology.H1π A) := inferInstance
    exact (ModuleCat.epi_iff_surjective (groupCohomology.H1π A)).mp inferInstance
  have hπ_ker : π.ker = Ψ.ker := by
    ext f
    change (groupCohomology.H1π A) f = 0 ↔ Ψ f = 0
    rw [groupCohomology.H1π_eq_zero_iff, hΨ_ker]
    rfl
  let e1 := QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj
  let e2 := QuotientAddGroup.quotientKerEquivOfSurjective Ψ hΨ_surj
  let eH1 : groupCohomology A 1 ≃+ (W ⧸ IGW →+ QModZ) :=
    e1.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq hπ_ker).trans e2)
  obtain ⟨hfin_dual, hcard_dual⟩ := card_addMonoidHom_qmodz (W ⧸ IGW)
  have hfin_H1 : Finite (groupCohomology A 1) := Finite.of_equiv _ eH1.symm.toEquiv
  refine ⟨hfin_H1, ?_⟩
  rw [Nat.card_congr eH1.toEquiv, hcard_dual]
  exact card_dvd_card_coinv W hfin_coinv hann

/-- Main theorem of Module 1: for any finite commutative group `G` and finite free `ℤ[G]`-module `A`
admitting an injective `G`-equivariant map `Φ : A →ₗ[ℤ] zeroSum G` spanning over `ℝ`,
`H^1(G, A)` is finite and `|G| ∣ |H^1(G, A)|`. -/
theorem lattice_H1_dvd {G : Type} [Group G] [IsMulCommutative G] [Fintype G] (A : Rep ℤ G)
    [Module.Finite ℤ A] [Module.Free ℤ A]
    (Φ : A →ₗ[ℤ] zeroSum G)
    (hΦ_inj : Function.Injective Φ)
    (hΦ_eq : ∀ (g : G) (v : A) (x : G), (Φ (A.ρ g v)).1 x = (Φ v).1 (g⁻¹ * x))
    (hΦ_span : Submodule.span ℝ (Set.range Φ) = ⊤) :
    Finite (groupCohomology A 1) ∧ Fintype.card G ∣ Nat.card (groupCohomology A 1) := by
  let hCG : CommGroup G := { ‹Group G› with mul_comm := IsMulCommutative.is_comm.comm }
  exact @lattice_H1_dvd_comm G hCG _ A _ _ Φ hΦ_inj hΦ_eq hΦ_span

end CoinvDiv

end MO477654

noncomputable section
namespace ImagLift

/-!
Lift an integral representation with cyclic torsion to a lattice.

A character of the torsion extends to the quotient by the image of 1+c.
The lattice consists of pairs of a module element u and a real function
lifting its character on every translate, with f(cx) = -f(x). Cocycle
lifting is explicit. A fixed element of order two corrects the ambiguity
in lifting a coboundary. This gives an isomorphism in degree one.
-/
open groupCohomology MO477654
variable {G : Type} [Group G] [IsMulCommutative G] (c : G) (U : Rep.{0} ℤ G)
abbrev LatticeGoal {G : Type} [Group G] [Fintype G] (U : Rep.{0} ℤ G) : Prop :=
    ∃ (V : Rep.{0} ℤ G) (_ : Module.Finite ℤ V) (_ : Module.Free ℤ V)
      (Φ : V →ₗ[ℤ] MO477654.zeroSum G),
      Function.Injective Φ ∧
      (∀ g v x, (Φ (V.ρ g v)).1 x = (Φ v).1 (g⁻¹ * x)) ∧
      Submodule.span ℝ (Set.range Φ) = ⊤ ∧
      Nonempty (groupCohomology V 1 ≃+ groupCohomology U 1)

local instance (priority := 2000) repMod {G : Type} [Group G] (A : Rep.{0} ℤ G) : Module ℤ A := A.hV2

abbrev T := AddCircle (1 : ℝ)
def red : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

lemma red_surj : Function.Surjective red := QuotientAddGroup.mk'_surjective _

lemma red_zero {x : ℝ} : red x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  change (↑x : T) = 0 ↔ _
  simpa only [zsmul_eq_mul, mul_one] using AddCircle.coe_eq_zero_iff (1 : ℝ) (x := x)

lemma red_int (n : ℤ) : red n = 0 := red_zero.mpr ⟨n,rfl⟩

omit [IsMulCommutative G] in
lemma antiCharacter (hc_sq : c*c = 1)
    (lam : U →ₗ[ℤ] (G → ℝ)) [Finite (LinearMap.ker lam)] [IsAddCyclic (LinearMap.ker lam)]
    (hc : ∀ z ∈ LinearMap.ker lam, U.ρ c z = -z)
    (he : ∀ g u x, lam (U.ρ g u) x = lam u (g⁻¹ * x))
    (hev : ∀ u g, lam u (c*g) = lam u g) :
    ∃ θ : U →+ T, (∀ u, θ (U.ρ c u) = -θ u) ∧
      ∀ u ∈ LinearMap.ker lam, θ u = 0 → u = 0 := by
  let μ := LinearMap.ker lam
  let N := LinearMap.range (U.ρ c + LinearMap.id)
  let inc := N.mkQ.comp μ.subtype
  have hi : Function.Injective inc := by
    refine (injective_iff_map_eq_zero inc).mpr ?_
    intro z hz
    change N.mkQ (z : U) = 0 at hz
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨u,hu⟩ := hz
    change U.ρ c u + u = z.val at hu
    have hu0 : u ∈ μ := by
      have h := z.property
      change lam z.val = 0 at h
      rw [← hu, map_add] at h
      apply LinearMap.mem_ker.mpr
      funext g
      have h' := congrFun h g
      change lam (U.ρ c u) g + lam u g = (0:ℝ) at h'
      rw [he, inv_eq_of_mul_eq_one_right hc_sq, hev] at h'
      change lam u g = 0
      linarith
    apply Subtype.ext
    rw [← hu, hc u hu0, neg_add_cancel]
    rfl
  let _ : NeZero (Nat.card μ) := ⟨Nat.card_pos.ne'⟩
  let e : ZMod (Nat.card μ) ≃+ μ := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic μ)
  let j : μ →+ T := ZMod.toAddCircle.comp e.symm.toAddMonoidHom
  have hj : Function.Injective j := (ZMod.toAddCircle_injective _).comp e.symm.injective
  obtain ⟨ψ,hψ⟩ := (Module.Baer.of_divisible T).extension_property_addMonoidHom
    inc.toAddMonoidHom hi j
  refine ⟨ψ.comp N.mkQ.toAddMonoidHom, ?_, ?_⟩
  · intro u
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add]
    change ψ (N.mkQ (U.ρ c u + u)) = 0
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero N).mpr
      (show U.ρ c u + u ∈ N from ⟨u,rfl⟩), map_zero]
  · intro u hu hz
    have H := hj (show j ⟨u,hu⟩ = j 0 by rw [map_zero,← hψ]; exact hz)
    exact congrArg Subtype.val H

def linearInt {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := map_add _
  map_smul' n x := by
    have e := map_zsmul f n x
    rw [← Int.cast_smul_eq_zsmul ℤ, ← Int.cast_smul_eq_zsmul ℤ] at e
    simpa only [Int.cast_id, RingHom.id_apply] using e


variable (θ : U →+ T)

def lattice : Submodule ℤ (U × (G → ℝ)) where
  carrier := {p | (∀ x, p.2 (c * x) = -p.2 x) ∧ ∀ x, red (p.2 x) = θ (U.ρ x⁻¹ p.1)}
  add_mem' := by
    intro p q hp hq
    exact ⟨fun x => by simp [hp.1 x,hq.1 x,add_comm],
      fun x => by simp [hp.2 x,hq.2 x]⟩
  zero_mem' := by simp
  smul_mem' := by
    intro n p hp
    exact ⟨fun x => by simp [hp.1 x],fun x => by
      change red (n • p.2 x) = θ (U.ρ x⁻¹ (n • p.1))
      rw [map_zsmul, hp.2 x, map_zsmul, map_zsmul]⟩

abbrev X := ↥(lattice c U θ)

def translate (g : G) : X c U θ →ₗ[ℤ] X c U θ where
  toFun p := ⟨(U.ρ g p.1.1, fun x => p.1.2 (g⁻¹ * x)), by
    refine ⟨fun x => ?_,fun x => ?_⟩
    · change p.1.2 (g⁻¹ * (c * x)) = -p.1.2 (g⁻¹ * x)
      rw [← mul_assoc, isMulCommutative_iff.mp ‹IsMulCommutative G› g⁻¹ c, mul_assoc,p.property.1]
    · change red (p.1.2 (g⁻¹ * x)) = θ (U.ρ x⁻¹ (U.ρ g p.1.1))
      rw [p.property.2,mul_inv_rev,inv_inv,map_mul]
      rfl⟩
  map_add' p q := by apply Subtype.ext; exact Prod.ext (map_add _ _ _) rfl
  map_smul' n p := by apply Subtype.ext; exact Prod.ext (map_zsmul (U.ρ g) n p.1.1) rfl

def act : Representation ℤ G (X c U θ) where
  toFun := translate c U θ
  map_one' := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    apply Prod.ext
    · change U.ρ 1 p.1.1 = p.1.1
      rw [map_one]; rfl
    · funext x
      change p.1.2 ((1:G)⁻¹*x) = p.1.2 x
      simp
  map_mul' g h := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    apply Prod.ext
    · change U.ρ (g*h) p.1.1 = U.ρ g (U.ρ h p.1.1)
      rw [map_mul]; rfl
    · funext x
      change p.1.2 ((g*h)⁻¹*x) = p.1.2 (h⁻¹*(g⁻¹*x))
      rw [mul_inv_rev,mul_assoc]

abbrev lifted : Rep ℤ G := Rep.of (act c U θ)
def proj : X c U θ →ₗ[ℤ] U := linearInt {
  toFun := fun p => p.1.1
  map_zero' := rfl
  map_add' := fun _ _ => rfl }


variable [Fintype G]

omit [IsMulCommutative G] in
lemma chooseLift (hn : c ≠ 1) (hs : c*c = 1) (φ : G → T) (r : ℝ)
    (h : ∀ x, φ (c*x) = red r - φ x) :
    ∃ F : G → ℝ, (∀ x, red (F x) = φ x) ∧ ∀ x, F (c*x) = r - F x := by
  classical
  let e := Fintype.equivFin G
  choose v hv using fun x => red_surj (φ x)
  refine ⟨fun x => if e x < e (c*x) then v x else r - v (c*x), fun x => ?_, fun x => ?_⟩
  · dsimp only
    split
    · exact hv x
    · rw [map_sub,hv,h,sub_sub_cancel]
  · have ne : e x ≠ e (c*x) := fun he => hn (mul_right_cancel
      ((e.injective he).symm.trans (one_mul x).symm))
    dsimp only
    rw [← mul_assoc,hs,one_mul]
    rcases ne.lt_or_gt with lt|gt
    · rw [if_neg lt.not_gt,if_pos lt]
    · rw [if_pos gt,if_neg gt.not_gt,sub_sub_cancel]

lemma onto (hn : c ≠ 1) (hs : c*c = 1) (ha : ∀ u, θ (U.ρ c u) = -θ u) :
    Function.Surjective (proj c U θ) := by
  intro u
  obtain ⟨F,hF,hc⟩ := chooseLift c hn hs (fun x => θ (U.ρ x⁻¹ u)) 0 (by
    intro x
    rw [map_zero, zero_sub, mul_inv_rev, inv_eq_of_mul_eq_one_right hs,
      isMulCommutative_iff.mp ‹IsMulCommutative G› x⁻¹ c, map_mul]
    exact ha _)
  exact ⟨⟨(u,F),fun x => (hc x).trans (zero_sub _),hF⟩,rfl⟩


def push : cocycles₁ (lifted c U θ) →ₗ[ℤ] cocycles₁ U := linearInt {
  toFun s := ⟨fun g => (proj c U θ) (s g), by
    refine (mem_cocycles₁_iff _).mpr ?_
    intro g h
    exact congrArg (proj c U θ) ((mem_cocycles₁_iff _).mp s.property g h)⟩
  map_add' _ _ := rfl
  map_zero' := rfl }

lemma surj_push (hn : c ≠ 1) (hs : c*c = 1) (ha : ∀ u, θ (U.ρ c u) = -θ u) :
    Function.Surjective (push c U θ) := by
  intro s
  have sm : ∀ g h : G, s (g*h) = U.ρ g (s h) + s g := (mem_cocycles₁_iff _).mp s.property
  obtain ⟨r,hr⟩ := red_surj (θ (s c))
  obtain ⟨F,hF,hc⟩ := chooseLift c hn hs (fun g => θ (s g)) r (by
    intro x
    rw [hr,sm,map_add,ha,sub_eq_neg_add])
  let t (g : G) : X c U θ := ⟨(s g,fun x => F (x⁻¹*g) - F x⁻¹),by
    refine ⟨fun x => ?_,fun x => ?_⟩
    · change F ((c*x)⁻¹*g) - F (c*x)⁻¹ = -(F (x⁻¹*g) - F x⁻¹)
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hs,
        isMulCommutative_iff.mp ‹IsMulCommutative G› x⁻¹ c, mul_assoc,hc,hc]
      ring
    · change red (F (x⁻¹*g) - F x⁻¹) = θ (U.ρ x⁻¹ (s g))
      rw [map_sub,hF,hF,sm,map_add,add_sub_cancel_right]⟩
  refine ⟨⟨t, (mem_cocycles₁_iff _).mpr ?_⟩,rfl⟩
  intro g h
  apply Subtype.ext
  apply Prod.ext
  · exact sm g h
  · funext x
    change F (x⁻¹*(g*h)) - F x⁻¹ =
      (F ((g⁻¹*x)⁻¹*h) - F (g⁻¹*x)⁻¹) + (F (x⁻¹*g) - F x⁻¹)
    rw [mul_inv_rev, inv_inv, mul_assoc]
    ring


lemma two_torsion (a : T) (h : a+a=0) : a = 0 ∨ a = red (1/2) := by
  obtain ⟨x,rfl⟩ := red_surj a
  rw [← map_add] at h
  obtain ⟨n,hn⟩ := red_zero.mp h
  rcases Int.even_or_odd n with ⟨m,rfl⟩|⟨m,rfl⟩
  · left
    push_cast at hn
    exact red_zero.mpr ⟨m,by linarith⟩
  · right
    push_cast at hn
    rw [← sub_eq_zero,← map_sub]
    exact red_zero.mpr ⟨m,by linarith⟩

omit [IsMulCommutative G] [Fintype G] in
lemma fixed_correction (hz : ∃ z : U, θ z ≠ 0 ∧ z + z = 0 ∧ ∀ g, U.ρ g z = z)
    (a : T) (h : a+a=0) : ∃ z : U, θ z = a ∧ ∀ g, U.ρ g z = z := by
  obtain ⟨z,hz,h2,hf⟩ := hz
  rcases two_torsion a h with rfl|e
  · exact ⟨0,map_zero _,fun _ => map_zero _⟩
  · have zz := (two_torsion (θ z) (by rw [←map_add,h2,map_zero])).resolve_left hz
    exact ⟨z,zz.trans e.symm,hf⟩


omit [Fintype G] in
lemma reflects (hs : c*c = 1) (ha : ∀ u, θ (U.ρ c u) = -θ u)
    (hz : ∃ z : U, θ z ≠ 0 ∧ z + z = 0 ∧ ∀ g, U.ρ g z = z)
    (s : cocycles₁ (lifted c U θ))
    (h : ⇑(push c U θ s) ∈ coboundaries₁ U) : ⇑s ∈ coboundaries₁ (lifted c U θ) := by
  obtain ⟨u,hu⟩ := h
  have hp (g : G) : (s g : X c U θ).1.1 = U.ρ g u - u := by
    exact (congrFun hu g).symm.trans (d₀₁_hom_apply U u g)
  let f (g : G) := (s g : X c U θ).1.2
  have sm (g h : G) : f (g*h) 1 = f h g⁻¹ + f g 1 := by
    have e : s (g*h) = (lifted c U θ).ρ g (s h) + s g := (mem_cocycles₁_iff _).mp s.property g h
    change (s (g*h) : X c U θ).1.2 1 = _
    rw [e]
    change f h (g⁻¹*1) + f g 1 = _
    rw [mul_one]
  have modf (g : G) : red (f g 1) = θ (U.ρ g u) - θ u := by
    have t := (s g : X c U θ).property.2 1
    rw [inv_one, map_one, hp] at t
    exact t.trans (map_sub _ _ _)
  let b := f c 1 / 2
  have hb : red b + red b = -θ u - θ u := by
    rw [← map_add, show b+b = f c 1 by unfold b; ring, modf,ha]
  obtain ⟨z,hz',hf⟩ := fixed_correction U θ hz (-red b - θ u) (by
    calc
      _ = -(red b + red b) - θ u - θ u := by abel
      _ = 0 := by rw [hb]; abel)
  let v : X c U θ := ⟨(u+z, fun x => f x⁻¹ 1 - b),by
    refine ⟨fun x => ?_,fun x => ?_⟩
    · change f (c*x)⁻¹ 1 - b = -(f x⁻¹ 1 - b)
      have neg : f x⁻¹ c = -f x⁻¹ 1 := by
        simpa only [mul_one] using (s x⁻¹ : X c U θ).property.1 1
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hs,
        isMulCommutative_iff.mp ‹IsMulCommutative G› x⁻¹ c,sm,inv_eq_of_mul_eq_one_right hs,neg]
      unfold b
      ring
    · change red (f x⁻¹ 1 - b) = θ (U.ρ x⁻¹ (u+z))
      rw [map_sub,modf,map_add,hf,map_add,hz']
      abel⟩
  refine ⟨v,?_⟩
  funext g
  rw [d₀₁_hom_apply]
  apply Subtype.ext
  apply Prod.ext
  · change U.ρ g (u+z) - (u+z) = (s g : X c U θ).1.1
    rw [map_add,hf,hp]
    abel
  · funext x
    change (f (g⁻¹*x)⁻¹ 1 - b) - (f x⁻¹ 1 - b) = f g x
    rw [mul_inv_rev, inv_inv,sm,inv_inv]
    ring


lemma sameQuot {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (a : M →+ N) (b : M →+ P) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (eq : ∀ s, a s = 0 ↔ b s = 0) : Nonempty (N ≃+ P) := by
  let f := a.toIntLinearMap
  let g := b.toIntLinearMap
  have e : LinearMap.ker f = LinearMap.ker g := Submodule.ext eq
  exact ⟨((f.quotKerEquivOfSurjective ha).symm.trans
    ((Submodule.quotEquivOfEq _ _ e).trans (g.quotKerEquivOfSurjective hb))).toAddEquiv⟩

lemma isoH1 (hn : c ≠ 1) (hs : c*c=1) (ha : ∀ u, θ (U.ρ c u) = -θ u)
    (hz : ∃ z : U, θ z ≠ 0 ∧ z + z = 0 ∧ ∀ g, U.ρ g z = z) :
    Nonempty (groupCohomology (lifted c U θ) 1 ≃+ groupCohomology U 1) := by
  let f := (H1π (lifted c U θ)).hom.toAddMonoidHom
  let g := ((H1π U).hom.toAddMonoidHom.comp (push c U θ).toAddMonoidHom)
  have hf : Function.Surjective f := by
    intro x
    induction x using H1_induction_on with
    | _ y => exact ⟨y,rfl⟩
  have hg : Function.Surjective g := by
    intro x
    induction x using H1_induction_on with
    | _ y =>
      obtain ⟨s,rfl⟩ := surj_push c U θ hn hs ha y
      exact ⟨s,rfl⟩
  refine sameQuot f g hf hg ?_
  intro s
  change (H1π (lifted c U θ)) s = 0 ↔ (H1π U) (push c U θ s) = 0
  rw [H1π_eq_zero_iff,H1π_eq_zero_iff]
  refine ⟨?_, reflects c U θ hs ha hz s⟩
  rintro ⟨p,hp⟩
  refine ⟨proj c U θ p,?_⟩
  funext x
  exact congrArg (proj c U θ) (congrFun hp x)


def oddZ : Submodule ℤ (G → ℤ) where
  carrier := {p | ∀ x, p (c*x) = -p x}
  add_mem' := fun {p q} hp hq x => by simp [hp x,hq x, add_comm]
  zero_mem' := fun x => by simp
  smul_mem' := fun r {p} hp x => by simp [hp x]

def incZ : oddZ c →ₗ[ℤ] X c U θ := linearInt {
  toFun := fun p => ⟨(0, fun x => (p.1 x : ℝ)), by
    refine ⟨fun x => ?_,fun x => ?_⟩
    · change (p.1 (c*x) : ℝ) = -(p.1 x : ℝ)
      rw [p.property x, Int.cast_neg]
    · change red (p.1 x) = θ (U.ρ x⁻¹ 0)
      rw [red_int,map_zero,map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    funext x
    exact Int.cast_zero
  map_add' := by
    intro p q
    apply Subtype.ext
    apply Prod.ext (zero_add _).symm
    funext x
    exact Int.cast_add _ _ }

lemma fg [Module.Finite ℤ U] (hn : c ≠ 1) (hs : c*c=1) (ha : ∀ u, θ (U.ρ c u) = -θ u) :
    Module.Finite ℤ (X c U θ) := by
  refine Module.Finite.of_exact (f := incZ c U θ) (g := proj c U θ) ?_ (onto c U θ hn hs ha)
  intro p
  constructor
  · intro h
    change p.1.1 = 0 at h
    have H (x : G) : ∃ n : ℤ, (n : ℝ) = p.1.2 x := by
      apply red_zero.mp
      rw [p.property.2 x,h,map_zero,map_zero]
    choose n e using H
    have nh : n ∈ oddZ c := by
      intro x
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_neg,e,e,p.property.1]
    exact ⟨⟨n,nh⟩,Subtype.ext (Prod.ext h.symm (funext e))⟩
  · rintro ⟨p,rfl⟩
    rfl


def Phi (lam : U →ₗ[ℤ] (G → ℝ)) (hs : ∀ u, ∑ g, lam u g = 0) :
    X c U θ →ₗ[ℤ] zeroSum G := linearInt {
  toFun := fun p => ⟨lam p.1.1 + p.1.2, by
    have e : ∑ x, p.1.2 x = 0 := by
      have h := Equiv.sum_comp (Equiv.mulLeft c) p.1.2
      change ∑ x, p.1.2 (c * x) = ∑ x, p.1.2 x at h
      simp only [p.property.1,Finset.sum_neg_distrib] at h
      linarith
    change ∑ x, (lam p.1.1 x + p.1.2 x) = 0
    rw [Finset.sum_add_distrib,hs,e,add_zero]⟩
  map_zero' := by
    apply Subtype.ext
    change lam 0 + 0 = 0
    simp
  map_add' := by
    intro p q
    apply Subtype.ext
    change lam (p.1.1 + q.1.1) + (p.1.2 + q.1.2) = lam p.1.1 + p.1.2 + (lam q.1.1 + q.1.2)
    rw [map_add]
    abel }

omit [IsMulCommutative G] in
lemma Phi_inj (lam : U →ₗ[ℤ] (G → ℝ)) (hs : ∀ u, ∑ g, lam u g = 0)
    (hev : ∀ u g, lam u (c*g) = lam u g)
    (hj : ∀ u ∈ LinearMap.ker lam, θ u = 0 → u = 0) :
    Function.Injective (Phi c U θ lam hs) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro p h
  have E (x : G) : lam p.1.1 x + p.1.2 x = 0 :=
    congrFun (congrArg Subtype.val h) x
  have E' (x : G) : lam p.1.1 x - p.1.2 x = 0 := by
    have e := E (c*x)
    rwa [hev,p.property.1,← sub_eq_add_neg] at e
  have z : p.1.2 = 0 := by
    funext x
    change p.1.2 x = 0
    linarith [E x,E' x]
  refine Subtype.ext (Prod.ext (hj _ ?_ ?_) z)
  · apply LinearMap.mem_ker.mpr
    funext x
    change lam p.1.1 x = 0
    linarith [E x,E' x]
  · have e := p.property.2 1
    rw [z,Pi.zero_apply,map_zero,inv_one,map_one] at e
    exact e.symm


omit [IsMulCommutative G] in
lemma spans_odd (hs : c*c = 1) (W : Submodule ℝ (G → ℝ))
    (h : ∀ n : oddZ c, (fun x => (n.1 x : ℝ)) ∈ W)
    (f : G → ℝ) (hf : ∀ x, f (c*x) = -f x) : f ∈ W := by
  classical
  let d (y : G) : oddZ c := ⟨fun x => (if y=x then 1 else 0) - (if y=c*x then 1 else 0),by
    intro x
    dsimp only
    rw [← mul_assoc,hs,one_mul,neg_sub]⟩
  have eq : f = ∑ y, (f y / 2) • (fun x => ((d y).1 x : ℝ)) := by
    funext x
    simp [Finset.sum_apply,d,mul_sub,Finset.sum_sub_distrib,hf]
    ring
  rw [eq]
  exact Submodule.sum_mem _ fun y _ => W.smul_mem _ (h (d y))

lemma phi_span (hn : c ≠ 1) (hs : c*c=1) (ha : ∀ u, θ (U.ρ c u) = -θ u)
    (lam : U →ₗ[ℤ] (G → ℝ)) (h0 : ∀ u, ∑ g, lam u g = 0)
    (hspan : ∀ f : G → ℝ, (∀ g, f (c*g) = f g) → ∑ g, f g = 0 →
      f ∈ Submodule.span ℝ (Set.range lam)) :
    Submodule.span ℝ (Set.range (Phi c U θ lam h0)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (Phi c U θ lam h0))
  let W := S.map (zeroSum G).subtype
  have mem (p : X c U θ) : lam p.1.1 + p.1.2 ∈ W :=
    ⟨Phi c U θ lam h0 p, Submodule.subset_span (Set.mem_range_self p),rfl⟩
  have odd : ∀ f : G → ℝ, (∀ x, f (c*x) = -f x) → f ∈ W := by
    apply spans_odd c hs
    intro n
    have H := mem (incZ c U θ n)
    change lam 0 + (fun x => (n.1 x : ℝ)) ∈ W at H
    rwa [map_zero,zero_add] at H
  have L : Submodule.span ℝ (Set.range lam) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨u,rfl⟩
    obtain ⟨p,hp⟩ := onto c U θ hn hs ha u
    change p.1.1 = u at hp
    have h := W.sub_mem (mem p) (odd p.1.2 p.property.1)
    rw [add_sub_cancel_right,hp] at h
    exact h
  refine top_unique fun f _ => ?_
  let e (x : G) := (f.1 x + f.1 (c*x))/2
  have ev (x : G) : e (c*x) = e x := by
    unfold e
    rw [← mul_assoc,hs,one_mul,add_comm]
  have z : ∑ x, e x = 0 := by
    have h : ∑ x, f.1 (c*x) = ∑ x, f.1 x := Equiv.sum_comp (Equiv.mulLeft c) f.1
    unfold e
    rw [← Finset.sum_div,Finset.sum_add_distrib,h,show ∑ x, f.1 x = 0 from f.property]
    norm_num
  have hd : f.1 - e ∈ W := by
    apply odd
    intro x
    rw [Pi.sub_apply,Pi.sub_apply,ev]
    unfold e
    ring
  have m := W.add_mem hd (L (hspan e ev z))
  rw [sub_add_cancel] at m
  obtain ⟨v,hv,eq⟩ := m
  exact (show v = f from Subtype.ext eq) ▸ hv

theorem lift_to_lattice {G : Type} [Group G] [IsMulCommutative G] [Fintype G]
    (c : G) (hc_ne : c ≠ 1) (hc_sq : c * c = 1)
    (U : Rep.{0} ℤ G) [Module.Finite ℤ U]
    (lam : U →ₗ[ℤ] (G → ℝ)) [Finite (LinearMap.ker lam)] [IsAddCyclic (LinearMap.ker lam)]
    (hc : ∀ z ∈ LinearMap.ker lam, U.ρ c z = -z)
    (hz : ∃ z ∈ LinearMap.ker lam, z ≠ 0 ∧ z + z = 0 ∧ ∀ g, U.ρ g z = z)
    (he : ∀ g u x, lam (U.ρ g u) x = lam u (g⁻¹ * x))
    (hs : ∀ u, ∑ g, lam u g = 0)
    (hev : ∀ u g, lam u (c*g) = lam u g)
    (hspan : ∀ f : G → ℝ, (∀ g, f (c*g) = f g) → ∑ g, f g = 0 →
      f ∈ Submodule.span ℝ (Set.range lam)) :
    LatticeGoal U := by
  obtain ⟨θ,ha,hj⟩ := antiCharacter c U hc_sq lam hc he hev
  obtain ⟨z,hz,hne,h2,hf⟩ := hz
  have H := isoH1 c U θ hc_ne hc_sq ha ⟨z,fun h => hne (hj z hz h),h2,hf⟩
  have I := Phi_inj c U θ lam hs hev hj
  let _ := fg c U θ hc_ne hc_sq ha
  have tf : Module.IsTorsionFree ℤ (X c U θ) := by
    constructor
    intro n hn
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro p hp
    apply I
    rw [map_zero]
    have h := congrArg (Phi c U θ lam hs) hp
    rw [map_smul,map_zero] at h
    exact (isSMulRegular_iff_right_eq_zero_of_smul.mp
      (Module.IsTorsionFree.isSMulRegular hn)) _ h
  have free : Module.Free ℤ (X c U θ) := by infer_instance
  refine ⟨lifted c U θ, fg c U θ hc_ne hc_sq ha, free, Phi c U θ lam hs,
    I, ?_, phi_span c U θ hc_ne hc_sq ha lam hs hspan, H⟩
  intro g p x
  exact congrArg (· + (p : X c U θ).1.2 (g⁻¹*x)) (he g (p : X c U θ).1.1 x)

end ImagLift
end

open OMA.S_mo_477654 NumberField NumberField.Units
open scoped NumberField
namespace UnitRep

noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] [IsAbelianGalois ℚ K]
open NumberField.IsCMField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

variable (K) in
def cc : Gal(K/ℚ) := (complexConj K).restrictScalars ℚ

lemma cc_sq : cc K * cc K = 1 :=
  AlgEquiv.ext (fun x => complexConj_apply_apply K x)

lemma cc_ne : cc K ≠ 1 := by
  intro h
  apply complexConj_ne_one K
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun h x)

variable (ι : K →+* ℂ)

def atAut (g : Gal(K/ℚ)) : K →+* ℂ := ι.comp g.symm

omit [IsTotallyComplex K] in
lemma atAut_bij : Function.Bijective (atAut ι) := by
  constructor
  · intro g h e
    suffices g.symm = h.symm by simpa using congrArg AlgEquiv.symm this
    exact AlgEquiv.ext (fun x => ι.injective (RingHom.congr_fun e x))
  · intro ψ
    exact NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
      (k := ℚ) ι ψ (by ext; simp)

lemma atAut_cc (g : Gal(K/ℚ)) :
    atAut ι (cc K * g) = NumberField.ComplexEmbedding.conjugate (atAut ι g) := by
  have inv : (cc K)⁻¹ = cc K := inv_eq_of_mul_eq_one_right cc_sq
  change ι.comp (↑((cc K * g)⁻¹) : K →+* K) = _
  rw [mul_inv_rev, inv]
  exact Eq.symm (isConj_complexConj K (atAut ι g))

def loc (g : Gal(K/ℚ)) := InfinitePlace.mk (atAut ι g)

omit [IsTotallyComplex K] in
lemma loc_surj : Function.Surjective (loc ι) := by
  intro w
  obtain ⟨g,hg⟩ := (atAut_bij ι).2 (embedding w)
  exact ⟨g,by rw [loc,hg,mk_embedding]⟩

omit [IsTotallyComplex K] in
lemma loc_sum [Fintype (Gal(K/ℚ))] (f : InfinitePlace K → ℝ) :
    ∑ g, f (loc ι g) = ∑ w, (w.mult : ℝ) * f w := by
  classical
  let e := Equiv.ofBijective _ (atAut_bij ι)
  refine (e.sum_comp (fun φ => f (InfinitePlace.mk φ))).trans ?_
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ _φ ∈ (Finset.univ.filter (fun φ : K →+* ℂ => InfinitePlace.mk φ = w)), f w :=
      Finset.sum_congr rfl (fun φ h => congrArg f (Finset.mem_filter.mp h).2)
    _ = _ := by rw [Finset.sum_const,card_filter_mk_eq,nsmul_eq_mul]

def unitAt (u : unitRepresentation K) : (𝓞 K)ˣ := (show Additive (𝓞 K)ˣ from u).toMul

def lam : unitRepresentation K →ₗ[ℤ] (Gal(K/ℚ) → ℝ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun u g => Real.log (loc ι g (unitAt u : K))
    map_zero' := by
      ext g
      change Real.log (loc ι g ((1 : (𝓞 K)ˣ) : K)) = 0
      simp
    map_add' := by
      intro u v
      ext g
      change Real.log (loc ι g ((unitAt u * unitAt v : (𝓞 K)ˣ) : K)) =
        Real.log (loc ι g (unitAt u : K)) + Real.log (loc ι g (unitAt v : K))
      simp [Real.log_mul]
  }

omit [IsTotallyComplex K] [IsAbelianGalois ℚ K] in
lemma lam_eval (u : unitRepresentation K) (g : Gal(K/ℚ)) :
    lam ι u g = Real.log (loc ι g (unitAt u : K)) := rfl

omit [IsTotallyComplex K] [IsAbelianGalois ℚ K] in
lemma lam_equiv (g : Gal(K/ℚ)) (u : unitRepresentation K) (x : Gal(K/ℚ)) :
    lam ι ((unitRepresentation K).ρ g u) x = lam ι u (g⁻¹ * x) := by
  change Real.log ‖ι (x.symm (g (unitAt u : K)))‖ =
    Real.log ‖ι ((g⁻¹ * x)⁻¹ (unitAt u : K))‖
  rw [mul_inv_rev, inv_inv]
  rfl

omit [IsTotallyComplex K] in
lemma lam_sum [Fintype (Gal(K/ℚ))] (u : unitRepresentation K) :
    ∑ g, lam ι u g = 0 :=
  (loc_sum ι (fun w => Real.log (w (unitAt u : K)))).trans (sum_mult_mul_log (unitAt u))

lemma lam_even (u : unitRepresentation K) (g : Gal(K/ℚ)) :
    lam ι u (cc K * g) = lam ι u g := by
  rw [lam_eval,lam_eval,loc,atAut_cc,mk_conjugate_eq]
  rfl

omit [IsTotallyComplex K] in
lemma toTorsion {u : unitRepresentation K} (hu : u ∈ LinearMap.ker (lam ι)) :
    unitAt u ∈ torsion K := by
  apply (NumberField.Units.mem_torsion K).mpr
  intro w
  obtain ⟨g,rfl⟩ := loc_surj ι w
  apply mult_log_place_eq_zero.mp
  rw [← lam_eval,LinearMap.mem_ker.mp hu,Pi.zero_apply,mul_zero]

def injTor : LinearMap.ker (lam ι) →+ Additive (torsion K) where
  toFun z := Additive.ofMul ⟨unitAt z.1, toTorsion ι z.2⟩
  map_zero' := rfl
  map_add' := by intros; rfl

omit [IsTotallyComplex K] in
lemma injTor_inj : Function.Injective (injTor ι) := by
  intro x y he
  exact Subtype.ext (congrArg (fun t : Additive (torsion K) => Additive.ofMul t.toMul.val) he)

lemma tor_action (z : unitRepresentation K) (hz : z ∈ LinearMap.ker (lam ι)) :
    (unitRepresentation K).ρ (cc K) z = -z := by
  exact congrArg Additive.ofMul (unitsComplexConj_torsion K ⟨_,toTorsion ι hz⟩)

omit [IsTotallyComplex K] [IsAbelianGalois ℚ K] in
lemma fixed_two : ∃ z ∈ LinearMap.ker (lam ι),
    z ≠ 0 ∧ z + z = 0 ∧ ∀ g, (unitRepresentation K).ρ g z = z := by
  let z : unitRepresentation K := Additive.ofMul (-1 : (𝓞 K)ˣ)
  refine ⟨z,?_,?_,?_,?_⟩
  · apply LinearMap.mem_ker.mpr
    ext g
    change Real.log (loc ι g ((-1 : (𝓞 K)ˣ) : K)) = 0
    simp only [Units.val_neg, Units.val_one, map_neg, map_one]
    rw [← norm_embedding_eq,map_neg,map_one,norm_neg,norm_one,Real.log_one]
  · intro he
    have hh := congrArg (fun u : unitRepresentation K => (unitAt u : K)) he
    change ((-1 : (𝓞 K)ˣ) : K) = ((1 : (𝓞 K)ˣ) : K) at hh
    simp at hh
    have h2 : (2 : K) = 0 := by linear_combination -hh
    exact (by norm_num : (2 : K) ≠ 0) h2
  · change Additive.ofMul ((-1 : (𝓞 K)ˣ) * (-1)) = Additive.ofMul (1 : (𝓞 K)ˣ)
    simp
  · intro g
    change Additive.ofMul (Units.map
      (NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom.toMonoidHom
      (-1)) = Additive.ofMul (-1 : (𝓞 K)ˣ)
    congr 1
    apply Units.ext
    simp

def fill (K : Type) [Field K] [NumberField K] :
    logSpace K →ₗ[ℝ] (InfinitePlace K → ℝ) := by
  classical
  exact {
    toFun := fun v w => (if h : w = w₀ then - ∑ i, v i else v ⟨w,h⟩) / w.mult
    map_add' := by
      intro v u
      ext w
      dsimp
      split
      · simp [Finset.sum_add_distrib,add_div,add_comm]
      · simp [add_div]
    map_smul' := by
      intro r v
      ext w
      dsimp
      split
      · simp [← Finset.mul_sum]
        ring
      · simp [mul_div_assoc]
  }

omit [IsTotallyComplex K] [IsAbelianGalois ℚ K] in
lemma fill_log (x : (𝓞 K)ˣ) (w : InfinitePlace K) :
    fill K (logEmbedding K (Additive.ofMul x)) w = Real.log (w (x : K)) := by
  classical
  simp only [fill,LinearMap.coe_mk,AddHom.coe_mk]
  apply (div_eq_iff mult_coe_ne_zero).mpr
  rw [mul_comm]
  split
  · subst w
    rw [sum_logEmbedding_component,neg_mul,neg_neg]
  · rfl

omit [IsTotallyComplex K] [IsAbelianGalois ℚ K] in
lemma fill_of_zero (f : InfinitePlace K → ℝ) (hf : ∑ w, (w.mult : ℝ) * f w = 0) :
    fill K (fun w => (w.val.mult : ℝ) * f w.val) = f := by
  classical
  ext w
  simp only [fill,LinearMap.coe_mk,AddHom.coe_mk]
  apply (div_eq_iff mult_coe_ne_zero).mpr
  rw [mul_comm]
  split
  · subst w
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hf
    rw [mul_comm]
    exact (eq_neg_of_add_eq_zero_left hf).symm
  · rfl

lemma lift_even (f : Gal(K/ℚ) → ℝ) (he : ∀ g, f (cc K * g) = f g) :
    ∃ F : InfinitePlace K → ℝ, ∀ g, f g = F (loc ι g) := by
  choose s hs using loc_surj ι
  refine ⟨fun w => f (s w),?_⟩
  intro g
  rcases mk_eq_iff.mp (hs (loc ι g)) with h|h
  · exact congrArg f ((atAut_bij ι).1 h).symm
  · rw [← atAut_cc] at h
    exact (congrArg f ((atAut_bij ι).1 h).symm).trans (he _)

lemma lam_span [Fintype (Gal(K/ℚ))] (f : Gal(K/ℚ) → ℝ)
    (he : ∀ g, f (cc K * g) = f g) (hs : ∑ g, f g = 0) :
    f ∈ Submodule.span ℝ (Set.range (lam ι)) := by
  obtain ⟨F,hF⟩ := lift_even ι f he
  have h0 : ∑ w, (w.mult : ℝ) * F w = 0 := by
    rw [← loc_sum ι F, ← hs]
    exact Finset.sum_congr rfl fun g _ => (hF g).symm
  let T : logSpace K →ₗ[ℝ] (Gal(K/ℚ) → ℝ) := {
    toFun := fun v g => fill K v (loc ι g)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp
  }
  have him : T '' (unitLattice K : Set (logSpace K)) ⊆ Set.range (lam ι) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,_,rfl⟩ := hv
    refine ⟨u,?_⟩
    ext g
    exact (fill_log u.toMul (loc ι g)).symm
  apply Submodule.span_mono him
  rw [← Submodule.map_span,unitLattice_span_eq_top]
  refine ⟨fun w => (w.val.mult : ℝ) * F w.val,Submodule.mem_top,?_⟩
  ext g
  exact (congrFun (fill_of_zero F h0) (loc ι g)).trans (hF g).symm

end
end UnitRep

open UnitRep

theorem OMA.solution : type_of% @OMA.S_mo_477654.main := by
  intro K _ _ _ _
  let := Fintype.ofFinite Gal(K/ℚ)
  let ι := (dirichletUnitTheorem.w₀ : InfinitePlace K).embedding
  have hU : Module.Finite ℤ (unitRepresentation K) := by
    change Module.Finite ℤ (Additive (𝓞 K)ˣ)
    infer_instance
  have hT : Finite (LinearMap.ker (lam ι)) := Finite.of_injective _ (injTor_inj ι)
  have hC : IsAddCyclic (LinearMap.ker (lam ι)) := isAddCyclic_of_injective _ (injTor_inj ι)
  obtain ⟨V,hfin,hfree,Φ,hj,he,hsp,⟨e⟩⟩ := @ImagLift.lift_to_lattice _ _ _ _ (cc K) cc_ne cc_sq
    (unitRepresentation K) hU (lam ι) hT hC (tor_action ι) (fixed_two ι)
    (lam_equiv ι) (lam_sum ι) (lam_even ι) (lam_span ι)
  obtain ⟨hf,hd⟩ := MO477654.CoinvDiv.lattice_H1_dvd V Φ hj he hsp
  refine ⟨Finite.of_surjective _ e.surjective,?_⟩
  rw [← Nat.card_congr e.toEquiv,← IsGalois.card_aut_eq_finrank ℚ K,Nat.card_eq_fintype_card]
  exact hd
