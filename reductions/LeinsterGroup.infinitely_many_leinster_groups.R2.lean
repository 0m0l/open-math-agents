import FormalConjectures.Wikipedia.LeinsterGroup
import Mathlib

-- Reduction LeinsterGroup.infinitely_many_leinster_groups.R2 of Infinitely Many Leinster Groups
-- Credit: @AdamOl135
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
# Non-Abelian Simple-Group Direct-Product Reduction for Infinitely Many Leinster Groups

This reduction develops an independent non-abelian route to the infinitude of Leinster groups
(Leinster 2001, Section 3), orthogonal to `R1`'s cyclic/Mersenne-prime route.

Unconditional group-theoretic results proved from scratch inside this file:
1. `normal_subgroup_simple_prod_comm`: for any finite non-abelian simple group `S` and any finite
   abelian group `A`, every normal subgroup of `S × A` is uniquely `⊥ × N` or `⊤ × N` for a
   subgroup `N ≤ A` (using `[S, S] = S`, with no coprimality assumption).
2. `sum_subgroup_card_cyclic` and `isLeinster_cyclic_iff_perfect`: for any finite cyclic group `C`,
   `∑ H : Subgroup C, Nat.card H = ArithmeticFunction.sigma 1 (Fintype.card C)`, so a finite
   cyclic group is Leinster iff its order is a perfect number.
3. `leinster_sum_simple_prod_cyclic` and `isLeinster_simple_prod_cyclic_iff`: for any finite
   non-abelian simple group `S` and any `m ≥ 1`,
   `IsLeinster (S × Multiplicative (ZMod m)) ↔ (|S| + 1) * sigma 1 m = 2 * |S| * m`.
4. `leinster_sum_coprime_prod`: multiplicativity of normal-subgroup order sums on direct products
   of finite groups of coprime order.
5. `isLeinster_A5_prod_C15128`: kernel-verified proof (without `native_decide`) that
   `alternatingGroup (Fin 5) × Multiplicative (ZMod 15128)` is a non-abelian Leinster group of
   order `907,680`.

The remaining problem splits cleanly into two independent steps:
* `H1` (group theory): existence of a finite non-abelian simple group of order `p * (p^2 - 1) / 2`
  for every prime `p ≥ 5` (namely `PSL_2(F_p)`).
* `H2` (number theory): existence of arbitrarily large products `p * (p^2 - 1) / 2 * m` with
  `p ≥ 5` prime, `m ≥ 1`, and `(p * (p^2 - 1) / 2 + 1) * sigma 1 m = 2 * (p * (p^2 - 1) / 2) * m`.
-/

namespace OMA.LeinsterR2

open scoped Classical commutatorElement
open Finset ArithmeticFunction

/- ## Part 1: Normal subgroup classification for `S × A` (`S` non-abelian simple, `A` abelian) -/

private lemma commutator_eq_top_of_nonabelian_simple {S : Type*} [Group S] [IsSimpleGroup S]
    (hnonab : ¬ ∀ a b : S, a * b = b * a) :
    commutator S = ⊤ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S) inferInstance with hbot | htop
  · exfalso
    apply hnonab
    intro a b
    have hmem : ⁅a, b⁆ ∈ commutator S :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hbot, Subgroup.mem_bot] at hmem
    rw [commutatorElement_def] at hmem
    have h1 := congrArg (fun x => x * b * a) hmem
    simpa [mul_assoc] using h1
  · exact htop

private lemma exists_ne_one_of_nonabelian {S : Type*} [Group S]
    (hnonab : ¬ ∀ a b : S, a * b = b * a) :
    ∃ s : S, s ≠ 1 := by
  by_contra hall
  push Not at hall
  apply hnonab
  intro a b
  rw [hall a, hall b]

/-- Every normal subgroup `K` of `S × A` (`S` non-abelian simple, `A` abelian) is either
`⊥.prod N` or `⊤.prod N` for `N = K.map (MonoidHom.snd S A)`. -/
theorem normal_subgroup_simple_prod_comm {S A : Type*} [Group S] [IsSimpleGroup S] [CommGroup A]
    (hnonab : ¬ ∀ a b : S, a * b = b * a) (K : Subgroup (S × A)) [K.Normal] :
    K = (⊥ : Subgroup S).prod (K.map (MonoidHom.snd S A)) ∨
      K = (⊤ : Subgroup S).prod (K.map (MonoidHom.snd S A)) := by
  have hnorm_fst : (K.map (MonoidHom.fst S A)).Normal :=
    Subgroup.Normal.map inferInstance (MonoidHom.fst S A) Prod.fst_surjective
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm_fst with hbot | htop
  · left
    ext ⟨s, a⟩
    simp only [Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_map]
    constructor
    · intro hK
      have hs : s ∈ K.map (MonoidHom.fst S A) := ⟨(s, a), hK, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hs
      exact ⟨hs, ⟨(s, a), hK, rfl⟩⟩
    · rintro ⟨rfl, ⟨⟨s', a'⟩, hK', ha'⟩⟩
      dsimp at ha'
      have hs' : s' ∈ K.map (MonoidHom.fst S A) := ⟨(s', a'), hK', rfl⟩
      rw [hbot, Subgroup.mem_bot] at hs'
      subst hs'; subst ha'
      exact hK'
  · right
    have hinl : ∀ s : S, (s, (1 : A)) ∈ K := by
      let L : Subgroup S := K.comap (MonoidHom.inl S A)
      have hcomm : commutator S ≤ L := by
        rw [commutator, Subgroup.commutator_le]
        intro s₁ _ s₂ _
        have hs1 : s₁ ∈ K.map (MonoidHom.fst S A) := by rw [htop]; trivial
        have hs2 : s₂ ∈ K.map (MonoidHom.fst S A) := by rw [htop]; trivial
        obtain ⟨⟨s₁', a₁⟩, hK1, hs1'⟩ := hs1
        obtain ⟨⟨s₂', a₂⟩, hK2, hs2'⟩ := hs2
        dsimp at hs1' hs2'
        subst hs1'; subst hs2'
        have hKcomm : ⁅(s₁', a₁), (s₂', a₂)⁆ ∈ K := by
          rw [commutatorElement_def]
          exact K.mul_mem (K.mul_mem (K.mul_mem hK1 hK2) (K.inv_mem hK1)) (K.inv_mem hK2)
        have heq : ⁅(s₁', a₁), (s₂', a₂)⁆ = (⁅s₁', s₂'⁆, (1 : A)) := by
          ext
          · rfl
          · change a₁ * a₂ * a₁⁻¹ * a₂⁻¹ = 1
            rw [mul_comm a₁ a₂, mul_assoc a₂ a₁ a₁⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
        rw [heq] at hKcomm
        exact hKcomm
      rw [commutator_eq_top_of_nonabelian_simple hnonab] at hcomm
      intro s
      exact hcomm (Subgroup.mem_top s)
    ext ⟨s, a⟩
    simp only [Subgroup.mem_prod, Subgroup.mem_top, true_and, Subgroup.mem_map]
    constructor
    · intro hK
      exact ⟨(s, a), hK, rfl⟩
    · rintro ⟨⟨s', a'⟩, hK', ha'⟩
      dsimp at ha'
      subst ha'
      have hprod := K.mul_mem (hinl (s * s'⁻¹)) hK'
      simpa using hprod

private lemma card_prod_subgroup {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (N₁ : Subgroup G) (N₂ : Subgroup H) :
    Nat.card (N₁.prod N₂) = Nat.card N₁ * Nat.card N₂ := by
  have e : (N₁.prod N₂ : Type _) ≃ N₁ × N₂ :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]

theorem leinster_sum_simple_prod_comm {S A : Type*} [Group S] [Fintype S] [IsSimpleGroup S]
    [CommGroup A] [Fintype A] (hnonab : ¬ ∀ a b : S, a * b = b * a) :
    ∑ K : {K : Subgroup (S × A) // K.Normal}, Nat.card K =
      (Fintype.card S + 1) * ∑ N : Subgroup A, Nat.card N := by
  obtain ⟨s₀, hs₀⟩ := exists_ne_one_of_nonabelian hnonab
  let φ : Bool × Subgroup A → {K : Subgroup (S × A) // K.Normal} := fun p =>
    match p.1 with
    | false => ⟨(⊥ : Subgroup S).prod p.2, Subgroup.prod_normal ⊥ p.2⟩
    | true => ⟨(⊤ : Subgroup S).prod p.2, Subgroup.prod_normal ⊤ p.2⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨b₁, N₁⟩ ⟨b₂, N₂⟩ h
      have hsub : (φ (b₁, N₁)).1 = (φ (b₂, N₂)).1 := congrArg Subtype.val h
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          dsimp [φ] at hsub
          have hmem : (s₀, (1 : A)) ∈ (⊤ : Subgroup S).prod N₂ := ⟨trivial, N₂.one_mem⟩
          rw [← hsub] at hmem
          exact hs₀ hmem.1
        · exfalso
          dsimp [φ] at hsub
          have hmem : (s₀, (1 : A)) ∈ (⊤ : Subgroup S).prod N₁ := ⟨trivial, N₁.one_mem⟩
          rw [hsub] at hmem
          exact hs₀ hmem.1
        · rfl
      subst hb
      have hN : N₁ = N₂ := by
        ext a
        cases b₁ <;> dsimp [φ] at hsub
        · have hiff := SetLike.ext_iff.mp hsub (1, a)
          simpa [Subgroup.mem_prod] using hiff
        · have hiff := SetLike.ext_iff.mp hsub (1, a)
          simpa [Subgroup.mem_prod] using hiff
      exact Prod.ext rfl hN
    · rintro ⟨K, hK⟩
      rcases normal_subgroup_simple_prod_comm hnonab K with hbot | htop
      · exact ⟨(false, K.map (MonoidHom.snd S A)), Subtype.ext hbot.symm⟩
      · exact ⟨(true, K.map (MonoidHom.snd S A)), Subtype.ext htop.symm⟩
  let e : Bool × Subgroup A ≃ {K : Subgroup (S × A) // K.Normal} := Equiv.ofBijective φ hbij
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : ∑ N : Subgroup A, Nat.card (e (true, N)).1 =
      Fintype.card S * ∑ N : Subgroup A, Nat.card N := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    change Nat.card ((⊤ : Subgroup S).prod N) = _
    rw [card_prod_subgroup, Subgroup.card_top, Nat.card_eq_fintype_card]
  have hfalse : ∑ N : Subgroup A, Nat.card (e (false, N)).1 =
      ∑ N : Subgroup A, Nat.card N := by
    refine Finset.sum_congr rfl fun N _ => ?_
    change Nat.card ((⊥ : Subgroup S).prod N) = _
    rw [card_prod_subgroup, Subgroup.card_bot, one_mul]
  change (∑ N : Subgroup A, Nat.card (e (true, N)).1) +
    (∑ N : Subgroup A, Nat.card (e (false, N)).1) = _
  rw [htrue, hfalse]
  ring

/- ## Part 2: Subgroup order sums of finite cyclic groups and `S × C_m` -/

private lemma cyclic_subgroup_eq_of_card_eq {C : Type*} [Group C] [Fintype C] [IsCyclic C]
    (H K : Subgroup C) (h : Nat.card H = Nat.card K) : H = K := by
  have hchar : ∀ L : Subgroup C, (L : Set C) = {a : C | a ^ Nat.card L = 1} := by
    intro L
    have hsub : (L : Set C) ⊆ {a : C | a ^ Nat.card L = 1} := fun a ha => by
      have h1 : (⟨a, ha⟩ : L) ^ Nat.card L = 1 := pow_card_eq_one'
      exact congrArg Subtype.val h1
    have hfin : (L : Set C).toFinset ⊆ Finset.univ.filter (fun a : C => a ^ Nat.card L = 1) := by
      intro a ha
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ a, hsub (Set.mem_toFinset.mp ha)⟩
    have hle : (Finset.univ.filter (fun a : C => a ^ Nat.card L = 1)).card ≤
        (L : Set C).toFinset.card := by
      have h1 := IsCyclic.card_pow_eq_one_le (α := C) (Nat.card_pos (α := L))
      have h2 : (L : Set C).toFinset.card = Nat.card L := by
        rw [Set.toFinset_card, Nat.card_eq_fintype_card]
        exact Fintype.card_congr (Equiv.refl _)
      omega
    have heq_fin := Finset.eq_of_subset_of_card_le hfin hle
    ext a
    have hmem := Finset.ext_iff.mp heq_fin a
    simpa using hmem
  ext a
  change a ∈ (H : Set C) ↔ a ∈ (K : Set C)
  rw [hchar H, hchar K, h]

private lemma cyclic_exists_subgroup_of_dvd {C : Type*} [Group C] [Fintype C] [IsCyclic C]
    {d : ℕ} (hd : d ∣ Fintype.card C) :
    ∃ H : Subgroup C, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hord : orderOf g = Fintype.card C := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd Fintype.card_pos
  let q := Fintype.card C / d
  have hqd : q * d = Fintype.card C := Nat.div_mul_cancel hd
  have hq_dvd : q ∣ orderOf g := by rw [hord]; exact ⟨d, hqd.symm⟩
  refine ⟨Subgroup.zpowers (g ^ q), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow, Nat.gcd_eq_right hq_dvd, hord]
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hd) hd_pos
  exact Nat.div_eq_of_eq_mul_right hq_pos hqd.symm

/-- For any finite cyclic group `C`, the sum of orders of all subgroups of `C` equals `sigma 1 |C|`. -/
theorem sum_subgroup_card_cyclic (C : Type*) [Group C] [Fintype C] [IsCyclic C] :
    ∑ H : Subgroup C, Nat.card H = ArithmeticFunction.sigma 1 (Fintype.card C) := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  refine Finset.sum_bij (fun H _ => Nat.card H) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro H _
    rw [Nat.mem_divisors]
    exact ⟨by rw [← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card H,
      Fintype.card_ne_zero⟩
  · intro H₁ _ H₂ _ h
    exact cyclic_subgroup_eq_of_card_eq H₁ H₂ h
  · intro d hd
    obtain ⟨H, hH⟩ := cyclic_exists_subgroup_of_dvd (C := C) (Nat.dvd_of_mem_divisors hd)
    exact ⟨H, Finset.mem_univ H, hH⟩

/-- A finite cyclic group is a Leinster group if and only if its order is a perfect number. -/
theorem isLeinster_cyclic_iff_perfect (C : Type*) [CommGroup C] [Fintype C] [IsCyclic C] :
    LeinsterGroup.IsLeinster C ↔ Nat.Perfect (Fintype.card C) := by
  unfold LeinsterGroup.IsLeinster
  have hnorm_sum : ∑ H : {H : Subgroup C // H.Normal}, Nat.card H =
      ∑ H : Subgroup C, Nat.card H := by
    refine Finset.sum_bij (fun H _ => H.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun H _ => ⟨⟨H, inferInstance⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [hnorm_sum, sum_subgroup_card_cyclic C]
  have hpos : 0 < Fintype.card C := Fintype.card_pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos]
  simp [ArithmeticFunction.sigma_apply]

/-- Exact Leinster criterion for `S × C_m` (`S` finite non-abelian simple, `m ≥ 1`):
`IsLeinster (S × Multiplicative (ZMod m)) ↔ (|S| + 1) * sigma 1 m = 2 * |S| * m`. -/
theorem isLeinster_simple_prod_cyclic_iff (S : Type*) [Group S] [Fintype S] [IsSimpleGroup S]
    (m : ℕ) [NeZero m] (hnonab : ¬ ∀ a b : S, a * b = b * a) :
    LeinsterGroup.IsLeinster (S × Multiplicative (ZMod m)) ↔
      (Fintype.card S + 1) * ArithmeticFunction.sigma 1 m = 2 * Fintype.card S * m := by
  unfold LeinsterGroup.IsLeinster
  rw [leinster_sum_simple_prod_comm hnonab, sum_subgroup_card_cyclic]
  rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card]
  ring_nf

/- ## Part 3: Coprime direct-product multiplicativity -/

/-- Every subgroup of `G × H` splits as `(K.map fst).prod (K.map snd)` when `gcd(|G|, |H|) = 1`. -/
theorem subgroup_eq_prod_of_coprime {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) (K : Subgroup (G × H)) :
    K = (K.map (MonoidHom.fst G H)).prod (K.map (MonoidHom.snd G H)) := by
  have hbez : ((Fintype.card G : ℤ) * Nat.gcdA (Fintype.card G) (Fintype.card H) +
      (Fintype.card H : ℤ) * Nat.gcdB (Fintype.card G) (Fintype.card H)) = 1 := by
    have h := Nat.gcd_eq_gcd_ab (Fintype.card G) (Fintype.card H)
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  let u := Nat.gcdA (Fintype.card G) (Fintype.card H)
  let v := Nat.gcdB (Fintype.card G) (Fintype.card H)
  have hsplit : ∀ g h, (g, h) ∈ K → (g, (1 : H)) ∈ K ∧ ((1 : G), h) ∈ K := by
    intro g h hgh
    have hg1 : (g, (1 : H)) ∈ K := by
      have hpow : (g, h) ^ ((Fintype.card H : ℤ) * v) ∈ K := K.zpow_mem hgh _
      have heq : (g, h) ^ ((Fintype.card H : ℤ) * v) = (g, (1 : H)) := by
        ext
        · change g ^ ((Fintype.card H : ℤ) * v) = g
          have hexp : (Fintype.card H : ℤ) * v = 1 + (Fintype.card G : ℤ) * (-u) := by
            linarith
          rw [hexp, zpow_add, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one,
              one_zpow, mul_one]
        · change h ^ ((Fintype.card H : ℤ) * v) = 1
          rw [zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
      rwa [heq] at hpow
    have h1h : ((1 : G), h) ∈ K := by
      have hmul := K.mul_mem (K.inv_mem hg1) hgh
      simpa using hmul
    exact ⟨hg1, h1h⟩
  ext ⟨g, h⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_map]
  constructor
  · intro hK
    exact ⟨⟨(g, h), hK, rfl⟩, ⟨(g, h), hK, rfl⟩⟩
  · rintro ⟨⟨⟨g₁, h₁⟩, hK1, hg1⟩, ⟨⟨g₂, h₂⟩, hK2, hh2⟩⟩
    dsimp at hg1 hh2
    subst hg1; subst hh2
    have hmul := K.mul_mem (hsplit g₁ h₁ hK1).1 (hsplit g₂ h₂ hK2).2
    simpa using hmul

/-- Multiplicativity of normal-subgroup order sums for finite groups of coprime order. -/
theorem leinster_sum_coprime_prod {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) :
    ∑ K : {K : Subgroup (G × H) // K.Normal}, Nat.card K =
      (∑ N₁ : {N₁ : Subgroup G // N₁.Normal}, Nat.card N₁) *
        (∑ N₂ : {N₂ : Subgroup H // N₂.Normal}, Nat.card N₂) := by
  let φ : {N₁ : Subgroup G // N₁.Normal} × {N₂ : Subgroup H // N₂.Normal} →
      {K : Subgroup (G × H) // K.Normal} := fun p =>
    ⟨p.1.1.prod p.2.1, by have := p.1.2; have := p.2.2; exact Subgroup.prod_normal p.1.1 p.2.1⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ h
      have hsub : N₁.prod N₂ = M₁.prod M₂ := congrArg Subtype.val h
      have h1 : N₁ = M₁ := by
        ext g
        have hiff := SetLike.ext_iff.mp hsub (g, 1)
        simpa [Subgroup.mem_prod] using hiff
      have h2 : N₂ = M₂ := by
        ext x
        have hiff := SetLike.ext_iff.mp hsub (1, x)
        simpa [Subgroup.mem_prod] using hiff
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rintro ⟨K, hK⟩
      have h1 : (K.map (MonoidHom.fst G H)).Normal :=
        Subgroup.Normal.map hK (MonoidHom.fst G H) Prod.fst_surjective
      have h2 : (K.map (MonoidHom.snd G H)).Normal :=
        Subgroup.Normal.map hK (MonoidHom.snd G H) Prod.snd_surjective
      exact ⟨(⟨K.map (MonoidHom.fst G H), h1⟩, ⟨K.map (MonoidHom.snd G H), h2⟩),
        Subtype.ext (subgroup_eq_prod_of_coprime hcop K).symm⟩
  let e := Equiv.ofBijective φ hbij
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun N₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun N₂ _ => ?_
  exact card_prod_subgroup N₁.1 N₂.1

/- ## Part 4: Concrete non-abelian witness `A₅ × C₁₅₁₂₈` (order `907,680`) -/

private lemma sigma_15128 : ArithmeticFunction.sigma 1 15128 = 29760 := by
  have hfac : (15128 : ℕ) = 2 ^ 3 * (31 * 61) := by norm_num
  have hcop1 : Nat.Coprime (2 ^ 3) (31 * 61) := by decide
  have hcop2 : Nat.Coprime 31 61 := by decide
  have hmult := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  rw [hfac, hmult.map_mul_of_coprime hcop1, hmult.map_mul_of_coprime hcop2]
  have hs2 : ArithmeticFunction.sigma 1 (2 ^ 3) = 15 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  have hs31 : ArithmeticFunction.sigma 1 31 = 32 := by
    have hp31 : Nat.Prime 31 := by decide
    simpa [pow_one] using ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp31
  have hs61 : ArithmeticFunction.sigma 1 61 = 62 := by
    have hp61 : Nat.Prime 61 := by decide
    simpa [pow_one] using ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp61
  rw [hs2, hs31, hs61]
  norm_num

/-- Kernel-verified proof (without `native_decide`) that `A₅ × C₁₅₁₂₈` is a non-abelian Leinster
group of order `907,680`. -/
theorem isLeinster_A5_prod_C15128 :
    LeinsterGroup.IsLeinster (alternatingGroup (Fin 5) × Multiplicative (ZMod 15128)) := by
  have hnonab : ¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by
    intro hab
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    let τ : Equiv.Perm (Fin 5) := Equiv.swap 2 3 * Equiv.swap 3 4
    have hσ : σ ∈ alternatingGroup (Fin 5) := by
      simp [σ, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
    have hτ : τ ∈ alternatingGroup (Fin 5) := by
      simp [τ, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
    have hcomm := congrArg (fun g : alternatingGroup (Fin 5) => (g : Equiv.Perm (Fin 5)) 2)
      (hab ⟨σ, hσ⟩ ⟨τ, hτ⟩)
    have hne : (σ * τ) 2 ≠ (τ * σ) 2 := by decide
    exact hne hcomm
  rw [isLeinster_simple_prod_cyclic_iff (alternatingGroup (Fin 5)) 15128 hnonab]
  have hcardA5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ) := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
    have hker : alternatingGroup (Fin 5) = (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ).ker := rfl
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Equiv.Perm.sign : Equiv.Perm (Fin 5) →* ℤˣ).ker
    rw [hq, ← hker, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_perm, Fintype.card_fin] at hlag
    have hcardZ : Fintype.card ℤˣ = 2 := by decide
    rw [hcardZ] at hlag
    have hfac : Nat.factorial 5 = 120 := by decide
    omega
  rw [hcardA5, sigma_15128]

end OMA.LeinsterR2

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2

open ArithmeticFunction

/-- Group-theoretic step: for every prime `p ≥ 5`, there exists a finite non-abelian simple group
of order `p * (p ^ 2 - 1) / 2` (namely `PSL_2(F_p)`). -/
def H1 : Prop :=
  ∀ p : ℕ, 5 ≤ p → p.Prime →
    ∃ (S : Type) (_ : Group S) (_ : Fintype S),
      IsSimpleGroup S ∧ (¬ ∀ a b : S, a * b = b * a) ∧
        Fintype.card S = p * (p ^ 2 - 1) / 2

/-- Arithmetic step (open core): for every `N`, there exist a prime `p ≥ 5` and a cyclic companion
order `m ≥ 1` with `N ≤ p * (p ^ 2 - 1) / 2 * m` such that
`(p * (p ^ 2 - 1) / 2 + 1) * sigma 1 m = 2 * (p * (p ^ 2 - 1) / 2) * m`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p m : ℕ,
    5 ≤ p ∧ p.Prime ∧ 1 ≤ m ∧
      N ≤ p * (p ^ 2 - 1) / 2 * m ∧
      (p * (p ^ 2 - 1) / 2 + 1) * ArithmeticFunction.sigma 1 m =
        2 * (p * (p ^ 2 - 1) / 2) * m

theorem main : H1 → H2 → type_of% @LeinsterGroup.infinitely_many_leinster_groups := by
  intro hPSL hArith ⟨n, hn⟩
  obtain ⟨p, m, hp5, hp, hm1, hord, hsig⟩ := hArith n
  obtain ⟨S, hGrp, hFin, hSimp, hNonAb, hCardS⟩ := hPSL p hp5 hp
  have : NeZero m := ⟨by omega⟩
  have hLein : LeinsterGroup.IsLeinster (S × Multiplicative (ZMod m)) :=
    (OMA.LeinsterR2.isLeinster_simple_prod_cyclic_iff S m hNonAb).mpr (by rw [hCardS]; exact hsig)
  have hlt := hn (S × Multiplicative (ZMod m)) inferInstance inferInstance hLein
  have hcard : Fintype.card (S × Multiplicative (ZMod m)) = p * (p ^ 2 - 1) / 2 * m := by
    rw [Fintype.card_prod, hCardS, Fintype.card_multiplicative, ZMod.card]
  omega

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2
