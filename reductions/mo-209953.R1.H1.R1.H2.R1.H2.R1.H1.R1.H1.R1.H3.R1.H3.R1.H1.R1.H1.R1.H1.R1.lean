import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Odd order: from the types of maximal subgroups to Frobenius groups and `P U W`

The claim that each maximal subgroup of a minimal simple group of odd order is a Frobenius group or
has the form `P U W` is split along the types of maximal subgroups (Bender and Glauberman, Section 16;
Peterfalvi, Section 8).

* `H1`: the local analysis. Each maximal subgroup has type F or type P, with a nilpotent kernel `K`.
* `H2`: in type F, a complement with a noncyclic subgroup of order `r ^ 2` acts freely.
* `H3`: type V (`U = 1`) does not occur.
* `H4`: in types II to IV, `U` acts freely on `K` and `C_K(W)` has prime order.

Proved here:

* `elem`: `K` is an elementary abelian `p`-group for `p = |C_K(W)|`. An element of `W` has a fixed
  element in each commutative characteristic subgroup of `K` and outside each proper characteristic
  subgroup with commutative quotient (`fix_sub`, `fix_quot`), and it has only `p` fixed elements.
* `zgroup_of`, `free_uniq`, `zgroup_comm`: `U` acts freely on `K`, so its Sylow subgroups are cyclic,
  and `W` acts freely on `U`, so `U` is commutative.
* `rankF`: in type F, if the Sylow subgroups of the complement are cyclic, the complement is equal to
  its subgroup of the same exponent, so it acts freely.
* `partF`: a free action of the complement gives a Frobenius group.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1

open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1 (uniq_cyc free_comm free_sq mem_sup')

/-- An automorphism of prime order `t` that fixes a coset of an invariant subgroup of order prime to
`t` fixes an element of the coset. -/
theorem lift {X : Type*} [Group X] [Finite X] (c : MulAut X) {t : ℕ} (ht : t.Prime)
    (hc : c ^ t = 1) (N : Subgroup X) (hN : ∀ n ∈ N, c n ∈ N) (htN : ¬ t ∣ Nat.card N) (x : X)
    (hx : x⁻¹ * c x ∈ N) : ∃ n ∈ N, c (x * n) = x * n := by
  classical
  have : Fact t.Prime := ⟨ht⟩
  have : Fintype N := Fintype.ofFinite _
  let f : Function.End N := fun n => ⟨x⁻¹ * c x * c n, mul_mem hx (hN n n.2)⟩
  have hf : ∀ k : ℕ, ∀ n : N, (((f ^ k) n : N) : X) = x⁻¹ * (c ^ k) (x * n) := by
    intro k
    induction k with
    | zero =>
      intro n
      have h0 : (f ^ 0) n = n := rfl
      rw [h0]; simp
    | succ k ih =>
      intro n
      have h1 : (f ^ (k + 1)) n = f ((f ^ k) n) := by rw [pow_succ']; rfl
      rw [h1]
      change x⁻¹ * c x * c (((f ^ k) n : N) : X) = _
      rw [ih, pow_succ', MulAut.mul_apply, map_mul c x⁻¹, map_inv]; group
  have h1 : f ^ t ^ 1 = 1 := by
    rw [pow_one]
    funext n
    apply Subtype.ext
    have h0 : (1 : Function.End N) n = n := rfl
    rw [hf, hc, h0]; simp
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  by_contra hcon
  push Not at hcon
  have h3 : Fintype.card f.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun n => hcon n.1 n.1.2 ?_⟩
    have h4 : f n.1 = n.1 := n.2
    have h5 : x⁻¹ * c x * c (n.1 : X) = (n.1 : X) := congrArg Subtype.val h4
    rw [map_mul]
    nth_rw 2 [← h5]; group
  rw [h3] at h2
  exact htN (Nat.card_eq_fintype_card (α := N) ▸ Nat.modEq_zero_iff_dvd.mp h2)

/-- A free automorphism of prime order `t` acts on a group of order prime to `t`. -/
theorem free_cop {X : Type*} [Group X] [Finite X] (c : MulAut X) {t : ℕ} (ht : t.Prime)
    (hc : c ^ t = 1) (hf : ∀ x, c x = x → x = 1) : ¬ t ∣ Nat.card X := by
  classical
  have : Fact t.Prime := ⟨ht⟩
  have : Fintype X := Fintype.ofFinite _
  let f : Function.End X := fun x => c x
  have hk : ∀ k : ℕ, ∀ x, (f ^ k) x = (c ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      have h1 : (f ^ (k + 1)) x = f ((f ^ k) x) := by rw [pow_succ']; rfl
      rw [h1, ih, pow_succ', MulAut.mul_apply]
  have h1 : f ^ t ^ 1 = 1 := by
    rw [pow_one]
    funext x
    rw [hk, hc]; rfl
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  have h3 : Fintype.card f.fixedPoints = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨1, map_one c⟩, fun y => Subtype.ext (hf _ y.2)⟩
  rw [h3, ← Nat.card_eq_fintype_card] at h2
  intro h
  have h4 := (Nat.modEq_zero_iff_dvd.mpr h).symm.trans h2
  exact ht.one_lt.ne' (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp h4.symm))

/-- The action on a characteristic subgroup. -/
theorem act_sub {G X : Type*} [Group G] [Group X] (ρ : G →* MulAut X) (A : Subgroup X)
    (hA : A.Characteristic) : ∃ ρ' : G →* MulAut A, ∀ g x, ((ρ' g x : A) : X) = ρ g x := by
  have h1 : ∀ g : G, ∀ x ∈ A, ρ g x ∈ A := fun g x hx => by
    have := characteristic_iff_map_eq.mp hA (ρ g)
    rw [← this]; exact mem_map_of_mem _ hx
  refine ⟨MonoidHom.mk' (fun g =>
    { toFun := fun x => ⟨ρ g x, h1 g x x.2⟩
      invFun := fun x => ⟨ρ g⁻¹ x, h1 g⁻¹ x x.2⟩
      left_inv := fun x => Subtype.ext (by
        change ρ g⁻¹ (ρ g x) = x
        rw [← MulAut.mul_apply, ← map_mul]; simp)
      right_inv := fun x => Subtype.ext (by
        change ρ g (ρ g⁻¹ x) = x
        rw [← MulAut.mul_apply, ← map_mul]; simp)
      map_mul' := fun x y => Subtype.ext (map_mul (ρ g) _ _) }) fun a b =>
        MulEquiv.ext fun x => Subtype.ext (by
          change ρ (a * b) x = ρ a (ρ b x)
          rw [map_mul]; rfl), fun g x => rfl⟩

/-- The action on the quotient by a characteristic subgroup. -/
theorem act_quot {G X : Type*} [Group G] [Group X] (ρ : G →* MulAut X) (N : Subgroup X) [N.Normal]
    (hN : N.Characteristic) : ∃ ρ' : G →* MulAut (X ⧸ N), ∀ g (x : X), ρ' g x = (ρ g x : X) := by
  have h1 : ∀ g : G, N.map (ρ g : X →* X) = N := fun g => characteristic_iff_map_eq.mp hN (ρ g)
  refine ⟨MonoidHom.mk' (fun g => QuotientGroup.congr N N (ρ g) (h1 g)) fun a b => ?_,
    fun g x => rfl⟩
  refine MulEquiv.ext fun x => ?_
  induction x using QuotientGroup.induction_on with | H x => ?_
  change ((ρ (a * b) x : X) : X ⧸ N) = (ρ a (ρ b x) : X)
  rw [map_mul]; rfl

/-- A group of odd order is a `Z`-group if commuting elements of prime order `r` generate the same
subgroup. -/
theorem zgroup_of {G : Type*} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    (h : ∀ r : ℕ, r.Prime → ∀ a b : G, orderOf a = r → b ^ r = 1 → a * b = b * a →
      b ∈ zpowers a) : IsZGroup G := by
  refine ⟨fun r hr R => ?_⟩
  have : Fact r.Prime := ⟨hr⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · infer_instance
  have hr2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card.mp R.2)
    have h0 : n ≠ 0 := by
      rintro rfl
      exact (Finite.one_lt_card (α := R)).ne' (by simpa using hn)
    have h1 : 2 ∣ Nat.card G := (hn ▸ dvd_pow_self 2 h0).trans (card_subgroup_dvd_card (R : Subgroup G))
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h1)
  have hc : Nontrivial (center R) := R.2.center_nontrivial
  have hcp : IsPGroup r (center R) := R.2.to_subgroup _
  obtain ⟨z, hz⟩ : ∃ z : center R, orderOf z = r := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hcp
    have h0 : n ≠ 0 := by
      rintro rfl
      exact (Finite.one_lt_card (α := center R)).ne' (by simpa using hn)
    exact exists_prime_orderOf_dvd_card' r (hn ▸ dvd_pow_self r h0)
  obtain ⟨c, hc⟩ := uniq_cyc hr hr2 R.2 (z : R) (by rw [Subgroup.orderOf_coe, hz]) fun y hy => by
    have h1 : ((z : R) : G) * (y : G) = y * ((z : R) : G) :=
      congrArg Subtype.val (mem_center_iff.mp z.2 y).symm
    obtain ⟨n, hn⟩ := h r hr ((z : R) : G) y (by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz])
      (by simpa using congrArg Subtype.val hy) h1
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  exact ⟨c, hc⟩

/-- Commuting elements of prime order `r` of a group that acts freely on a nilpotent group generate
the same subgroup. -/
theorem free_uniq {G X : Type*} [Group G] [Finite G] [Group X] [Finite X] [Nontrivial X]
    (hX : Group.IsNilpotent X) (ρ : G →* MulAut X) (hf : ∀ g, g ≠ 1 → ∀ x, ρ g x = x → x = 1)
    {r : ℕ} (hr : r.Prime) {a b : G} (ha : orderOf a = r) (hb : b ^ r = 1) (hab : a * b = b * a) :
    b ∈ zpowers a := by
  by_contra hba
  have ha1 : a ≠ 1 := by rintro rfl; rw [orderOf_one] at ha; exact hr.one_lt.ne ha
  have hrX : ¬ r ∣ Nat.card X := free_cop (ρ a) hr
    (by rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]) (hf a ha1)
  obtain ⟨ρ', hρ'⟩ := act_sub ρ (center X) inferInstance
  have hnt : Nontrivial (center X) :=
    (nontrivial_iff_ne_bot _).mpr (Group.IsNilpotent.center_ne_bot _)
  have hf' : ∀ g, g ≠ 1 → ∀ v, ρ' g v = v → v = 1 := fun g hg v hv =>
    Subtype.ext (hf g hg v (by rw [← hρ', hv]))
  let _ : CommGroup (center X) := { (inferInstance : Group (center X)) with
    mul_comm := fun a b => (Subtype.ext (mem_center_iff.mp b.2 a)) }
  refine free_sq ρ' hr ha hb hab (hf' a ha1) (fun u hu => hf' _ fun h => hba ?_) fun v hv => ?_
  · rw [← inv_eq_of_mul_eq_one_right h]; exact inv_mem hu
  · rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hv) with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact absurd ((h ▸ orderOf_dvd_natCard v).trans (card_subgroup_dvd_card (center X))) hrX

/-- A `Z`-group with an automorphism that fixes only `1` is commutative. -/
theorem zgroup_comm {U : Type*} [Group U] [Finite U] [IsZGroup U] (σ : MulAut U)
    (hσ : ∀ u, σ u = u → u = 1) (a b : U) : a * b = b * a := by
  obtain ⟨c, hc⟩ := (IsZGroup.isCyclic_commutator (G := U)).exists_generator
  have hσC : ∀ x, σ x ∈ commutator U ↔ x ∈ commutator U := fun x => by
    have := characteristic_iff_comap_eq.mp (inferInstance : (commutator U).Characteristic) σ
    conv_rhs => rw [← this]
    rfl
  have h1 : ∀ u : U, ∀ x ∈ commutator U, (σ u * u⁻¹) * x = x * (σ u * u⁻¹) := by
    intro u
    obtain ⟨n, hn⟩ := hc ⟨u * c * u⁻¹, (inferInstance : (commutator U).Normal).conj_mem _ c.2 u⟩
    have hn' : (c : U) ^ n = u * c * u⁻¹ := congrArg Subtype.val hn
    have h2 : ∀ x ∈ commutator U, u * x * u⁻¹ = x ^ n := by
      intro x hx
      obtain ⟨m, hm⟩ := hc ⟨x, hx⟩
      have hm' : (c : U) ^ m = x := congrArg Subtype.val hm
      rw [← hm', ← conj_zpow, ← hn', zpow_comm]
    have h3 : ∀ x ∈ commutator U, σ u * x * (σ u)⁻¹ = x ^ n := by
      intro x hx
      obtain ⟨y, rfl⟩ := σ.surjective x
      have := congrArg σ (h2 y ((hσC y).mp hx))
      simpa using this
    intro x hx
    have h4 : u⁻¹ * x * u ∈ commutator U := by
      have := (inferInstance : (commutator U).Normal).conj_mem _ hx u⁻¹
      simpa using this
    have h5 := h3 _ h4
    rw [← h2 _ h4] at h5
    have h6 : σ u * u⁻¹ * x * (σ u * u⁻¹)⁻¹ = x := by
      calc _ = σ u * (u⁻¹ * x * u) * (σ u)⁻¹ := by group
        _ = _ := by rw [h5]; group
    exact mul_inv_eq_iff_eq_mul.mp h6
  have h2 : Function.Surjective fun u => σ u * u⁻¹ := by
    refine Finite.injective_iff_surjective.mp fun u v h => ?_
    have h3 : σ (v⁻¹ * u) = v⁻¹ * u := by
      have h : σ u * u⁻¹ = σ v * v⁻¹ := h
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h]; group
    exact (inv_mul_eq_one.mp (hσ _ h3)).symm
  have h3 : commutator U ≤ center U := fun x hx => mem_center_iff.mpr fun g => by
    obtain ⟨u, rfl⟩ := h2 g
    exact h1 u x hx
  have h4 : Group.IsNilpotent U := by
    refine Subgroup.isNilpotent_of_ker_le_center (Abelianization.of (G := U)) ?_
    rw [Abelianization.ker_of]; exact h3
  have h5 : IsCyclic U := inferInstance
  obtain ⟨g, hg⟩ := h5.exists_generator
  obtain ⟨m, rfl⟩ := hg a
  obtain ⟨n, rfl⟩ := hg b
  exact zpow_mul_comm g m n

/-- `b` has a fixed element in each commutative characteristic subgroup. -/
theorem fix_sub {G X : Type*} [Group G] [Finite G] [Group X] [Finite X] (ρ : G →* MulAut X)
    {r t : ℕ} (hr : r.Prime) (ht : t.Prime) {a b : G} (ha : orderOf a = r) (hb : orderOf b = t)
    (hab : b * a * b⁻¹ ∈ zpowers a) (hne : a * b ≠ b * a) (haf : ∀ x, ρ a x = x → x = 1)
    (A : Subgroup X) (hA : A.Characteristic) (hc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (hA0 : A ≠ ⊥) :
    ∃ x ∈ A, x ≠ 1 ∧ ρ b x = x := by
  by_contra hcon
  push Not at hcon
  have hrX : ¬ r ∣ Nat.card X := free_cop (ρ a) hr
    (by rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]) haf
  obtain ⟨ρ', hρ'⟩ := act_sub ρ A hA
  have hnt : Nontrivial A := (nontrivial_iff_ne_bot _).mpr hA0
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (hc a a.2 b b.2) }
  refine hne (free_comm ρ' hr ht ha hb hab (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_)
  · exact Subtype.ext (haf v (by rw [← hρ', hv]))
  · by_contra h
    exact hcon v v.2 (fun h1 => h (Subtype.ext h1)) (by rw [← hρ', hv])
  · rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hv) with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact absurd ((h ▸ orderOf_dvd_natCard v).trans (card_subgroup_dvd_card A)) hrX

/-- `b` has a fixed element outside each proper characteristic subgroup with commutative quotient. -/
theorem fix_quot {G X : Type*} [Group G] [Finite G] [Group X] [Finite X] (ρ : G →* MulAut X)
    {r t : ℕ} (hr : r.Prime) (ht : t.Prime) {a b : G} (ha : orderOf a = r) (hb : orderOf b = t)
    (hab : b * a * b⁻¹ ∈ zpowers a) (hne : a * b ≠ b * a) (haf : ∀ x, ρ a x = x → x = 1)
    (htX : ¬ t ∣ Nat.card X) (N : Subgroup X) (hN : N.Characteristic) (hc : commutator X ≤ N)
    (hN0 : N ≠ ⊤) : ∃ x, x ∉ N ∧ ρ b x = x := by
  by_contra hcon
  push Not at hcon
  have hrX : ¬ r ∣ Nat.card X := free_cop (ρ a) hr
    (by rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]) haf
  obtain ⟨ρ', hρ'⟩ := act_quot ρ N hN
  have hnt : Nontrivial (X ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN0
  have hinv : ∀ g : G, ∀ n ∈ N, ρ g n ∈ N := fun g x hx => by
    have := characteristic_iff_map_eq.mp hN (ρ g)
    rw [← this]; exact mem_map_of_mem _ hx
  have key : ∀ (g : G) (l : ℕ), l.Prime → orderOf g = l → ¬ l ∣ Nat.card X → ∀ x : X,
      ρ' g x = (x : X ⧸ N) → ∃ n ∈ N, ρ g (x * n) = x * n := by
    intro g l hl hg hlX x hx
    rw [hρ'] at hx
    exact lift (ρ g) hl (by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]) N (hinv g)
      (fun h => hlX (h.trans (card_subgroup_dvd_card N))) x (QuotientGroup.eq.mp hx.symm)
  let _ : CommGroup (X ⧸ N) := { (inferInstance : Group (X ⧸ N)) with
    mul_comm := fun u v => by
      induction u using QuotientGroup.induction_on with | H u => ?_
      induction v using QuotientGroup.induction_on with | H v => ?_
      change ((u * v : X) : X ⧸ N) = (v * u : X)
      refine QuotientGroup.eq.mpr (hc ?_)
      have h1 := commutator_mem_commutator (mem_top v⁻¹) (mem_top u⁻¹)
      rw [← _root_.commutator_def] at h1
      convert h1 using 1
      rw [commutatorElement_def]; group }
  refine hne (free_comm ρ' hr ht ha hb hab (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_)
  · induction v using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨n, hn, h1⟩ := key a r hr ha hrX x hv
    have h2 := haf _ h1
    exact (QuotientGroup.eq_one_iff x).mpr (by rw [eq_inv_of_mul_eq_one_left h2]; exact inv_mem hn)
  · induction v using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨n, hn, h1⟩ := key b t ht hb htX x hv
    by_contra h2
    exact hcon (x * n) (fun h3 => h2 ((QuotientGroup.eq_one_iff x).mpr
      ((mul_mem_cancel_right hn).mp h3))) h1
  · rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hv) with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact absurd ((h ▸ orderOf_dvd_natCard v).trans (card_quotient_dvd_card N)) hrX

/-- **The kernel is elementary abelian.** If `a` acts freely on the nilpotent group `X`, `b`
normalizes `⟨a⟩` and does not commute with `a`, and `b` has exactly `p` fixed elements, then `X` is an
elementary abelian `p`-group. -/
theorem elem {G X : Type*} [Group G] [Finite G] [Group X] [Finite X] [Nontrivial X]
    (hX : Group.IsNilpotent X) (ρ : G →* MulAut X)
    {r t p : ℕ} (hr : r.Prime) (ht : t.Prime) (hp : p.Prime) {a b : G} (ha : orderOf a = r)
    (hb : orderOf b = t) (hab : b * a * b⁻¹ ∈ zpowers a) (hne : a * b ≠ b * a)
    (haf : ∀ x, ρ a x = x → x = 1) (htX : ¬ t ∣ Nat.card X) (F : Subgroup X)
    (hF : ∀ x, x ∈ F ↔ ρ b x = x) (hFp : Nat.card F = p) :
    (∀ x y : X, x * y = y * x) ∧ ∀ x : X, x ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∀ A : Subgroup X, A.Characteristic → (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) → A ≠ ⊥ →
      F ≤ A := by
    intro A hA hc hA0
    obtain ⟨x, hx, hx1, hxb⟩ := fix_sub ρ hr ht ha hb hab hne haf A hA hc hA0
    have h2 : Nat.card (A ⊓ F : Subgroup X) ∣ p := hFp ▸ card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime hp).mp h2 with h | h
    · have h3 := card_eq_one.mp h
      have h4 : x ∈ A ⊓ F := ⟨hx, (hF x).mpr hxb⟩
      rw [h3] at h4
      exact absurd (mem_bot.mp h4) hx1
    · have h3 : A ⊓ F = F := eq_of_le_of_card_ge inf_le_right (by rw [h, hFp])
      exact inf_eq_right.mp h3
  have hsol : Group.IsSolvable X := inferInstance
  have h2 : commutator X = ⊥ := by
    by_contra h0
    -- the last nontrivial term of the lower central series
    obtain ⟨A, hA, hAz, hAc, hA0⟩ : ∃ A : Subgroup X, A.Characteristic ∧ A ≤ center X ∧
        A ≤ commutator X ∧ A ≠ ⊥ := by
      classical
      have hex : ∃ n, (⊤ : Subgroup X).lowerCentralSeries n = ⊥ :=
        Subgroup.nilpotent_iff_lowerCentralSeries.mp hX
      obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 2 := by
        have e0 : Nat.find hex ≠ 0 := fun h => by
          have := Nat.find_spec hex
          rw [h, Subgroup.lowerCentralSeries_zero] at this
          exact top_ne_bot this
        have e1 : Nat.find hex ≠ 1 := fun h => by
          have := Nat.find_spec hex
          rw [h, Subgroup.top_lowerCentralSeries_one] at this
          exact h0 this
        exact ⟨Nat.find hex - 2, by omega⟩
      have h5 := Nat.find_spec hex
      rw [hn] at h5
      refine ⟨(⊤ : Subgroup X).lowerCentralSeries (n + 1), inferInstance, fun x hx => ?_, ?_,
        Nat.find_min hex (by omega)⟩
      · refine mem_center_iff.mpr fun g => ?_
        have h6 := commutator_mem_commutator hx (mem_top g)
        rw [← Subgroup.lowerCentralSeries_succ, h5, mem_bot] at h6
        exact (commutatorElement_eq_one_iff_mul_comm.mp h6).symm
      · rw [← Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.lowerCentralSeries_antitone _ (show 1 ≤ n + 1 by omega)
    have h4 := h1 A hA (fun x _ y hy => mem_center_iff.mp (hAz hy) x) hA0
    obtain ⟨x, hx, hxb⟩ := fix_quot ρ hr ht ha hb hab hne haf htX (commutator X) inferInstance
      le_rfl (Group.IsSolvable.commutator_lt_top_of_nontrivial X).ne
    exact hx (hAc (h4 ((hF x).mpr hxb)))
  have hcomm : ∀ x y : X, x * y = y * x := by
    intro x y
    have h3 := commutator_mem_commutator (mem_top x) (mem_top y)
    rw [← _root_.commutator_def, h2, mem_bot] at h3
    exact commutatorElement_eq_one_iff_mul_comm.mp h3
  refine ⟨hcomm, ?_⟩
  let N : Subgroup X :=
    { carrier := {x | ∃ y, y ^ p = x}
      one_mem' := ⟨1, one_pow p⟩
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, (show Commute x y from hcomm x y).mul_pow p⟩
      inv_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x⁻¹, inv_pow x p⟩ }
  have hNc : N.Characteristic := characteristic_iff_map_le.mpr fun φ => by
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨φ y, (map_pow φ y p).symm⟩
  obtain ⟨z, hz⟩ : ∃ z : F, orderOf z = p := exists_prime_orderOf_dvd_card' p (hFp ▸ dvd_rfl)
  have hzp : (z : X) ^ p = 1 := by
    rw [← hz, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
  have hz1 : (z : X) ≠ 1 := fun h => hp.one_lt.ne (by
    rw [← hz, ← Subgroup.orderOf_coe, h, orderOf_one])
  have hNt : N ≠ ⊤ := by
    intro h
    have h3 : Function.Surjective fun x : X => x ^ p := fun x => (h ▸ mem_top x : x ∈ N)
    exact hz1 (Finite.injective_iff_surjective.mpr h3 (by simpa using hzp))
  have hN0 : N = ⊥ := by
    by_contra h0
    obtain ⟨x, hx, hxb⟩ := fix_quot ρ hr ht ha hb hab hne haf htX N hNc (h2 ▸ bot_le) hNt
    exact hx (h1 N hNc (fun x _ y _ => hcomm x y) h0 ((hF x).mpr hxb))
  intro x
  exact mem_bot.mp (hN0 ▸ (⟨x, rfl⟩ : x ^ p ∈ N))

/-- The structure `P U W` from a nilpotent kernel. -/
theorem partP {S : Type} [Group S] [Finite S] (hodd : Odd (Nat.card S)) {K U W : Subgroup S}
    (hK0 : K ≠ ⊥) (hKn : Group.IsNilpotent K) (hUK : U ≤ normalizer (K : Set S))
    (hWK : W ≤ normalizer (K : Set S)) (hWU : W ≤ normalizer (U : Set S)) (hU0 : U ≠ ⊥)
    (hq : (Nat.card W).Prime) (hcop : ¬ Nat.card W ∣ Nat.card K)
    (hWf : ∀ w ∈ W, w ≠ 1 → ∀ u ∈ U, w * u = u * w → u = 1)
    (hUf : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ K, u * x = x * u → x = 1)
    (hp : (Nat.card (K ⊓ centralizer (W : Set S) : Subgroup S)).Prime) :
    (∀ a ∈ K, ∀ b ∈ K, a * b = b * a) ∧
      (∀ a ∈ K, a ^ Nat.card (K ⊓ centralizer (W : Set S) : Subgroup S) = 1) ∧
      ∀ a ∈ U, ∀ b ∈ U, a * b = b * a := by
  have hKnt : Nontrivial K := (nontrivial_iff_ne_bot K).mpr hK0
  have hUnt : Nontrivial U := (nontrivial_iff_ne_bot U).mpr hU0
  have : Fact (Nat.card W).Prime := ⟨hq⟩
  obtain ⟨w, hw⟩ : ∃ w : W, orderOf w = Nat.card W := exists_prime_orderOf_dvd_card' _ dvd_rfl
  have hw1 : (w : S) ≠ 1 := fun h => hq.one_lt.ne (by
    rw [← hw, ← Subgroup.orderOf_coe, h, orderOf_one])
  have hwg : ∀ v ∈ W, v ∈ zpowers (w : S) := by
    intro v hv
    have h1 : zpowers w = ⊤ := eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hw])
    obtain ⟨n, hn⟩ := (h1 ▸ mem_top (⟨v, hv⟩ : W) : (⟨v, hv⟩ : W) ∈ zpowers w)
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  -- `U` is a `Z`-group, so it is commutative
  let ρU : U →* MulAut K := K.normalizerMonoidHom.comp (inclusion hUK)
  have hρU : ∀ (g : U) (k : K), ((ρU g k : K) : S) = g * k * (g : S)⁻¹ := fun g k => rfl
  have hfU : ∀ g : U, g ≠ 1 → ∀ x, ρU g x = x → x = 1 := fun g hg x hx =>
    Subtype.ext (hUf g g.2 (fun h => hg (Subtype.ext h)) x x.2
      (mul_inv_eq_iff_eq_mul.mp (by rw [← hρU, hx])))
  have hodU : Odd (Nat.card U) := hodd.of_dvd_nat (card_subgroup_dvd_card U)
  have hZ : IsZGroup U := zgroup_of hodU fun r hr a b ha hb hab => free_uniq hKn ρU hfU hr ha hb hab
  let σ : MulAut U := U.normalizerMonoidHom ⟨w, hWU w.2⟩
  have hσ : ∀ u : U, ((σ u : U) : S) = w * u * (w : S)⁻¹ := fun u => rfl
  have hσf : ∀ u, σ u = u → u = 1 := fun u hu => Subtype.ext (hWf w w.2 hw1 u u.2
    (mul_inv_eq_iff_eq_mul.mp (by rw [← hσ, hu])))
  have hUc := zgroup_comm σ hσf
  -- an element of prime order in `U`
  obtain ⟨r, hr, hrU⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := U)).ne'
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' r hrU
  have hu1 : u ≠ 1 := by rintro rfl; rw [orderOf_one] at hu; exact hr.one_lt.ne hu
  have huw : (w : S) * u * (w : S)⁻¹ ∈ zpowers (u : S) := by
    obtain ⟨n, hn⟩ := free_uniq hKn ρU hfU hr hu (b := σ u)
      (by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]) (hUc _ _)
    exact ⟨n, by simpa [hσ] using congrArg Subtype.val hn⟩
  -- the action of `U W` on `K`
  let ρ : ↥(U ⊔ W) →* MulAut K := K.normalizerMonoidHom.comp (inclusion (sup_le hUK hWK))
  have hρ : ∀ (g : ↥(U ⊔ W)) (k : K), ((ρ g k : K) : S) = g * k * (g : S)⁻¹ := fun g k => rfl
  have hF : ∀ x : K, x ∈ (K ⊓ centralizer (W : Set S)).subgroupOf K ↔
      ρ ⟨w, mem_sup_right w.2⟩ x = x := by
    intro x
    rw [mem_subgroupOf]
    constructor
    · intro h
      refine Subtype.ext ?_
      rw [hρ]
      exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_iff.mp h.2 w w.2)
    · intro h
      have h1 : Commute (w : S) x := mul_inv_eq_iff_eq_mul.mp (by
        have := congrArg Subtype.val h
        rwa [hρ] at this)
      refine ⟨x.2, mem_centralizer_iff.mpr fun v hv => ?_⟩
      obtain ⟨n, rfl⟩ := hwg v hv
      exact (h1.zpow_left n).eq
  obtain ⟨h1, h2⟩ := elem hKn ρ hr hq hp (a := ⟨u, mem_sup_left u.2⟩) (b := ⟨w, mem_sup_right w.2⟩)
    (by rw [Subgroup.orderOf_mk, Subgroup.orderOf_coe, hu])
    (by rw [Subgroup.orderOf_mk, Subgroup.orderOf_coe, hw])
    (by
      obtain ⟨n, hn⟩ := huw
      exact ⟨n, Subtype.ext (by simpa using hn)⟩)
    (fun h => hu1 (Subtype.ext (hWf w w.2 hw1 u u.2 (congrArg Subtype.val h).symm)))
    (fun x hx => Subtype.ext (hUf u u.2 (fun h => hu1 (Subtype.ext h)) x x.2
      (mul_inv_eq_iff_eq_mul.mp (by
        have := congrArg Subtype.val hx
        rwa [hρ] at this)))) hcop _ hF
    (Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv)
  exact ⟨fun a ha b hb => congrArg Subtype.val (h1 ⟨a, ha⟩ ⟨b, hb⟩),
    fun a ha => by simpa using congrArg Subtype.val (h2 ⟨a, ha⟩),
    fun a ha b hb => congrArg Subtype.val (hUc ⟨a, ha⟩ ⟨b, hb⟩)⟩

/-- A complement that acts freely on `K` gives a Frobenius group. -/
theorem partF {S : Type} [Group S] [Finite S] {K E : Subgroup S} (hEK : E ≤ normalizer (K : Set S))
    (hf : ∀ e ∈ E, e ≠ 1 → ∀ x ∈ K, e * x = x * e → x = 1) :
    ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ (K ⊔ E) ≤ K := by
  rintro x hx hx1 m ⟨hmx, hm⟩
  obtain ⟨k, hk, e, he, rfl⟩ := mem_sup' hEK hm
  by_cases he1 : e = 1
  · rw [he1, mul_one]; exact hk
  exfalso
  have hN : ∀ y : K, e * (y : S)⁻¹ * e⁻¹ ∈ K := fun y =>
    (mem_normalizer_iff.mp (hEK he) _).mp (inv_mem y.2)
  let f : K → K := fun y => ⟨y * (e * (y : S)⁻¹ * e⁻¹), mul_mem y.2 (hN y)⟩
  have hfi : Function.Injective f := by
    intro y z h
    have h1 : (y : S) * (e * (y : S)⁻¹ * e⁻¹) = z * (e * (z : S)⁻¹ * e⁻¹) := congrArg Subtype.val h
    have h2 : e * ((z : S)⁻¹ * y) = (z : S)⁻¹ * y * e := by
      have h3 : (z : S)⁻¹ * (y * (e * (y : S)⁻¹ * e⁻¹)) * (e * y) = (z : S)⁻¹ * y * e := by group
      rw [← h3, h1]; group
    exact (Subtype.ext (inv_mul_eq_one.mp (hf e he he1 _ (mul_mem (inv_mem z.2) y.2) h2))).symm
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hfi ⟨k, hk⟩
  have hy' : (y : S) * (e * (y : S)⁻¹ * e⁻¹) = k := congrArg Subtype.val hy
  have h1 : k * e = y * e * (y : S)⁻¹ := by rw [← hy']; group
  have h2 : (k * e) * x = x * (k * e) := mem_centralizer_singleton_iff.mp hmx
  have h3 : e * ((y : S)⁻¹ * x * y) = (y : S)⁻¹ * x * y * e := by
    have h4 : e * ((y : S)⁻¹ * x * y) = (y : S)⁻¹ * ((y * e * (y : S)⁻¹) * x) * y := by group
    rw [h4, ← h1, h2, h1]; group
  have h4 := hf e he he1 _ (mul_mem (mul_mem (inv_mem y.2) hx) y.2) h3
  refine hx1 ?_
  have h5 : x = y * ((y : S)⁻¹ * x * y) * (y : S)⁻¹ := by group
  rw [h5, h4]; group

/-- If the complement `E` has no noncyclic subgroup of order `r ^ 2`, a subgroup of the same exponent
is the whole of `E`. -/
theorem rankF {S : Type} [Group S] [Finite S] (hodd : Odd (Nat.card S)) {E E0 : Subgroup S}
    (h0 : E0 ≤ E) (he : Monoid.exponent E0 = Monoid.exponent E)
    (hr : ¬ ∃ r, r.Prime ∧ ∃ a ∈ E, ∃ b ∈ E, a ^ r = 1 ∧ b ^ r = 1 ∧ a * b = b * a ∧ a ≠ 1 ∧
      b ∉ zpowers a) : E0 = E := by
  have hZ : IsZGroup E := zgroup_of (hodd.of_dvd_nat (card_subgroup_dvd_card E))
    fun r hrp a b ha hb hab => by
      by_contra hba
      refine hr ⟨r, hrp, a, a.2, b, b.2, ?_, by simpa using congrArg Subtype.val hb,
        congrArg Subtype.val hab, ?_, ?_⟩
      · rw [← ha, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
      · intro h
        rw [← Subgroup.orderOf_coe, h, orderOf_one] at ha
        exact hrp.one_lt.ne ha
      · rintro ⟨n, hn⟩
        exact hba ⟨n, Subtype.ext (by simpa using hn)⟩
  refine eq_of_le_of_card_ge h0 (Nat.le_of_dvd Nat.card_pos ?_)
  rw [← IsZGroup.exponent_eq_card, ← he]
  exact Group.exponent_dvd_nat_card

/-- **Local analysis.** Each maximal subgroup has type F, `M = K E` with `K` a nilpotent normal
Hall subgroup, a normal abelian subgroup of `E` that contains each `C_E(x)`, and a subgroup `E₀` of `E`
of the same exponent that acts freely on `K`; or it has type P, `M = K U W`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ M : Subgroup S, IsCoatom M →
    (∃ K E : Subgroup S, M = K ⊔ E ∧
      K ≠ ⊥ ∧ Group.IsNilpotent K ∧ E ≤ normalizer (K : Set S) ∧
      (Nat.card K).Coprime (Nat.card E) ∧
      (∃ A ≤ E, E ≤ normalizer (A : Set S) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ E ≤ A) ∧
      (∃ E₀ ≤ E, Monoid.exponent E₀ = Monoid.exponent E ∧
        ∀ e ∈ E₀, e ≠ 1 → ∀ x ∈ K, e * x = x * e → x = 1)) ∨
    ∃ K U W : Subgroup S, M = K ⊔ U ⊔ W ∧
      K ≠ ⊥ ∧ Group.IsNilpotent K ∧ U ≤ normalizer (K : Set S) ∧ W ≤ normalizer (K : Set S) ∧
      W ≤ normalizer (U : Set S) ∧ (Nat.card K).Coprime (Nat.card U) ∧
      (Nat.card (K ⊔ U : Subgroup S)).Coprime (Nat.card W) ∧ IsCyclic W ∧ W ≠ ⊥ ∧
      K ⊓ centralizer (W : Set S) ≠ ⊥ ∧
      (∀ w ∈ W, w ≠ 1 → (K ⊔ U) ⊓ centralizer {w} ≤ K ⊓ centralizer (W : Set S)) ∧
      (U ≠ ⊥ → (Nat.card W).Prime)

/-- **Type F, noncyclic case.** If the complement `E` has a noncyclic subgroup of order `r ^ 2`,
it acts freely on `K`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ K E : Subgroup S, IsCoatom (K ⊔ E) →
    K ≠ ⊥ → Group.IsNilpotent K → E ≤ normalizer (K : Set S) →
    (Nat.card K).Coprime (Nat.card E) →
    (∃ A ≤ E, E ≤ normalizer (A : Set S) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
        ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ E ≤ A) →
    (∃ E₀ ≤ E, Monoid.exponent E₀ = Monoid.exponent E ∧
        ∀ e ∈ E₀, e ≠ 1 → ∀ x ∈ K, e * x = x * e → x = 1) →
    (∃ r, r.Prime ∧ ∃ a ∈ E, ∃ b ∈ E, a ^ r = 1 ∧ b ^ r = 1 ∧ a * b = b * a ∧ a ≠ 1 ∧
        b ∉ zpowers a) →
    ∀ e ∈ E, e ≠ 1 → ∀ x ∈ K, e * x = x * e → x = 1

/-- **There is no maximal subgroup of type V.** -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ K W : Subgroup S, IsCoatom (K ⊔ W) →
    K ≠ ⊥ → Group.IsNilpotent K → W ≤ normalizer (K : Set S) →
    (Nat.card K).Coprime (Nat.card W) → IsCyclic W → W ≠ ⊥ → K ⊓ centralizer (W : Set S) ≠ ⊥ →
    (∀ w ∈ W, w ≠ 1 → K ⊓ centralizer {w} ≤ centralizer (W : Set S)) → False

/-- **Types II to IV.** `U` acts freely on `K` and `C_K(W)` has prime order. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ K U W : Subgroup S, IsCoatom (K ⊔ U ⊔ W) →
    K ≠ ⊥ → Group.IsNilpotent K → U ≤ normalizer (K : Set S) → W ≤ normalizer (K : Set S) →
    W ≤ normalizer (U : Set S) → (Nat.card K).Coprime (Nat.card U) →
    (Nat.card (K ⊔ U : Subgroup S)).Coprime (Nat.card W) → K ⊓ centralizer (W : Set S) ≠ ⊥ →
    (∀ w ∈ W, w ≠ 1 → (K ⊔ U) ⊓ centralizer {w} ≤ K ⊓ centralizer (W : Set S)) → U ≠ ⊥ →
    (Nat.card W).Prime →
    (∀ u ∈ U, u ≠ 1 → ∀ x ∈ K, u * x = x * u → x = 1) ∧
      (Nat.card (K ⊓ centralizer (W : Set S) : Subgroup S)).Prime

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 S _ _ _ hodd hsol hloc hx huniq M hM
  rcases h1 S hodd hsol hloc hx huniq M hM with ⟨K, E, rfl, a1, a2, a3, a4, a5, a6⟩ |
    ⟨K, U, W, rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  · left
    have hf : ∀ e ∈ E, e ≠ 1 → ∀ x ∈ K, e * x = x * e → x = 1 := by
      by_cases hr : ∃ r, r.Prime ∧ ∃ a ∈ E, ∃ b ∈ E, a ^ r = 1 ∧ b ^ r = 1 ∧ a * b = b * a ∧
          a ≠ 1 ∧ b ∉ zpowers a
      · exact h2 S hodd hsol hloc hx huniq K E hM a1 a2 a3 a4 a5 a6 hr
      · obtain ⟨E0, c1, c2, c3⟩ := a6
        rwa [rankF hodd c1 c2 hr] at c3
    exact ⟨K, le_sup_left, a1, a2, sup_le le_normalizer a3, partF a3 hf⟩
  · right
    have hU0 : U ≠ ⊥ := by
      rintro rfl
      rw [sup_bot_eq] at hM b7 b11
      exact h3 S hodd hsol hloc hx huniq K W hM b1 b2 b4 b7 b8 b9 b10
        fun w hw hw1 => (b11 w hw hw1).trans inf_le_right
    have hW := b12 hU0
    obtain ⟨hf, hp⟩ := h4 S hodd hsol hloc hx huniq K U W hM b1 b2 b3 b4 b5 b6 b7 b10 b11 hU0 hW
    have hcop : (Nat.card K).Coprime (Nat.card W) :=
      b7.coprime_dvd_left (card_dvd_of_le le_sup_left)
    have hWf : ∀ w ∈ W, w ≠ 1 → ∀ u ∈ U, w * u = u * w → u = 1 := by
      intro w hw hw1 u hu h
      have h5 := (b11 w hw hw1 ⟨mem_sup_right hu, mem_centralizer_singleton_iff.mpr h.symm⟩).1
      have h6 : u ∈ K ⊓ U := ⟨h5, hu⟩
      rwa [(disjoint_of_coprime_natCard b6).eq_bot, mem_bot] at h6
    obtain ⟨c1, c2, c3⟩ := partP hodd b1 b2 b3 b4 b5 hU0 hW
      (fun h => hW.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h dvd_rfl))) hWf hf hp
    refine ⟨_, _, K, U, W, rfl, hp, hW, fun h => ?_, c1, c2, hU0, c3, b3, hf, rfl, b4, b5, hWf, rfl⟩
    have h7 := card_dvd_of_le (inf_le_left : K ⊓ centralizer (W : Set S) ≤ K)
    rw [h] at h7
    exact hW.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h7 dvd_rfl))

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
