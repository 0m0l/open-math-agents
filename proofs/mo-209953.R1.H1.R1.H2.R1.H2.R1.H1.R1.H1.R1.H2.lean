import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Feit, Hall and Thompson: nilpotent centralizers

A finite simple group of odd order with solvable proper subgroups in which the centralizer of each
nontrivial element is nilpotent is commutative.

1. `struct`: a solvable subgroup `N` that normalizes a `p`-group acts on a minimal normal subgroup
   `V`. Elements of order prime to `p` act freely on `V`. So a normal subgroup of prime order `q` of
   the image exists, and fixed points of `p`-elements have index more than `p`.
2. `J_normal`: the elementary abelian subgroups of maximal order of a Sylow subgroup of `N`
   centralize `V`. So the subgroup `J` that they generate is normal in `N`.
3. `syl_ti`: distinct Sylow `p`-subgroups intersect trivially, by induction and transfer.
4. `local_data`: nilpotent Hall subgroups with trivial intersections cover the group.
5. `nilpotent_case`: only the linear characters of these Hall subgroups are used. Their induced
   characters give families of exceptional characters (`star`). The count in `numeric` uses
   the orders of the largest commutative quotients (`proj_ineq`) and gives a contradiction. No
   coherence theorem is necessary for the nonlinear characters.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

/-! ### Elements of prime power order and nilpotent subgroups -/

/-- The order of `x` is a power of `p`. -/
def PE {G : Type*} [Group G] (p : ℕ) (x : G) : Prop := ∃ k : ℕ, x ^ p ^ k = 1

theorem PE.coprime {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {x y : G} (hx : PE p x)
    (hy : ¬ p ∣ orderOf y) : (orderOf x).Coprime (orderOf y) := by
  obtain ⟨k, hk⟩ := hx
  exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hk)
    (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hy))

theorem PE.not_dvd {G : Type*} [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x : G} (hx : PE q x) : ¬ p ∣ orderOf x := by
  obtain ⟨k, hk⟩ := hx
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
    (hp.dvd_of_dvd_pow (h.trans (orderOf_dvd_of_pow_eq_one hk))))

theorem PE.eq_one {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {x : G} (hx : PE p x)
    (hy : ¬ p ∣ orderOf x) : x = 1 := by
  have h := hx.coprime hp hy
  rw [Nat.coprime_self] at h
  exact orderOf_eq_one_iff.mp h

theorem PE.map {G H : Type*} [Group G] [Group H] {p : ℕ} {x : G} (hx : PE p x) (f : G →* H) :
    PE p (f x) := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, by rw [← map_pow, hk, map_one]⟩

theorem PE.conj {G : Type*} [Group G] {p : ℕ} {x : G} (hx : PE p x) (g : G) :
    PE p (g * x * g⁻¹) := hx.map (MulAut.conj g).toMonoidHom

theorem PE.zpowers {G : Type*} [Group G] {p : ℕ} {x : G} (hx : PE p x) :
    IsPGroup p (Subgroup.zpowers x) := by
  obtain ⟨k, hk⟩ := hx
  rintro ⟨_, n, rfl⟩
  refine ⟨k, Subtype.ext ?_⟩
  change (x ^ n) ^ p ^ k = 1
  rw [← zpow_natCast, zpow_comm, zpow_natCast, hk, one_zpow]

theorem PE.of_mem {G : Type*} [Group G] {p : ℕ} {S : Subgroup G} (hS : IsPGroup p S) {x : G}
    (hx : x ∈ S) : PE p x := by
  obtain ⟨k, hk⟩ := hS ⟨x, hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

theorem isP_of {G : Type*} [Group G] {p : ℕ} {S : Subgroup G} (h : ∀ x ∈ S, PE p x) :
    IsPGroup p S := fun x => by
  obtain ⟨k, hk⟩ := h x x.2
  exact ⟨k, Subtype.ext hk⟩

/-- A power of `x` that is a `p`-element, with exponent prime to `p`. -/
theorem p_part {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x : G) :
    ∃ m : ℕ, ¬ p ∣ m ∧ PE p (x ^ m) := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' p hp.ne_one
  exact ⟨m, hm, k, by rw [← pow_mul, mul_comm, ← h, pow_orderOf_eq_one]⟩

/-- A power of `x` of order prime to `p`, with exponent a power of `p`. -/
theorem p'_part {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (x : G) :
    ∃ k : ℕ, ¬ p ∣ orderOf (x ^ p ^ k) := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' p hp.ne_one
  refine ⟨k, fun hd => hm (hd.trans ?_)⟩
  exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, ← h, pow_orderOf_eq_one])

theorem pi_comm {ι : Type*} {J : ι → Type*} {Q : ∀ i, J i → Type*} [∀ i j, Group (Q i j)]
    {p : ι → ℕ} (hp : ∀ i, (p i).Prime) (hQ : ∀ i j (z : Q i j), PE (p i) z)
    (a b : ∀ i j, Q i j) (hco : (orderOf a).Coprime (orderOf b)) : a * b = b * a := by
  funext i j
  have h1 : orderOf (a i j) ∣ orderOf a := orderOf_map_dvd
      ((Pi.evalMonoidHom (Q i) j).comp (Pi.evalMonoidHom (fun i => ∀ j, Q i j) i)) a
  have h2 : orderOf (b i j) ∣ orderOf b := orderOf_map_dvd
      ((Pi.evalMonoidHom (Q i) j).comp (Pi.evalMonoidHom (fun i => ∀ j, Q i j) i)) b
  change a i j * b i j = b i j * a i j
  by_cases h : p i ∣ orderOf (a i j)
  · have h3 : ¬ p i ∣ orderOf (b i j) := fun h' =>
      (hp i).one_lt.ne' (Nat.dvd_one.mp (hco ▸ Nat.dvd_gcd (h.trans h1) (h'.trans h2)))
    rw [PE.eq_one (hp i) (hQ i j _) h3]; simp
  · rw [PE.eq_one (hp i) (hQ i j _) h]; simp

theorem nil_comm {G : Type*} [Group G] [Finite G] (C : Subgroup G) (hC : Group.IsNilpotent C)
    {x y : G} (hx : x ∈ C) (hy : y ∈ C) (hco : (orderOf x).Coprime (orderOf y)) :
    x * y = y * x := by
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := C)).out 0 4 |>.mp hC
  have h1 : (orderOf (e.symm ⟨x, hx⟩)).Coprime (orderOf (e.symm ⟨y, hy⟩)) := by
    rw [MulEquiv.orderOf_eq, MulEquiv.orderOf_eq, Subgroup.orderOf_mk, Subgroup.orderOf_mk]
    exact hco
  have h2 := pi_comm (fun p => Nat.prime_of_mem_primeFactors p.2) (fun _ P z => P.isPGroup' z)
    _ _ h1
  rw [← map_mul, ← map_mul] at h2
  exact congrArg Subtype.val (e.symm.injective h2)

/-- The `p`-elements of a nilpotent subgroup form a `p`-subgroup. -/
theorem nil_syl {G : Type*} [Group G] [Finite G] (C : Subgroup G) (hC : Group.IsNilpotent C)
    {p : ℕ} (hp : p.Prime) : ∃ S : Subgroup G, IsPGroup p S ∧ ∀ x, x ∈ S ↔ x ∈ C ∧ PE p x := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p C := default
  have hn : (P : Subgroup C).Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := C)).out 0 3 rfl rfl).mp hC p this P
  refine ⟨(P : Subgroup C).map C.subtype, P.isPGroup'.map _, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, PE.of_mem (P.isPGroup'.map C.subtype) (Subgroup.mem_map_of_mem _ hy)⟩
  · rintro ⟨hx, k, hk⟩
    have h1 : PE p (⟨x, hx⟩ : C) := ⟨k, Subtype.ext hk⟩
    obtain ⟨Q, hQ⟩ := h1.zpowers.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq C Q P
    have h2 : (⟨x, hx⟩ : C) ∈ (P : Subgroup C) := by
      have h3 := Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) (Q : Subgroup C)
        (hQ (Subgroup.mem_zpowers _))
      have h4 : g * ⟨x, hx⟩ * g⁻¹ ∈ (P : Subgroup C) := by rw [← hg]; exact h3
      have h5 := hn.conj_mem _ h4 g⁻¹
      simpa [mul_assoc] using h5
    exact ⟨_, h2, rfl⟩

theorem le_norm {G : Type*} [Group G] {N W : Subgroup G}
    (h : ∀ n ∈ N, ∀ x ∈ W, n * x * n⁻¹ ∈ W) : N ≤ Subgroup.normalizer (W : Set G) := by
  intro n hn
  rw [Subgroup.mem_normalizer_iff]
  refine fun x => ⟨h n hn x, fun hx => ?_⟩
  have := h _ (N.inv_mem hn) _ hx
  simpa [mul_assoc] using this

theorem norm_conj {G : Type*} [Group G] {N W : Subgroup G}
    (h : N ≤ Subgroup.normalizer (W : Set G)) {n x : G} (hn : n ∈ N) (hx : x ∈ W) :
    n * x * n⁻¹ ∈ W := (Subgroup.mem_normalizer_iff.mp (h hn) x).mp hx

theorem mem_cent {G : Type*} [Group G] {x y : G} :
    y ∈ Subgroup.centralizer {x} ↔ y * x = x * y := Subgroup.mem_centralizer_singleton_iff

/-! ### Groups that act on an elementary abelian group -/

/-- Commuting automorphisms `a`, `b` of prime order `q` such that every nontrivial product fixes
only `1`: then `b` is a power of `a`. -/
theorem free_cyclic {V : Type*} [CommGroup V] [Finite V] [Nontrivial V] {q : ℕ} (hq : q.Prime)
    (hqV : ∀ v : V, v ^ q = 1 → v = 1) {a b : MulAut V} (hab : a * b = b * a)
    (ha : a ^ q = 1) (hb : b ^ q = 1) (ha1 : a ≠ 1)
    (hfree : ∀ c : MulAut V, c ^ q = 1 → c * a = a * c → c * b = b * c →
      (∃ i j : ℕ, c = a ^ i * b ^ j) → c ≠ 1 → ∀ v, c v = v → v = 1) :
    b ∈ Subgroup.zpowers a := by
  by_contra hbn
  obtain ⟨v, hv⟩ := exists_ne (1 : V)
  apply hv
  have hC : Commute a b := hab
  -- the norm of a free element is trivial
  have hnorm : ∀ c : MulAut V, c ^ q = 1 → (∀ v, c v = v → v = 1) → ∀ v,
      ∏ j ∈ Finset.range q, (c ^ j) v = 1 := by
    intro c hc hf v
    apply hf
    rw [map_prod]
    have h1 : ∀ j, c ((c ^ j) v) = (c ^ (j + 1)) v := fun j => by rw [pow_succ']; rfl
    simp_rw [h1]
    have h2 := Finset.prod_range_succ (fun j => (c ^ j) v) q
    have h3 := Finset.prod_range_succ' (fun j => (c ^ j) v) q
    rw [h3] at h2
    rw [hc, pow_zero] at h2
    exact mul_right_cancel h2
  have hij : ∀ i j : ℕ, (a ^ i * b ^ j) ^ q = 1 := fun i j => by
    rw [(hC.pow_pow i j).mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul,
      ha, hb, one_pow, one_pow, one_mul]
  have hfr : ∀ i j : ℕ, a ^ i * b ^ j ≠ 1 → ∀ v, (a ^ i * b ^ j) v = v → v = 1 := by
    intro i j hne
    refine hfree _ (hij i j) ?_ ?_ ⟨i, j, rfl⟩ hne
    · exact (((Commute.refl a).pow_left i).mul_left (hC.symm.pow_left j)).eq
    · exact ((hC.pow_left i).mul_left ((Commute.refl b).pow_left j)).eq
  have h1 : ∀ i : ℕ, ∏ j ∈ Finset.range q, ((a ^ i * b) ^ j) v = 1 := by
    intro i
    have h := hij i 1
    have h' := hfr i 1
    rw [pow_one] at h h'
    refine hnorm _ h (h' fun h0 => hbn ?_) v
    have : b = (a ^ i)⁻¹ := (inv_eq_of_mul_eq_one_right h0).symm
    rw [this]
    exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) i)
  have h2 : ∏ j ∈ Finset.range q, ∏ i ∈ Finset.range q, ((a ^ i * b) ^ j) v = 1 := by
    rw [Finset.prod_comm]; exact Finset.prod_eq_one fun i _ => h1 i
  have ha' : ∀ w, ∏ i ∈ Finset.range q, (a ^ i) w = 1 := by
    refine hnorm a ha ?_
    have := hfr 1 0
    simp only [pow_one, pow_zero, mul_one] at this
    exact this ha1
  have h3 : ∀ j ∈ Finset.range q, j ≠ 0 → ∏ i ∈ Finset.range q, ((a ^ i * b) ^ j) v = 1 := by
    intro j hj hj0
    have hjq : j < q := Finset.mem_range.mp hj
    have hcop : Nat.Coprime j q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hjq)).symm
    have e1 : ∀ i, ((a ^ i * b) ^ j) v = (a ^ (i * j % q)) ((b ^ j) v) := by
      intro i
      rw [(hC.pow_left i).mul_pow, ← pow_mul, ← pow_eq_pow_mod _ ha]; rfl
    simp_rw [e1]
    rw [← ha' ((b ^ j) v)]
    refine Finset.prod_nbij (fun i => i * j % q) ?_ ?_ ?_ fun _ _ => rfl
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)
    · intro i hi i' hi' h
      have h4 : i * j ≡ i' * j [MOD q] := h
      have h5 := Nat.ModEq.cancel_right_of_coprime (by rwa [Nat.coprime_comm] at hcop) h4
      exact Nat.ModEq.eq_of_lt_of_lt h5 (Finset.mem_range.mp hi) (Finset.mem_range.mp hi')
    · refine Finset.surjOn_of_injOn_of_card_le _ ?_ ?_ le_rfl
      · intro i _; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))
      · intro i hi i' hi' h
        have h4 : i * j ≡ i' * j [MOD q] := h
        have h5 := Nat.ModEq.cancel_right_of_coprime (by rwa [Nat.coprime_comm] at hcop) h4
        exact Nat.ModEq.eq_of_lt_of_lt h5 (Finset.mem_range.mp hi) (Finset.mem_range.mp hi')
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_range.mpr hq.pos) h3] at h2
  simp only [pow_zero, MulAut.one_apply, Finset.prod_const, Finset.card_range] at h2
  exact hqV v h2

theorem card_fix {q : ℕ} (hq : q.Prime) {V : Type*} [Group V] [Finite V] {a : MulAut V}
    (ha : PE q a) (hf : ∀ v, a v = v → v = 1) : q ∣ Nat.card V - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h := ha.zpowers.card_modEq_card_fixedPoints V
  have h1 : Nat.card (MulAction.fixedPoints (Subgroup.zpowers a) V) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨1, fun g => map_one (g : MulAut V)⟩⟩⟩
    rw [hf x (x.2 ⟨a, Subgroup.mem_zpowers a⟩), hf y (y.2 ⟨a, Subgroup.mem_zpowers a⟩)]
  rw [h1] at h
  exact (Nat.modEq_iff_dvd' Nat.card_pos).mp h.symm

theorem ab_normal {B : Type*} [Group B] [Finite B] [Nontrivial B] (h : Group.IsSolvable B) :
    ∃ K : Subgroup B, K.Normal ∧ K ≠ ⊥ ∧ ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
  have hex : ∃ n, derivedSeries B n = ⊥ := h.solvable
  classical
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, derivedSeries_zero] at h1
    exact top_ne_bot h1
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨derivedSeries B n, derivedSeries_normal B n, Nat.find_min hex (by omega), ?_⟩
  intro x hx y hy
  rw [hn, Nat.succ_eq_add_one, derivedSeries_succ] at h1
  have h2 := Subgroup.commutator_mem_commutator hx hy
  rw [h1, Subgroup.mem_bot] at h2
  exact commutatorElement_eq_one_iff_mul_comm.mp h2

/-- A solvable group `B` of odd order acts faithfully on an elementary abelian `p`-group `V`,
elements of order prime to `p` act freely and do not commute with `p`-elements, and no normal
subgroup is a `p`-group. Then a homomorphism to a cyclic group is injective on `p`-elements, and
the fixed points of a `p`-element have index more than `p`. -/
theorem abstract_struct {V : Type} [CommGroup V] [Finite V] [Nontrivial V] {p : ℕ}
    (hp : p.Prime) (hp2 : Odd p) (hV : ∀ v : V, v ^ p = 1) (B : Subgroup (MulAut V))
    (hB : Group.IsSolvable B) (hodd : Odd (Nat.card B))
    (h1 : ∀ b ∈ B, b ≠ 1 → ¬ p ∣ orderOf b → ∀ v, b v = v → v = 1)
    (h2 : ∀ W : Subgroup B, W.Normal → IsPGroup p W → W = ⊥)
    (h3 : ∀ t ∈ B, ∀ y ∈ B, PE p t → ¬ p ∣ orderOf y → t * y = y * t → t = 1 ∨ y = 1) :
    ∃ (Y : Type) (_ : CommGroup Y) (_ : IsCyclic Y) (_ : Finite Y) (θ : B →* Y),
      (∀ t : B, PE p t → θ t = 1 → t = 1) ∧
      (∀ t : B, PE p t → t ≠ 1 → ∀ L : Subgroup V, (∀ v ∈ L, (t : MulAut V) v = v) →
        Nat.card V ≤ p * Nat.card L → False) := by
  rcases subsingleton_or_nontrivial B with hs | hs
  · exact ⟨Unit, inferInstance, inferInstance, inferInstance, 1,
      fun t _ _ => Subsingleton.elim _ _, fun t _ ht => absurd (Subsingleton.elim t 1) ht⟩
  have hpf : Fact p.Prime := ⟨hp⟩
  have hVp : IsPGroup p V := fun v => ⟨1, by rw [pow_one]; exact hV v⟩
  obtain ⟨K, hKn, hKb, hKc⟩ := ab_normal hB
  have hK1 : Nat.card K ≠ 1 := fun h => hKb (Subgroup.eq_bot_of_card_eq K h)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hK1
  have hqf : Fact q.Prime := ⟨hq⟩
  let Ω : Subgroup B :=
    { carrier := {x | x ∈ K ∧ x ^ q = 1}
      mul_mem' := fun {x y} hx hy => ⟨K.mul_mem hx.1 hy.1, by
        rw [(show Commute x y from hKc x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]⟩
      one_mem' := ⟨K.one_mem, one_pow _⟩
      inv_mem' := fun {x} hx => ⟨K.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hΩn : Ω.Normal := ⟨fun x hx g => ⟨hKn.conj_mem x hx.1 g, by
    rw [conj_pow, hx.2]; group⟩⟩
  obtain ⟨a0, ha0⟩ := exists_prime_orderOf_dvd_card' (G := K) q hqd
  have hao : orderOf (a0 : B) = q := by rw [Subgroup.orderOf_coe, ha0]
  obtain ⟨a, haK, hao⟩ : ∃ a : B, a ∈ K ∧ orderOf a = q := ⟨_, a0.2, hao⟩
  have haΩ : a ∈ Ω := ⟨haK, by rw [← hao, pow_orderOf_eq_one]⟩
  have ha1 : a ≠ 1 := fun h => by rw [h, orderOf_one] at hao; exact hq.one_lt.ne hao
  have hqp : q ≠ p := by
    rintro rfl
    have := h2 Ω hΩn (isP_of fun x hx => ⟨1, by rw [pow_one]; exact hx.2⟩)
    rw [this, Subgroup.mem_bot] at haΩ
    exact ha1 haΩ
  have hΩo : ∀ x ∈ Ω, ¬ p ∣ orderOf (x : MulAut V) := fun x hx => by
    refine PE.not_dvd hp hq (Ne.symm hqp) ⟨1, ?_⟩
    rw [pow_one]; exact_mod_cast hx.2
  have hcoe1 : ∀ x : B, x ≠ 1 → (x : MulAut V) ≠ 1 := fun x hx h => hx (Subtype.ext h)
  have hfree : ∀ x ∈ Ω, x ≠ 1 → ∀ v, (x : MulAut V) v = v → v = 1 := fun x hx hx1 =>
    h1 x x.2 (hcoe1 x hx1) (hΩo x hx)
  have hqV : ∀ v : V, v ^ q = 1 → v = 1 := by
    intro v hv
    refine PE.eq_one hq (p := q) ⟨1, by rw [pow_one]; exact hv⟩ ?_
    exact PE.not_dvd hq hp hqp ⟨1, by rw [pow_one]; exact hV v⟩
  have hΩz : ∀ b ∈ Ω, b ∈ Subgroup.zpowers a := by
    intro b hb
    have hab : a * b = b * a := hKc a haΩ.1 b hb.1
    have := free_cyclic hq hqV (a := (a : MulAut V)) (b := (b : MulAut V))
      (by exact_mod_cast hab) (by exact_mod_cast haΩ.2) (by exact_mod_cast hb.2) (hcoe1 a ha1) ?_
    · obtain ⟨n, hn⟩ := this
      exact ⟨n, Subtype.ext (by simpa using hn)⟩
    · rintro c - - - ⟨i, j, rfl⟩ hc1
      have := hfree (a ^ i * b ^ j) (Ω.mul_mem (Ω.pow_mem haΩ i) (Ω.pow_mem hb j)) (fun h => hc1 (by
        simpa using congrArg Subtype.val h))
      simpa using this
  have hΩeq : Ω = Subgroup.zpowers a :=
    le_antisymm hΩz (Subgroup.zpowers_le.mpr haΩ)
  have hΩc : Nat.card Ω = q := by rw [hΩeq, Nat.card_zpowers, hao]
  have hcyc : IsCyclic Ω := isCyclic_of_prime_card hΩc
  have hqo : Odd q := hodd.of_dvd_nat (hΩc ▸ Subgroup.card_subgroup_dvd_card Ω)
  let ψ : B →* MulAut Ω := MulAut.conjNormal
  let f := IsCyclic.mulAutMulEquiv Ω
  have hcf : Fact (Nat.card Ω).Prime := ⟨hΩc ▸ hq⟩
  -- a `p`-element that centralizes `a` is trivial
  have hta : ∀ t : B, PE p t → t * a = a * t → t = 1 := by
    intro t ht h
    rcases h3 t t.2 a a.2 (ht.map B.subtype) (hΩo a haΩ) (by exact_mod_cast h) with h | h
    · exact Subtype.ext h
    · exact absurd (Subtype.ext h) ha1
  have hψ : ∀ t : B, PE p t → ψ t = 1 → t = 1 := by
    intro t ht h
    apply hta t ht
    have h4 := congrArg (fun φ : MulAut Ω => ((φ ⟨a, haΩ⟩ : Ω) : B)) h
    simp only [ψ, MulAut.conjNormal_apply, MulAut.one_apply] at h4
    exact mul_inv_eq_iff_eq_mul.mp h4
  refine ⟨(ZMod (Nat.card Ω))ˣ, inferInstance, inferInstance, inferInstance,
    f.toMonoidHom.comp ψ, ?_, ?_⟩
  · intro t ht h
    apply hψ t ht
    apply f.injective
    rw [map_one]; exact h
  · intro t ht ht1 L hL hcard
    -- `p` divides `q - 1`
    have hpq : p ∣ q - 1 := by
      have h4 : ¬ ¬ p ∣ orderOf (ψ t) := fun h => ht1 (hψ t ht ((ht.map ψ).eq_one hp h))
      push Not at h4
      have h5 := h4.trans (orderOf_dvd_natCard (ψ t))
      rwa [IsCyclic.card_mulAut, hΩc, Nat.totient_prime hq] at h5
    -- `q` divides `|V| - 1`
    have hqV1 : q ∣ Nat.card V - 1 :=
      card_fix hq (a := (a : MulAut V)) ⟨1, by rw [pow_one]; exact_mod_cast haΩ.2⟩ (hfree a haΩ ha1)
    -- the fixed points and their image under `a` are independent
    have hLL : Nat.card L * Nat.card L ≤ Nat.card V := by
      rw [← Nat.card_prod]
      apply Nat.card_le_card_of_injective (fun x : L × L => (x.1 : V) * (a : MulAut V) x.2)
      rintro ⟨x, y⟩ ⟨x', y'⟩ h
      simp only at h
      let c : B := a * t * a⁻¹ * t⁻¹
      have hcΩ : c ∈ Ω := by
        have : c = a * (t * a⁻¹ * t⁻¹) := by simp only [c]; group
        rw [this]
        exact Ω.mul_mem haΩ (hΩn.conj_mem _ (Ω.inv_mem haΩ) t)
      have hc1 : c ≠ 1 := by
        intro h
        apply ht1
        apply hta t ht
        have : a * t = c * (t * a) := by simp only [c]; group
        rw [this, h, one_mul]
      have hu : ((x' : V))⁻¹ * x = 1 := by
        apply hfree c hcΩ hc1
        have e1 : ((x' : V))⁻¹ * x = (a : MulAut V) ((y' : V) * (y : V)⁻¹) := by
          rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_assoc,
            mul_inv_cancel, mul_one]
        have e2 : (t : MulAut V) (((x' : V))⁻¹ * x) = ((x' : V))⁻¹ * x :=
          hL _ (L.mul_mem (L.inv_mem x'.2) x.2)
        have e3 : (t : MulAut V) ((y' : V) * (y : V)⁻¹) = (y' : V) * (y : V)⁻¹ :=
          hL _ (L.mul_mem y'.2 (L.inv_mem y.2))
        have e2' : ((t : MulAut V))⁻¹ (((x' : V))⁻¹ * x) = ((x' : V))⁻¹ * x := by
          conv_lhs => rw [← e2]
          exact MulAut.inv_apply_self V _ _
        have e4 : ((c : B) : MulAut V) = (a : MulAut V) * t * (a : MulAut V)⁻¹ * (t : MulAut V)⁻¹ := by
          simp [c]
        rw [e4]
        simp only [MulAut.mul_apply]
        rw [e2', e1, MulAut.inv_apply_self, e3]
      have hx : x = x' := Subtype.ext (inv_mul_eq_one.mp hu).symm
      subst hx
      have h5 := (a : MulAut V).injective (mul_left_cancel h)
      exact Prod.ext rfl (Subtype.ext h5)
    have hLp : Nat.card L ≤ p := by
      have : 0 < Nat.card L := Nat.card_pos
      exact Nat.le_of_mul_le_mul_right (hLL.trans hcard) this
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hVp
    have hm2 : m ≤ 2 := by
      have : p ^ m ≤ p ^ 2 := by rw [← hm, pow_two]; exact hcard.trans (Nat.mul_le_mul_left p hLp)
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp this
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hm
      exact (Finite.one_lt_card (α := V)).ne' hm
    rw [hm] at hqV1
    have h6 : q ∣ p ^ 2 - 1 := hqV1.trans (Nat.pow_sub_one_dvd_pow_sub_one p (by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with h | h <;> simp [h]))
    have h7 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have := Nat.sq_sub_sq p 1; simpa using this
    rw [h7] at h6
    obtain ⟨r, hr⟩ := hpq
    obtain ⟨u, hu⟩ := hp2
    obtain ⟨w, hw⟩ := hqo
    have hq2 := hq.two_le
    have hp3 := hp.two_le
    have hr2 : 2 ≤ r := by
      rcases r with _ | _ | r
      · omega
      · omega
      · omega
    have h8 : p * 2 ≤ p * r := Nat.mul_le_mul_left p hr2
    rcases hq.dvd_mul.mp h6 with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega

/-- Fixed points of a `p`-group on a nontrivial `p`-group. -/
theorem exists_fixed {A V : Type*} [Group A] [Group V] [Finite V] [Nontrivial V]
    [MulDistribMulAction A V] {p : ℕ} (hp : p.Prime) (hA : IsPGroup p A) (hV : IsPGroup p V) :
    ∃ v : V, v ≠ 1 ∧ ∀ a : A, a • v = v := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ Nat.card V := by
    obtain ⟨n, hn, h⟩ := hV.nontrivial_iff_card.mp inferInstance
    rw [h]; exact dvd_pow_self p hn.ne'
  obtain ⟨v, hv, h⟩ := hA.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hd
    (a := 1) (fun a => smul_one a)
  exact ⟨v, fun h' => h h'.symm, hv⟩

/-- A minimal invariant subgroup. -/
theorem min_inv {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (N D : Subgroup G)
    (hD : IsPGroup p D) (hD1 : D ≠ ⊥) (hND : N ≤ Subgroup.normalizer (D : Set G)) :
    ∃ V : Subgroup G, V ≤ D ∧ V ≠ ⊥ ∧ N ≤ Subgroup.normalizer (V : Set G) ∧
      (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧ (∀ x ∈ V, x ^ p = 1) ∧
      ∀ W ≤ V, W ≠ ⊥ → N ≤ Subgroup.normalizer (W : Set G) → W = V := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨V, ⟨hVD, hV1, hNV⟩, hmin⟩ := Set.Finite.exists_minimal
    (s := {V : Subgroup G | V ≤ D ∧ V ≠ ⊥ ∧ N ≤ Subgroup.normalizer (V : Set G)})
    (Set.toFinite _) ⟨D, le_rfl, hD1, hND⟩
  have hm : ∀ W ≤ V, W ≠ ⊥ → N ≤ Subgroup.normalizer (W : Set G) → W = V := fun W hW h1 h2 =>
    le_antisymm hW (hmin ⟨hW.trans hVD, h1, h2⟩ hW)
  have hVp : IsPGroup p V := hD.to_le hVD
  have hVn : Nontrivial V := (Subgroup.nontrivial_iff_ne_bot V).mpr hV1
  have hcom : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := by
    let Z : Subgroup G := (Subgroup.center V).map V.subtype
    have hZ : Z = V := by
      apply hm
      · exact Subgroup.map_subtype_le _
      · have := hVp.center_nontrivial
        rw [Ne, Subgroup.map_eq_bot_iff_of_injective _ V.subtype_injective]
        exact (Subgroup.nontrivial_iff_ne_bot _).mp this
      · apply le_norm
        rintro n hn _ ⟨z, hz, rfl⟩
        have hzn := norm_conj hNV hn z.2
        refine ⟨⟨_, hzn⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_center_iff]
        intro w
        have hw := norm_conj hNV (N.inv_mem hn) w.2
        have h := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨_, hw⟩)
        simp only [Subgroup.coe_mul] at h
        apply Subtype.ext
        change (w : G) * (n * z * n⁻¹) = n * z * n⁻¹ * w
        calc (w : G) * (n * z * n⁻¹) = n * (n⁻¹ * w * n⁻¹⁻¹ * z) * n⁻¹ := by group
          _ = n * (z * (n⁻¹ * w * n⁻¹⁻¹)) * n⁻¹ := by rw [h]
          _ = _ := by group
    intro x hx y hy
    rw [← hZ] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨y, hy⟩)).symm
  refine ⟨V, hVD, hV1, hNV, hcom, ?_, hm⟩
  let W : Subgroup G :=
    { carrier := {x | x ∈ V ∧ x ^ p = 1}
      mul_mem' := fun {x y} hx hy => ⟨V.mul_mem hx.1 hy.1, by
        rw [(show Commute x y from hcom x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]⟩
      one_mem' := ⟨V.one_mem, one_pow _⟩
      inv_mem' := fun {x} hx => ⟨V.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hW : W = V := by
    apply hm W (fun x hx => hx.1)
    · intro h
      obtain ⟨n, hn, hc⟩ := hVp.nontrivial_iff_card.mp hVn
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := V) p (hc ▸ dvd_pow_self p hn.ne')
      have hxW : (x : G) ∈ W := ⟨x.2, by
        rw [← hx, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]⟩
      rw [h, Subgroup.mem_bot] at hxW
      rw [(Subtype.ext hxW : x = 1), orderOf_one] at hx
      exact hp.one_lt.ne hx
    · apply le_norm
      rintro n hn x ⟨hx, hxp⟩
      exact ⟨norm_conj hNV hn hx, by rw [conj_pow, hxp]; group⟩
  intro x hx
  rw [← hW] at hx
  exact hx.2

/-- The structure of a solvable subgroup `N` that normalizes a nontrivial `p`-group `D`, in a group
of odd order with nilpotent centralizers. -/
theorem struct {G : Type} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    (hCN : ∀ x : G, x ≠ 1 → Group.IsNilpotent (Subgroup.centralizer {x})) {p : ℕ} (hp : p.Prime)
    (N D : Subgroup G) (hN : Group.IsSolvable N) (hD : IsPGroup p D) (hD1 : D ≠ ⊥)
    (hND : N ≤ Subgroup.normalizer (D : Set G)) :
    ∃ V : Subgroup G, V ≤ D ∧ V ≠ ⊥ ∧ N ≤ Subgroup.normalizer (V : Set G) ∧
      (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧ (∀ x ∈ V, x ^ p = 1) ∧
      ∃ (Y : Type) (_ : CommGroup Y) (_ : IsCyclic Y) (_ : Finite Y) (θ : N →* Y),
        (∀ t : N, PE p t → θ t = 1 → ∀ v ∈ V, (t : G) * v = v * t) ∧
        (∀ t : N, PE p t → (∃ v ∈ V, (t : G) * v ≠ v * t) → ∀ L ≤ V,
          (∀ v ∈ L, (t : G) * v = v * t) → Nat.card V ≤ p * Nat.card L → False) := by
  have hpf : Fact p.Prime := ⟨hp⟩
  obtain ⟨V, hVD, hV1, hNV, hcom, hVe, hmin⟩ := min_inv hp N D hD hD1 hND
  refine ⟨V, hVD, hV1, hNV, hcom, hVe, ?_⟩
  have hVp : IsPGroup p V := hD.to_le hVD
  have hVn : Nontrivial V := (Subgroup.nontrivial_iff_ne_bot V).mpr hV1
  have hpo : Odd p := by
    obtain ⟨n, hn, hc⟩ := hVp.nontrivial_iff_card.mp hVn
    exact hodd.of_dvd_nat ((hc ▸ dvd_pow_self p hn.ne').trans (Subgroup.card_subgroup_dvd_card V))
  let _ : CommGroup V := { mul_comm := fun a b => Subtype.ext (hcom a a.2 b b.2) }
  let ρ : N →* MulAut V := V.normalizerMonoidHom.comp (Subgroup.inclusion hNV)
  have hρ : ∀ (n : N) (v : V), ((ρ n v : V) : G) = n * v * (n : G)⁻¹ := fun n v => rfl
  have hfix : ∀ (n : N) (v : V), ρ n v = v ↔ (n : G) * v = v * n := by
    intro n v
    rw [← mul_inv_eq_iff_eq_mul, ← hρ]
    exact ⟨fun h => congrArg _ h, fun h => Subtype.ext h⟩
  have hρ1 : ∀ n : N, ρ n = 1 ↔ ∀ v ∈ V, (n : G) * v = v * n := by
    intro n
    constructor
    · intro h v hv
      exact (hfix n ⟨v, hv⟩).mp (by rw [h]; rfl)
    · intro h
      ext v
      exact congrArg _ ((hfix n v).mpr (h v v.2))
  have hVPE : ∀ v ∈ V, PE p v := fun v hv => ⟨1, by rw [pow_one]; exact hVe v hv⟩
  have hne1 : ∀ v : V, v ≠ 1 → (v : G) ≠ 1 := fun v hv h => hv (Subtype.ext h)
  -- elements of order prime to `p` act freely
  have free : ∀ n : N, ¬ p ∣ orderOf (ρ n) → ∀ v : V, v ≠ 1 → ρ n v = v → ρ n = 1 := by
    intro n hn v hv hnv
    obtain ⟨k, hk⟩ := p'_part hp (n : G)
    have h1 : ((n : G) ^ p ^ k) * v = v * (n : G) ^ p ^ k :=
      (show Commute (n : G) v from (hfix n v).mp hnv).pow_left _
    have h2 : ρ (n ^ p ^ k) = 1 := by
      rw [hρ1]
      intro w hw
      have h3 := nil_comm _ (hCN v (hne1 v hv)) (mem_cent.mpr (hcom w hw v v.2))
        (mem_cent.mpr h1) ((hVPE w hw).coprime hp hk)
      exact h3.symm
    rw [map_pow] at h2
    exact PE.eq_one hp ⟨k, h2⟩ hn
  -- normal `p`-subgroups act trivially
  have triv : ∀ W : Subgroup ρ.range, W.Normal → IsPGroup p W → W = ⊥ := by
    intro W hWn hWp
    let F : Subgroup G :=
      { carrier := {x | ∃ v : V, (v : G) = x ∧ ∀ b ∈ W, (b : MulAut V) v = v}
        mul_mem' := by
          rintro _ _ ⟨v, rfl, hv⟩ ⟨w, rfl, hw⟩
          exact ⟨v * w, rfl, fun b hb => by rw [map_mul, hv b hb, hw b hb]⟩
        one_mem' := ⟨1, rfl, fun b _ => map_one _⟩
        inv_mem' := by
          rintro _ ⟨v, rfl, hv⟩
          exact ⟨v⁻¹, rfl, fun b hb => by rw [map_inv, hv b hb]⟩ }
    have hF : F = V := by
      apply hmin
      · rintro _ ⟨v, rfl, -⟩; exact v.2
      · obtain ⟨v, hv1, hv⟩ := exists_fixed (A := W) (V := V) hp hWp hVp
        intro h
        have : (v : G) ∈ F := ⟨v, rfl, fun b hb => hv ⟨b, hb⟩⟩
        rw [h, Subgroup.mem_bot] at this
        exact hne1 v hv1 this
      · apply le_norm
        rintro n hn _ ⟨v, rfl, hv⟩
        refine ⟨ρ ⟨n, hn⟩ v, hρ _ v, fun b hb => ?_⟩
        have h := hv _ (hWn.conj_mem b hb (⟨ρ ⟨n, hn⟩, ⟨_, rfl⟩⟩ : ρ.range)⁻¹)
        have h' := congrArg (ρ ⟨n, hn⟩) h
        simpa using h'
    rw [Subgroup.eq_bot_iff_forall]
    intro b hb
    apply Subtype.ext
    ext v
    have hvF : (v : G) ∈ F := by rw [hF]; exact v.2
    obtain ⟨w, hw, h⟩ := hvF
    have hwv : w = v := Subtype.ext hw
    rw [hwv] at h
    exact congrArg _ (h b hb)
  -- commuting elements
  have comm : ∀ t : N, PE p (ρ t) → ∀ y : N, ¬ p ∣ orderOf (ρ y) → ρ t * ρ y = ρ y * ρ t →
      ρ t = 1 ∨ ρ y = 1 := by
    intro t0 ht0 y0 hy0 h0
    by_contra hcon
    push Not at hcon
    obtain ⟨ht1, hy1⟩ := hcon
    by_cases hC : ∃ e : N, ρ e = 1 ∧ ¬ p ∣ orderOf e ∧ e ≠ 1
    · -- all `p`-elements centralize `V`
      obtain ⟨e, he, hep, he1⟩ := hC
      have he1' : (e : G) ≠ 1 := fun h => he1 (Subtype.ext h)
      obtain ⟨S, hS, hSm⟩ := nil_syl _ (hCN e he1') hp
      have hall : ∀ s : N, PE p s → (s : G) ∈ S := by
        intro s hs
        rw [hSm]
        refine ⟨?_, hs.map N.subtype⟩
        obtain ⟨v, hv1, hv⟩ := exists_fixed (A := Subgroup.zpowers (ρ s)) (V := V) hp
          (hs.map ρ).zpowers hVp
        have h1 : ρ s v = v := hv ⟨_, Subgroup.mem_zpowers _⟩
        have h2 := nil_comm _ (hCN v (hne1 v hv1)) (x := s) (y := e)
          (mem_cent.mpr ((hfix s v).mp h1)) (mem_cent.mpr ((hρ1 e).mp he v v.2))
          ((hs.map N.subtype).coprime hp (by rwa [← Subgroup.orderOf_coe] at hep))
        exact mem_cent.mpr h2
      let F : Subgroup N := Subgroup.closure {s | PE p s}
      have hFn : F.Normal := by
        apply Subgroup.Normal.mk
        intro s hs g
        have h2 : F.map (MulAut.conj g).toMonoidHom ≤ F := by
          rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
          intro s hs
          exact Subgroup.subset_closure (hs.conj g)
        exact h2 ⟨s, hs, rfl⟩
      have hFS : F ≤ S.comap N.subtype := by
        rw [Subgroup.closure_le]
        exact fun s hs => hall s hs
      have hFp : IsPGroup p F := isP_of fun x hx => by
        obtain ⟨k, hk⟩ := PE.of_mem hS (hFS hx)
        exact ⟨k, Subtype.ext hk⟩
      have hW := triv (F.map ρ.rangeRestrict)
        (hFn.map _ ρ.rangeRestrict_surjective) (hFp.map _)
      obtain ⟨m, hm, hmp⟩ := p_part hp t0
      have h3 : ρ (t0 ^ m) = 1 := by
        have h4 : ρ.rangeRestrict (t0 ^ m) ∈ F.map ρ.rangeRestrict :=
          Subgroup.mem_map_of_mem _ (Subgroup.subset_closure hmp)
        rw [hW, Subgroup.mem_bot] at h4
        exact congrArg Subtype.val h4
      rw [map_pow] at h3
      exact ht1 (ht0.eq_one hp fun h => hm (h.trans (orderOf_dvd_of_pow_eq_one h3)))
    · push Not at hC
      -- an element of prime power order
      have hyo : orderOf (ρ y0) ≠ 1 := fun h => hy1 (orderOf_eq_one_iff.mp h)
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hyo
      have hqf : Fact q.Prime := ⟨hq⟩
      have hpq : p ≠ q := by rintro rfl; exact hy0 hqd
      obtain ⟨m, hm, hmq⟩ := p_part hq y0
      set y := y0 ^ m with hydef
      have hy1' : ρ y ≠ 1 := by
        rw [hydef, map_pow]
        intro h
        exact hm (hqd.trans (orderOf_dvd_of_pow_eq_one h))
      have hyt : ρ y * ρ t0 * (ρ y)⁻¹ = ρ t0 := by
        rw [mul_inv_eq_iff_eq_mul, hydef, map_pow]
        exact ((show Commute (ρ t0) (ρ y0) from h0).pow_right m).eq.symm
      -- the coset
      let X := {g : N // ρ g = ρ t0}
      let act : MulAction (Subgroup.zpowers y) X :=
        { smul := fun a g => ⟨a * g.1 * (a : N)⁻¹, by
            have hle : Subgroup.zpowers y ≤
                (Subgroup.centralizer {ρ t0}).comap ρ := by
              rw [Subgroup.zpowers_le, Subgroup.mem_comap, mem_cent]
              exact mul_inv_eq_iff_eq_mul.mp hyt
            have h := mem_cent.mp (Subgroup.mem_comap.mp (hle a.2))
            rw [map_mul, map_mul, map_inv, g.2, h, mul_inv_cancel_right]⟩
          one_smul := fun g => Subtype.ext (by
            change ((1 : Subgroup.zpowers y) : N) * g.1 * ((1 : Subgroup.zpowers y) : N)⁻¹ = _
            simp)
          mul_smul := fun a b g => Subtype.ext (by
            change ((a * b : Subgroup.zpowers y) : N) * g.1 * ((a * b : Subgroup.zpowers y) : N)⁻¹
              = a * (b * g.1 * (b : N)⁻¹) * (a : N)⁻¹
            simp [mul_assoc]) }
      have hkp : IsPGroup p ρ.ker := isP_of fun c hc => by
        obtain ⟨k, hk⟩ := p'_part hp c
        exact ⟨k, hC _ (by rw [map_pow, MonoidHom.mem_ker.mp hc, one_pow]) hk⟩
      have hXc : Nat.card X = Nat.card ρ.ker := by
        refine Nat.card_congr ⟨fun g => ⟨t0⁻¹ * g.1, ?_⟩, fun c => ⟨t0 * c, ?_⟩, ?_, ?_⟩
        · rw [MonoidHom.mem_ker, map_mul, map_inv, g.2, inv_mul_cancel]
        · rw [map_mul, MonoidHom.mem_ker.mp c.2, mul_one]
        · intro g; exact Subtype.ext (by simp)
        · intro c; exact Subtype.ext (by simp)
      have hXq : ¬ q ∣ Nat.card X := by
        obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hkp
        rw [hXc, hn]
        intro h
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm
      obtain ⟨g, hg⟩ := hmq.zpowers.nonempty_fixed_point_of_prime_not_dvd_card X hXq
      have hgy : y * g.1 * y⁻¹ = g.1 := congrArg Subtype.val (hg ⟨y, Subgroup.mem_zpowers y⟩)
      obtain ⟨r, hr, hrp⟩ := p_part hp g.1
      set t := g.1 ^ r with htdef
      have ht1' : ρ t ≠ 1 := by
        rw [htdef, map_pow, g.2]
        intro h
        exact ht1 (ht0.eq_one hp fun h' => hr (h'.trans (orderOf_dvd_of_pow_eq_one h)))
      have hty : t * y = y * t := by
        have : Commute y g.1 := mul_inv_eq_iff_eq_mul.mp hgy
        exact (this.pow_right r).eq.symm
      have ht1G : (t : G) ≠ 1 := fun h => ht1' (by
        have : t = 1 := Subtype.ext h
        rw [this, map_one])
      obtain ⟨v, hv1, hv⟩ := exists_fixed (A := Subgroup.zpowers (ρ t)) (V := V) hp
        (hrp.map ρ).zpowers hVp
      have h1 : ρ t v = v := hv ⟨_, Subgroup.mem_zpowers _⟩
      have hyp : ¬ p ∣ orderOf (y : G) := PE.not_dvd hp hq hpq (hmq.map N.subtype)
      have h2 := nil_comm _ (hCN t ht1G) (x := v) (y := y)
        (mem_cent.mpr ((hfix t v).mp h1).symm) (mem_cent.mpr (congrArg Subtype.val hty).symm)
        ((hVPE v v.2).coprime hp hyp)
      exact hy1' (free y (PE.not_dvd hp hq hpq (hmq.map ρ)) v hv1 ((hfix y v).mpr h2.symm))
  obtain ⟨Y, i1, i2, i3, θ, hθ1, hθ2⟩ := abstract_struct hp hpo
    (fun v : V => Subtype.ext (hVe v v.2)) ρ.range
    (Group.isSolvable_of_surjective ρ.rangeRestrict_surjective)
    (hodd.of_dvd_nat ((Subgroup.card_range_dvd ρ).trans (Subgroup.card_subgroup_dvd_card N)))
    (by
      rintro _ ⟨n, rfl⟩ hb1 hbp v hv
      by_contra hv1
      exact hb1 (free n hbp v hv1 hv))
    triv
    (by
      rintro _ ⟨t, rfl⟩ _ ⟨y, rfl⟩ ht hy h
      exact comm t ht y hy h)
  refine ⟨Y, i1, i2, i3, θ.comp ρ.rangeRestrict, ?_, ?_⟩
  · intro t ht h
    exact (hρ1 t).mp (congrArg Subtype.val (hθ1 _ (ht.map _) h))
  · rintro t ht ⟨v, hv, hvt⟩ L hL hLt hc
    refine hθ2 (ρ.rangeRestrict t) (ht.map _) (fun h => hvt ?_) (L.subgroupOf V) ?_ ?_
    · exact (hρ1 t).mp (congrArg Subtype.val h) v hv
    · intro w hw
      exact (hfix t w).mpr (hLt w hw)
    · rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL).toEquiv]

/-! ### The Thompson subgroup -/

/-- Elementary abelian `p`-subgroups. -/
def EA {G : Type*} [Group G] (p : ℕ) (A : Subgroup G) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ ∀ x ∈ A, x ^ p = 1

/-- Elementary abelian subgroups of `T` of maximal order. -/
def ME {G : Type*} [Group G] (p : ℕ) (T A : Subgroup G) : Prop :=
  A ≤ T ∧ EA p A ∧ ∀ B ≤ T, EA p B → Nat.card B ≤ Nat.card A

/-- The subgroup generated by the elementary abelian subgroups of maximal order. -/
def J {G : Type*} [Group G] (p : ℕ) (T : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | ∃ A, ME p T A ∧ x ∈ A}

/-- The conjugate subgroup. -/
def co {G : Type*} [Group G] (g : G) (T : Subgroup G) : Subgroup G :=
  T.map (MulAut.conj g).toMonoidHom

theorem mem_co {G : Type*} [Group G] {g x : G} {T : Subgroup G} :
    x ∈ co g T ↔ g⁻¹ * x * g ∈ T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * (MulAut.conj g).toMonoidHom y * g = y := by
      change g⁻¹ * (g * y * g⁻¹) * g = y
      group
    rw [this]; exact hy
  · intro h
    refine ⟨_, h, ?_⟩
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    group

theorem co_card {G : Type*} [Group G] (g : G) (T : Subgroup G) :
    Nat.card (co g T) = Nat.card T :=
  (Nat.card_congr (T.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm

theorem co_mono {G : Type*} [Group G] (g : G) {S T : Subgroup G} (h : S ≤ T) : co g S ≤ co g T :=
  Subgroup.map_mono h

theorem co_co {G : Type*} [Group G] (g h : G) (T : Subgroup G) : co g (co h T) = co (g * h) T := by
  ext x; simp only [mem_co, mul_inv_rev, mul_assoc]

theorem co_one {G : Type*} [Group G] (T : Subgroup G) : co 1 T = T := by
  ext x; simp [mem_co]

theorem co_inv_le {G : Type*} [Group G] {g : G} {S T : Subgroup G} (h : S ≤ co g T) :
    co g⁻¹ S ≤ T := by
  have := co_mono g⁻¹ h
  rwa [co_co, inv_mul_cancel, co_one] at this

theorem EA.co {G : Type*} [Group G] {p : ℕ} {A : Subgroup G} (h : EA p A) (g : G) :
    EA p (co g A) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, h.1 x hx y hy]
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, h.2 x hx, map_one]

theorem ME.co {G : Type*} [Group G] {p : ℕ} {T A : Subgroup G} (h : ME p T A) (g : G) :
    ME p (co g T) (co g A) := by
  refine ⟨co_mono g h.1, h.2.1.co g, fun B hB hBe => ?_⟩
  have := h.2.2 _ (co_inv_le hB) (hBe.co g⁻¹)
  rwa [co_card, ← co_card g A] at this

theorem J_co_le {G : Type*} [Group G] {p : ℕ} (T : Subgroup G) (g : G) :
    co g (J p T) ≤ J p (co g T) := by
  rw [co, Subgroup.map_le_iff_le_comap, J, Subgroup.closure_le]
  rintro x ⟨A, hA, hx⟩
  exact Subgroup.subset_closure ⟨_, hA.co g, Subgroup.mem_map_of_mem _ hx⟩

theorem J_co {G : Type*} [Group G] {p : ℕ} (T : Subgroup G) (g : G) :
    J p (co g T) = co g (J p T) := by
  refine le_antisymm ?_ (J_co_le T g)
  have h := co_mono g (J_co_le (p := p) (co g T) g⁻¹)
  rwa [co_co, co_co, mul_inv_cancel, inv_mul_cancel, co_one, co_one] at h

theorem co_eq_iff {G : Type*} [Group G] {g : G} {T : Subgroup G} :
    co g T = T ↔ g ∈ Subgroup.normalizer (T : Set G) := by
  constructor
  · intro h
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      rw [← h]
      exact Subgroup.mem_map_of_mem _ hx
    · intro hx
      rw [← h, mem_co] at hx
      convert hx using 1
      group
  · intro h
    ext x
    rw [mem_co]
    have := Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ h) x
    rw [inv_inv] at this
    exact this.symm

theorem J_le {G : Type*} [Group G] {p : ℕ} (T : Subgroup G) : J p T ≤ T := by
  rw [J, Subgroup.closure_le]
  rintro x ⟨A, hA, hx⟩
  exact hA.1 hx

theorem J_ne {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (T : Subgroup G)
    (hT : IsPGroup p T) (hT1 : T ≠ ⊥) : J p T ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have hTn : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT1
  obtain ⟨n, hn, hc⟩ := hT.nontrivial_iff_card.mp hTn
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := T) p (hc ▸ dvd_pow_self p hn.ne')
  rw [← Subgroup.orderOf_coe] at hx
  have hE : EA p (Subgroup.zpowers (x : G)) := by
    constructor
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact (Commute.refl (x : G)).zpow_zpow i j
    · rintro _ ⟨i, rfl⟩
      change ((x : G) ^ i) ^ p = 1
      rw [← zpow_natCast, zpow_comm, zpow_natCast, ← hx, pow_orderOf_eq_one, one_zpow]
  obtain ⟨A, ⟨hA1, hA2⟩, hmax⟩ := Set.Finite.exists_maximalFor (fun A : Subgroup G => Nat.card A)
    {A : Subgroup G | A ≤ T ∧ EA p A} (Set.toFinite _)
    ⟨Subgroup.zpowers (x : G), Subgroup.zpowers_le.mpr x.2, hE⟩
  have hM : ME p T A := ⟨hA1, hA2, fun B hB hBe => by
    by_contra h
    push Not at h
    exact absurd (hmax ⟨hB, hBe⟩ h.le) (not_le.mpr h)⟩
  have hc2 := hM.2.2 _ (Subgroup.zpowers_le.mpr x.2) hE
  rw [Nat.card_zpowers, hx] at hc2
  intro h
  have hA : A ≤ J p T := fun a ha => Subgroup.subset_closure ⟨A, hM, ha⟩
  rw [h, le_bot_iff] at hA
  rw [hA, Subgroup.card_bot] at hc2
  exact absurd hc2 (not_le.mpr hp.one_lt)

/-- `T` is a Sylow `p`-subgroup of `N`. -/
def SyIn {G : Type*} [Group G] (p : ℕ) (N T : Subgroup G) : Prop :=
  T ≤ N ∧ IsPGroup p T ∧ ∀ S ≤ N, IsPGroup p S → ∃ n ∈ N, S ≤ co n T

theorem syIn_exists {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {N S : Subgroup G}
    (hSN : S ≤ N) (hS : IsPGroup p S) : ∃ T, SyIn p N T ∧ S ≤ T := by
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ S ≤ N, IsPGroup p S → ∃ Q : Sylow p N, S ≤ (Q : Subgroup N).map N.subtype := by
    intro S hSN hS
    have h1 : IsPGroup p (S.subgroupOf N) := hS.of_equiv (Subgroup.subgroupOfEquivOfLe hSN).symm
    obtain ⟨Q, hQ⟩ := h1.exists_le_sylow
    exact ⟨Q, fun x hx => ⟨⟨x, hSN hx⟩, hQ hx, rfl⟩⟩
  obtain ⟨Q, hQ⟩ := key S hSN hS
  refine ⟨_, ⟨Subgroup.map_subtype_le _, Q.isPGroup'.map _, ?_⟩, hQ⟩
  intro S' hS'N hS'
  obtain ⟨Q', hQ'⟩ := key S' hS'N hS'
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N Q Q'
  refine ⟨n, n.2, hQ'.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hn] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, ⟨y, hy, rfl⟩, rfl⟩

/-- A normal `p`-subgroup lies in every Sylow subgroup. -/
theorem SyIn.le {G : Type*} [Group G] {p : ℕ} {N T W : Subgroup G} (hT : SyIn p N T)
    (hW : IsPGroup p W) (hWN : W ≤ N) (hn : N ≤ Subgroup.normalizer (W : Set G)) : W ≤ T := by
  obtain ⟨n, hnN, h⟩ := hT.2.2 W hWN hW
  have h1 := co_inv_le h
  rwa [co_eq_iff.mpr (hn (N.inv_mem hnN))] at h1

section Local

variable {G : Type} [Group G] [Finite G]

/-- The centralizer of `V` in `N` has a normal Sylow subgroup. -/
theorem core_exists (hCN : ∀ x : G, x ≠ 1 → Group.IsNilpotent (Subgroup.centralizer {x})) {p : ℕ}
    (hp : p.Prime) {N V : Subgroup G} (hV1 : V ≠ ⊥)
    (hNV : N ≤ Subgroup.normalizer (V : Set G)) :
    ∃ S : Subgroup G, S ≤ N ∧ IsPGroup p S ∧ N ≤ Subgroup.normalizer (S : Set G) ∧
      ∀ x ∈ N, PE p x → (∀ v ∈ V, x * v = v * x) → x ∈ S := by
  obtain ⟨v, hv, hv1⟩ := V.bot_or_exists_ne_one.resolve_left hV1
  obtain ⟨S0, hS0, hSm⟩ := nil_syl _ (hCN v hv1) hp
  let S : Subgroup G := S0 ⊓ N ⊓ Subgroup.centralizer (V : Set G)
  have hSiff : ∀ x, x ∈ S ↔ x ∈ N ∧ PE p x ∧ ∀ v ∈ V, x * v = v * x := by
    intro x
    simp only [S, Subgroup.mem_inf, hSm, mem_cent]
    rw [Subgroup.mem_centralizer_iff]
    simp only [SetLike.mem_coe]
    constructor
    · rintro ⟨⟨⟨-, h1⟩, h2⟩, h3⟩
      exact ⟨h2, h1, fun v hv => (h3 v hv).symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨h3 v hv, h2⟩, h1⟩, fun w hw => (h3 w hw).symm⟩
  refine ⟨S, fun x hx => ((hSiff x).mp hx).1, isP_of fun x hx => ((hSiff x).mp hx).2.1, ?_,
    fun x h1 h2 h3 => (hSiff x).mpr ⟨h1, h2, h3⟩⟩
  apply le_norm
  intro n hn x hx
  obtain ⟨h1, h2, h3⟩ := (hSiff x).mp hx
  refine (hSiff _).mpr ⟨N.mul_mem (N.mul_mem hn h1) (N.inv_mem hn), h2.conj n, fun w hw => ?_⟩
  have h4 := h3 _ (norm_conj hNV (N.inv_mem hn) hw)
  calc n * x * n⁻¹ * w = n * (x * (n⁻¹ * w * n⁻¹⁻¹)) * n⁻¹ := by group
    _ = n * ((n⁻¹ * w * n⁻¹⁻¹) * x) * n⁻¹ := by rw [h4]
    _ = _ := by group

/-- The Thompson subgroup of a Sylow subgroup of a `p`-local subgroup is normal. -/
theorem J_normal (hodd : Odd (Nat.card G))
    (hCN : ∀ x : G, x ≠ 1 → Group.IsNilpotent (Subgroup.centralizer {x})) {p : ℕ} (hp : p.Prime)
    {N D T : Subgroup G} (hN : Group.IsSolvable N) (hDN : D ≤ N) (hD : IsPGroup p D) (hD1 : D ≠ ⊥)
    (hND : N ≤ Subgroup.normalizer (D : Set G)) (hT : SyIn p N T) :
    N ≤ Subgroup.normalizer (J p T : Set G) := by
  obtain ⟨V, hVD, hV1, hNV, hcom, hVe, Y, _, _, _, θ, hθ1, hθ2⟩ :=
    struct hodd hCN hp N D hN hD hD1 hND
  obtain ⟨S, hSN, hSp, hNS, hSm⟩ := core_exists hCN hp hV1 hNV
  have hVT : V ≤ T := hT.le (hD.to_le hVD) (hVD.trans hDN) hNV
  have hST : S ≤ T := hT.le hSp hSN hNS
  -- a subgroup of maximal order centralizes `V`
  have key : ∀ A, ME p T A → A ≤ S := by
    intro A hA
    have hAN : A ≤ N := hA.1.trans hT.1
    have hAPE : ∀ a ∈ A, PE p a := fun a ha => ⟨1, by rw [pow_one]; exact hA.2.1.2 a ha⟩
    have hAPE' : ∀ (a : G) (ha : a ∈ A), PE p (⟨a, hAN ha⟩ : N) := fun a ha =>
      ⟨1, by rw [pow_one]; exact Subtype.ext (hA.2.1.2 a ha)⟩
    have hAV : ∀ a ∈ A, ∀ v ∈ V, a * v = v * a := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a, ha, v, hv, hav⟩ := hcon
      let f : A →* Y := θ.comp (Subgroup.inclusion hAN)
      let A0 : Subgroup G := f.ker.map A.subtype
      have hA0A : A0 ≤ A := Subgroup.map_subtype_le _
      have hA0V : ∀ x ∈ A0, ∀ v ∈ V, x * v = v * x := by
        rintro _ ⟨x, hx, rfl⟩ v hv
        exact hθ1 ⟨x, hAN x.2⟩ (hAPE' x x.2) hx v hv
      have hA0c : Nat.card A ≤ p * Nat.card A0 := by
        have h1 : Nat.card A0 = Nat.card f.ker :=
          (Nat.card_congr (f.ker.equivMapOfInjective _ A.subtype_injective).toEquiv).symm
        have h2 : Nat.card f.range ≤ p := by
          classical
          let _ := Fintype.ofFinite Y
          have h3 := IsCyclic.card_pow_eq_one_le (α := Y) hp.pos
          refine le_trans ?_ h3
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          apply Nat.card_le_card_of_injective (fun y : f.range => ⟨(y : Y), by
            obtain ⟨_, x, rfl⟩ := y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← map_pow, show x ^ p = 1 from Subtype.ext (hA.2.1.2 x x.2), map_one]⟩)
          intro x y h
          exact Subtype.ext (congrArg (fun z => (z.1 : Y)) h)
        rw [h1, ← f.ker.index_mul_card, Subgroup.index_ker]
        exact Nat.mul_le_mul_right _ h2
      -- the product of `V` and `A0`
      let φ : V × A0 →* G := MonoidHom.noncommCoprod V.subtype A0.subtype fun v a =>
        (hA0V a a.2 v v.2).symm
      have hφ : ∀ x : V × A0, φ x = x.1 * x.2 := fun x => rfl
      have hU : EA p φ.range := by
        have hc : ∀ x y : V × A0, x * y = y * x := fun x y =>
          Prod.ext (Subtype.ext (hcom _ x.1.2 _ y.1.2))
            (Subtype.ext (hA.2.1.1 _ (hA0A x.2.2) _ (hA0A y.2.2)))
        constructor
        · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
          rw [← map_mul, ← map_mul, hc]
        · rintro _ ⟨x, rfl⟩
          have : x ^ p = 1 := Prod.ext (Subtype.ext (hVe _ x.1.2))
            (Subtype.ext (hA.2.1.2 _ (hA0A x.2.2)))
          rw [← map_pow, this, map_one]
      have hUT : φ.range ≤ T := by
        rintro _ ⟨x, rfl⟩
        exact T.mul_mem (hVT x.1.2) (hA.1 (hA0A x.2.2))
      have h1 := hA.2.2 _ hUT hU
      have h2 : Nat.card V * Nat.card A0 = Nat.card φ.range * Nat.card φ.ker := by
        rw [← Nat.card_prod, ← φ.ker.index_mul_card, Subgroup.index_ker]
      let L : Subgroup G := V ⊓ A0
      have h3 : Nat.card φ.ker ≤ Nat.card L := by
        apply Nat.card_le_card_of_injective (fun x : φ.ker => (⟨(x.1.1 : G), x.1.1.2, by
          have h := MonoidHom.mem_ker.mp x.2
          rw [hφ] at h
          rw [eq_inv_of_mul_eq_one_left h]
          exact A0.inv_mem x.1.2.2⟩ : L))
        intro x y h
        have h4 : (x.1.1 : G) = y.1.1 := congrArg (fun z : L => (z : G)) h
        have hx := MonoidHom.mem_ker.mp x.2
        have hy := MonoidHom.mem_ker.mp y.2
        rw [hφ] at hx hy
        have h5 : (x.1.2 : G) = y.1.2 := by
          rw [eq_inv_of_mul_eq_one_right hx, eq_inv_of_mul_eq_one_right hy, h4]
        exact Subtype.ext (Prod.ext (Subtype.ext h4) (Subtype.ext h5))
      have h6 : Nat.card V * Nat.card A0 ≤ (p * Nat.card L) * Nat.card A0 := by
        rw [h2]
        calc Nat.card φ.range * Nat.card φ.ker ≤ (p * Nat.card A0) * Nat.card L :=
              Nat.mul_le_mul (h1.trans hA0c) h3
          _ = _ := by ring
      exact hθ2 ⟨a, hAN ha⟩ (hAPE' a ha) ⟨v, hv, hav⟩ L inf_le_left
        (fun w hw => hA.2.1.1 a ha w (hA0A hw.2)) (Nat.le_of_mul_le_mul_right h6 Nat.card_pos)
    exact fun a ha => hSm a (hAN ha) (hAPE a ha) (hAV a ha)
  -- conjugation
  have hle : ∀ n ∈ N, co n (J p T) ≤ J p T := by
    intro n hn
    rw [co, Subgroup.map_le_iff_le_comap, J, Subgroup.closure_le]
    rintro x ⟨A, hA, hx⟩
    refine Subgroup.subset_closure ⟨co n A, ⟨?_, hA.2.1.co n, ?_⟩, Subgroup.mem_map_of_mem _ hx⟩
    · refine (co_mono n (key A hA)).trans ?_
      rw [co_eq_iff.mpr (hNS hn)]; exact hST
    · rw [co_card]; exact hA.2.2
  apply le_norm
  intro n hn x hx
  exact hle n hn (Subgroup.mem_map_of_mem _ hx)

end Local

/-! ### Sylow subgroups intersect trivially -/

section TI

variable {G : Type} [Group G] [Finite G]

/-- Transfer: an element `x` of `M` such that a power of `x` that is not trivial has no other
conjugate in `M` is in the kernel of each homomorphism from `M` to a commutative group. -/
theorem transfer_kill [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) {A : Type*} [CommGroup A]
    (M : Subgroup G) (φ : M →* A) (x : M)
    (hx : ∀ n : ℕ, (x : G) ^ n ≠ 1 → ∀ g : G, g * (x : G) ^ n * g⁻¹ ∈ M → g ∈ M) : φ x = 1 := by
  classical
  by_cases hx1 : (x : G) = 1
  · rw [(Subtype.ext hx1 : x = 1), map_one]
  have htr : MonoidHom.transfer φ (x : G) = 1 := by
    rcases (inferInstance : (MonoidHom.transfer φ).ker.Normal).eq_bot_or_eq_top with h | h
    · refine absurd ⟨⟨fun a b => ?_⟩⟩ hnc
      apply (MonoidHom.ker_eq_bot_iff _).mp h
      rw [map_mul, map_mul, mul_comm]
    · exact MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top _)
  let _ := Fintype.ofFinite (Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ M)))
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot] at htr
  let o : G ⧸ M := ((1 : G) : G ⧸ M)
  have hfixo : ∀ a : Subgroup.zpowers (x : G), a • o = o := by
    intro a
    change (((a : G) * 1 : G) : G ⧸ M) = ((1 : G) : G ⧸ M)
    rw [QuotientGroup.eq, mul_one, mul_one]
    exact M.inv_mem ((Subgroup.zpowers_le.mpr x.2) a.2)
  let q0 : Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ M)) := Quotient.mk _ o
  have hq0 : q0.out = o := by
    have h : (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ M)).r q0.out o :=
      Quotient.mk_out o
    obtain ⟨a, ha⟩ := h
    rw [← ha]
    exact hfixo a
  have hM0 : q0.out.out ∈ M := by
    have h : ((q0.out.out : G) : G ⧸ M) = ((1 : G) : G ⧸ M) := by
      rw [QuotientGroup.out_eq', hq0]
    have h2 := QuotientGroup.eq.mp h.symm
    simpa using h2
  have hper : Function.minimalPeriod (((x : G)) • ·) q0.out = 1 := by
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt, hq0]
    exact hfixo ⟨x, Subgroup.mem_zpowers _⟩
  rw [Fintype.prod_eq_single q0] at htr
  · rw [← htr]
    have h1 : (⟨q0.out.out⁻¹ * (x : G) ^ Function.minimalPeriod (((x : G)) • ·) q0.out * q0.out.out,
        QuotientGroup.out_conj_pow_minimalPeriod_mem M x q0.out⟩ : M) =
        (⟨q0.out.out, hM0⟩ : M)⁻¹ * x * ⟨q0.out.out, hM0⟩ := by
      apply Subtype.ext
      simp only [hper, pow_one]
      rfl
    rw [h1, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro q hq
    by_cases h : (x : G) ^ Function.minimalPeriod (((x : G)) • ·) q.out = 1
    · have h1 : (⟨q.out.out⁻¹ * (x : G) ^ Function.minimalPeriod (((x : G)) • ·) q.out * q.out.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem M x q.out⟩ : M) = 1 := by
        apply Subtype.ext
        simp only [h]
        simp
      rw [h1, map_one]
    · exfalso
      have h2 := hx _ h q.out.out⁻¹ (by
        rw [inv_inv]; exact QuotientGroup.out_conj_pow_minimalPeriod_mem M x q.out)
      apply hq
      have h3 : q.out = o := by
        rw [← QuotientGroup.out_eq' q.out]
        exact QuotientGroup.eq.mpr (by simpa using h2)
      rw [← Quotient.out_eq q, h3]

theorem p_ne_top [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime)
    {D : Subgroup G} (hD : IsPGroup p D) : D ≠ ⊤ := by
  rintro rfl
  have : Fact p.Prime := ⟨hp⟩
  have hG : IsPGroup p G := hD.of_equiv Subgroup.topEquiv
  have hc := hG.center_nontrivial
  rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h | h
  · exact (Subgroup.nontrivial_iff_ne_bot _).mp hc h
  · exact hnc ⟨⟨fun a b => (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a)⟩⟩

theorem norm_ne_top [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime)
    {D : Subgroup G} (hD : IsPGroup p D) (hD1 : D ≠ ⊥) :
    Subgroup.normalizer (D : Set G) ≠ ⊤ := by
  intro h
  have hn : D.Normal := Subgroup.normalizer_eq_top_iff.mp h
  rcases hn.eq_bot_or_eq_top with h | h
  · exact hD1 h
  · exact p_ne_top hnc hp hD h

/-- Normalizers grow in `p`-groups. -/
theorem norm_grow {p : ℕ} (hp : p.Prime) {T P : Subgroup G} (hP : IsPGroup p P) (hTP : T ≤ P)
    (hne : T ≠ P) : ∃ U : Subgroup G, T ≤ U ∧ U ≤ P ∧ U ≤ Subgroup.normalizer (T : Set G) ∧
      Nat.card T < Nat.card U := by
  have : Fact p.Prime := ⟨hp⟩
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have h1 : T.subgroupOf P < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    hne (le_antisymm hTP (Subgroup.subgroupOf_eq_top.mp h))
  have h2 := Group.normalizerCondition_of_isNilpotent (G := P) _ h1
  refine ⟨P ⊓ Subgroup.normalizer (T : Set G), le_inf hTP Subgroup.le_normalizer, inf_le_left,
    inf_le_right, ?_⟩
  obtain ⟨x, hx, hxT⟩ := SetLike.exists_of_lt h2
  apply Set.Finite.card_lt_card (Set.toFinite _)
  refine ⟨le_inf hTP Subgroup.le_normalizer, fun hle => hxT ?_⟩
  apply hle
  suffices h : (x : G) ∈ Subgroup.normalizer (T : Set G) from ⟨x.2, h⟩
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    exact (Subgroup.mem_normalizer_iff.mp hx ⟨y, hTP hy⟩).mp hy
  · intro hy
    have hyP : y ∈ P := by
      have h3 := P.mul_mem (P.mul_mem (P.inv_mem x.2) (hTP hy)) x.2
      convert h3 using 1
      group
    exact (Subgroup.mem_normalizer_iff.mp hx ⟨y, hyP⟩).mpr hy

theorem syl_ex {p : ℕ} (hp : p.Prime) {S : Subgroup G} (hS : IsPGroup p S) :
    ∃ P : Sylow p G, S ≤ P := by
  have : Fact p.Prime := ⟨hp⟩
  exact hS.exists_le_sylow

theorem syl_co {p : ℕ} (P : Sylow p G) (g : G) : ∃ Q : Sylow p G, (Q : Subgroup G) = co g P :=
  ⟨g • P, rfl⟩

theorem syl_ne {p : ℕ} (hp : p.Prime) {P Q : Sylow p G} (h : (P : Subgroup G) ⊓ Q ≠ ⊥) :
    (P : Subgroup G) ≠ ⊥ := fun h' => h (by rw [h', bot_inf_eq])

/-- Sylow subgroups that intersect nontrivially have the same Thompson subgroup. -/
theorem J_eq [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) (hodd : Odd (Nat.card G))
    (hsol : ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)
    (hCN : ∀ x : G, x ≠ 1 → Group.IsNilpotent (Subgroup.centralizer {x})) {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, ∀ P Q : Sylow p G, Nat.card G < Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) + k →
      (P : Subgroup G) ⊓ Q ≠ ⊥ → J p (P : Subgroup G) = J p (Q : Subgroup G) := by
  intro k
  induction k with
  | zero =>
    intro P Q h
    have := Subgroup.card_le_card_group ((P : Subgroup G) ⊓ Q)
    omega
  | succ k ih =>
    intro P Q hk hD1
    by_cases hPQ : P = Q
    · rw [hPQ]
    set D := (P : Subgroup G) ⊓ Q with hDdef
    have ih' : ∀ P Q : Sylow p G, ∀ U : Subgroup G, U ≤ P → U ≤ Q → Nat.card D < Nat.card U →
        J p (P : Subgroup G) = J p (Q : Subgroup G) := by
      intro P Q U hP hQ hU
      have h1 : Nat.card U ≤ Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) :=
        Subgroup.card_le_of_le (le_inf hP hQ)
      apply ih P Q (by omega)
      intro h
      rw [h, Subgroup.card_bot] at h1
      have : 0 < Nat.card D := Nat.card_pos
      omega
    -- large local subgroups
    have LL : ∀ j : ℕ, ∀ (E T : Subgroup G) (R : Sylow p G), IsPGroup p E → E ≠ ⊥ →
        SyIn p (Subgroup.normalizer (E : Set G)) T → Nat.card D < Nat.card T → T ≤ R →
        Nat.card G < Nat.card T + j →
        Subgroup.normalizer (E : Set G) ≤ Subgroup.normalizer (J p (R : Subgroup G) : Set G) := by
      intro j
      induction j with
      | zero =>
        intro E T R _ _ _ _ _ h
        have := Subgroup.card_le_card_group T
        omega
      | succ j ihj =>
        intro E T R hE hE1 hT hDT hTR hj
        have hJ := J_normal hodd hCN hp (hsol _ (norm_ne_top hnc hp hE hE1))
          Subgroup.le_normalizer hE hE1 le_rfl hT
        by_cases hTR' : T = R
        · rw [hTR'] at hJ; exact hJ
        obtain ⟨U, hTU, hUR, hUN, hc⟩ := norm_grow hp R.isPGroup' hTR hTR'
        have hT1 : T ≠ ⊥ := by
          rintro rfl
          rw [Subgroup.card_bot] at hDT
          have : 0 < Nat.card D := Nat.card_pos
          omega
        have hJT1 := J_ne hp T hT.2.1 hT1
        have hUJ : U ≤ Subgroup.normalizer (J p T : Set G) := by
          intro u hu
          rw [← co_eq_iff, ← J_co, co_eq_iff.mpr (hUN hu)]
        obtain ⟨T', hT', hUT'⟩ := syIn_exists hp hUJ (R.isPGroup'.to_le hUR)
        obtain ⟨R', hR'⟩ := syl_ex hp hT'.2.1
        have hc' : Nat.card U ≤ Nat.card T' := Subgroup.card_le_of_le hUT'
        have h1 := ihj _ T' R' (hT.2.1.to_le (J_le T)) hJT1 hT' (by omega) hR' (by omega)
        rw [ih' R R' U hUR (hUT'.trans hR') (by omega)]
        exact hJ.trans h1
    have hDp : IsPGroup p D := P.isPGroup'.to_le inf_le_left
    have hne : ∀ P Q : Sylow p G, P ≠ Q → (P : Subgroup G) ⊓ Q ≠ P := by
      intro P Q h h'
      have h2 : (P : Subgroup G) ≤ Q := inf_eq_left.mp h'
      exact h (Sylow.ext (P.is_maximal' Q.isPGroup' h2).symm)
    obtain ⟨U1, -, hU1P, hU1N, hU1c⟩ := norm_grow hp P.isPGroup' (T := D) inf_le_left (hne P Q hPQ)
    obtain ⟨U2, -, hU2Q, hU2N, hU2c⟩ := norm_grow hp Q.isPGroup' (T := D) inf_le_right (by
      rw [hDdef, inf_comm]; exact hne Q P (Ne.symm hPQ))
    obtain ⟨T1, hT1, hUT1⟩ := syIn_exists hp hU1N (P.isPGroup'.to_le hU1P)
    obtain ⟨P1, hP1⟩ := syl_ex hp hT1.2.1
    have hT1c : Nat.card U1 ≤ Nat.card T1 := Subgroup.card_le_of_le hUT1
    have h1 := LL (Nat.card G + 1) D T1 P1 hDp hD1 hT1 (by omega) hP1 (by omega)
    obtain ⟨n, hn, h2⟩ := hT1.2.2 U2 hU2N (Q.isPGroup'.to_le hU2Q)
    obtain ⟨Q1, hQ1⟩ := syl_co P1 n
    rw [ih' P P1 U1 hU1P (hUT1.trans hP1) hU1c,
      ih' Q Q1 U2 hU2Q (by rw [hQ1]; exact h2.trans (co_mono n hP1)) hU2c, hQ1, J_co,
      co_eq_iff.mpr (h1 hn)]

/-- Distinct Sylow `p`-subgroups intersect trivially. -/
theorem syl_ti [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) (hodd : Odd (Nat.card G))
    (hsol : ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)
    (hCN : ∀ x : G, x ≠ 1 → Group.IsNilpotent (Subgroup.centralizer {x})) {p : ℕ} (hp : p.Prime)
    (P Q : Sylow p G) {x : G} (hxP : x ∈ P) (hxQ : x ∈ Q) (hx1 : x ≠ 1) : P = Q := by
  have hJ : ∀ (P Q : Sylow p G) (x : G), x ∈ P → x ∈ Q → x ≠ 1 →
      J p (P : Subgroup G) = J p (Q : Subgroup G) := by
    intro P Q x hxP hxQ hx1
    apply J_eq hnc hodd hsol hCN hp (Nat.card G + 1) P Q (by omega)
    intro h
    have : x ∈ (P : Subgroup G) ⊓ Q := ⟨hxP, hxQ⟩
    rw [h, Subgroup.mem_bot] at this
    exact hx1 this
  have hP1 : (P : Subgroup G) ≠ ⊥ := fun h => hx1 (by
    have : x ∈ (P : Subgroup G) := hxP
    rwa [h, Subgroup.mem_bot] at this)
  have hJ1 := J_ne hp _ P.isPGroup' hP1
  have hJp : IsPGroup p (J p (P : Subgroup G)) := P.isPGroup'.to_le (J_le _)
  let M : Subgroup G := Subgroup.normalizer (J p (P : Subgroup G) : Set G)
  have hPM : (P : Subgroup G) ≤ M := by
    intro u hu
    rw [← co_eq_iff, ← J_co, co_eq_iff.mpr (Subgroup.le_normalizer hu)]
  have hSy : SyIn p M (P : Subgroup G) := by
    refine ⟨hPM, P.isPGroup', fun S hS hSp => ?_⟩
    obtain ⟨T, hT, hPT⟩ := syIn_exists hp hPM P.isPGroup'
    have h : T = P := P.is_maximal' hT.2.1 hPT
    rw [← h]
    exact hT.2.2 S hS hSp
  -- `M` contains each element that carries an element of `P` to `M`
  have hstr : ∀ x ∈ P, x ≠ 1 → ∀ g : G, g * x * g⁻¹ ∈ M → g ∈ M := by
    intro x hx hx1 g hg
    have hPE : PE p (g * x * g⁻¹) := (PE.of_mem P.isPGroup' hx).conj g
    obtain ⟨m, hm, h⟩ := hSy.2.2 _ (Subgroup.zpowers_le.mpr hg) hPE.zpowers
    have h1 := mem_co.mp (h (Subgroup.mem_zpowers _))
    obtain ⟨Q, hQ⟩ := syl_co P (m⁻¹ * g)
    have h2 := hJ P Q (m⁻¹ * (g * x * g⁻¹) * m) h1 (by
      change _ ∈ (Q : Subgroup G)
      rw [hQ, mem_co]
      have e : (m⁻¹ * g)⁻¹ * (m⁻¹ * (g * x * g⁻¹) * m) * (m⁻¹ * g) = x := by group
      rw [e]; exact hx) (by
        intro h
        apply hx1
        calc x = (m⁻¹ * g)⁻¹ * (m⁻¹ * (g * x * g⁻¹) * m) * (m⁻¹ * g) := by group
          _ = 1 := by rw [h]; group)
    rw [hQ, J_co] at h2
    have h3 := M.mul_mem hm (co_eq_iff.mp h2.symm)
    rwa [mul_inv_cancel_left] at h3
  obtain ⟨V, hVD, hV1, hNV, hcom, hVe, Y, _, _, _, θ, hθ1, -⟩ :=
    struct hodd hCN hp M _ (hsol _ (norm_ne_top hnc hp hJp hJ1)) hJp hJ1 le_rfl
  obtain ⟨S, hSN, hSp, hNS, hSm⟩ := core_exists hCN hp hV1 hNV
  have hPS : (P : Subgroup G) ≤ S := by
    intro t ht
    apply hSm t (hPM ht) (PE.of_mem P.isPGroup' ht)
    have hPE : PE p (⟨t, hPM ht⟩ : M) := by
      obtain ⟨k, hk⟩ := PE.of_mem P.isPGroup' ht
      exact ⟨k, Subtype.ext hk⟩
    apply hθ1 ⟨t, hPM ht⟩ hPE
    apply transfer_kill hnc M θ
    intro n hn g hg
    exact hstr _ (Subgroup.pow_mem _ ht n) hn g hg
  have hPeq : S = P := P.is_maximal' hSp hPS
  have hQM : (Q : Subgroup G) ≤ M := by
    intro u hu
    rw [← co_eq_iff, hJ P Q x hxP hxQ hx1, ← J_co, co_eq_iff.mpr (Subgroup.le_normalizer hu)]
  obtain ⟨m, hm, h⟩ := hSy.2.2 _ hQM Q.isPGroup'
  rw [← hPeq, co_eq_iff.mpr (hNS hm), hPeq] at h
  exact Sylow.ext (Q.is_maximal' P.isPGroup' h)

end TI

/-! ### The nilpotent Hall subgroups -/

section Hall

variable {G : Type} [Group G] [Finite G]

/-- The properties of the centralizers that are used: `A` contains the centralizer of each of its
nontrivial elements, and distinct conjugates of `A` intersect trivially. -/
structure Good {G : Type} [Group G] (A : Subgroup G) : Prop where
  cent : ∀ x ∈ A, x ≠ 1 → ∀ y, y * x = x * y → y ∈ A
  ti : ∀ x ∈ A, x ≠ 1 → ∀ t : G, t * x * t⁻¹ ∈ A → t ∈ Subgroup.normalizer (A : Set G)
  nt : ∃ x ∈ A, x ≠ 1
  out : ∃ t ∈ Subgroup.normalizer (A : Set G), t ∉ A

theorem mem_of_parts {B : Subgroup G} {y : G}
    (h : ∀ r : ℕ, r.Prime → ∀ s : ℕ, PE r (y ^ s) → y ^ s ∈ B) : y ∈ B := by
  have key : ∀ n : ℕ, 0 < n → y ^ n ∈ B → y ∈ B := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hy
      by_cases h1 : n = 1
      · rwa [h1, pow_one] at hy
      obtain ⟨r, hr, hrn⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨s, hs, hsr⟩ := p_part hr y
      have h2 := h r hr s hsr
      have hg : y ^ n.gcd s ∈ B := by
        rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast,
          zpow_natCast]
        exact B.mul_mem (B.zpow_mem hy _) (B.zpow_mem h2 _)
      refine ih _ ?_ (Nat.gcd_pos_of_pos_left _ hn) hg
      refine lt_of_le_of_ne (Nat.gcd_le_left _ hn) fun he => hs ?_
      exact hrn.trans (Nat.gcd_eq_left_iff_dvd.mp he)
  exact key (orderOf y) (orderOf_pos y) (by rw [pow_orderOf_eq_one]; exact B.one_mem)

/-- A nontrivial power of prime power order. -/
theorem exists_part {x : G} (hx : x ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ ∃ m : ℕ, PE q (x ^ m) ∧ x ^ m ≠ 1 := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd fun h => hx (orderOf_eq_one_iff.mp h)
  obtain ⟨m, hm, h⟩ := p_part hq x
  exact ⟨q, hq, m, h, fun h' => hm (hqd.trans (orderOf_dvd_of_pow_eq_one h'))⟩

theorem exists_central {p : ℕ} (hp : p.Prime) (P : Sylow p G) {x : G} (hx : x ∈ P)
    (hx1 : x ≠ 1) : ∃ z ∈ P, z ≠ 1 ∧ ∀ u ∈ P, u * z = z * u := by
  have : Fact p.Prime := ⟨hp⟩
  have hPn : Nontrivial P := ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
  have := P.isPGroup'.center_nontrivial
  obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center P)
  exact ⟨((z : P) : G), (z : P).2, fun h => hz1 (Subtype.ext (Subtype.ext h)), fun u hu =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨u, hu⟩)⟩

theorem PE.exists_syl {p : ℕ} (hp : p.Prime) {x : G} (hx : PE p x) : ∃ P : Sylow p G, x ∈ P := by
  obtain ⟨P, hP⟩ := syl_ex hp hx.zpowers
  exact ⟨P, hP (Subgroup.mem_zpowers x)⟩

variable (hCN : ∀ x : G, x ≠ 1 → Group.IsNilpotent (Subgroup.centralizer {x}))

include hCN

theorem syl_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (P : Sylow p G)
    (Q : Sylow q G) {x u : G} (hx : x ∈ P) (hu : u ∈ Q) (hx1 : x ≠ 1) (hu1 : u ≠ 1)
    (hxu : x * u = u * x) : ∀ a ∈ P, ∀ b ∈ Q, a * b = b * a := by
  have hPE : ∀ a ∈ P, PE p a := fun a ha => PE.of_mem P.isPGroup' ha
  have hQE : ∀ b ∈ Q, PE q b := fun b hb => PE.of_mem Q.isPGroup' hb
  -- in a centralizer, elements of `P` and `Q` commute
  have key : ∀ c, c ≠ 1 → ∀ a ∈ P, ∀ b ∈ Q, a * c = c * a → b * c = c * b → a * b = b * a :=
    fun c hc a ha b hb h1 h2 => nil_comm _ (hCN c hc) (mem_cent.mpr h1) (mem_cent.mpr h2)
      ((hPE a ha).coprime hp (PE.not_dvd hp hq hpq (hQE b hb)))
  obtain ⟨z, hz, hz1, hzc⟩ := exists_central hp P hx hx1
  obtain ⟨w, hw, hw1, hwc⟩ := exists_central hq Q hu hu1
  have h1 : x * w = w * x := key u hu1 x hx w hw hxu (hwc u hu).symm
  have h2 : z * w = w * z := key x hx1 z hz w hw (hzc x hx).symm h1.symm
  have h3 : ∀ b ∈ Q, z * b = b * z := fun b hb => key w hw1 z hz b hb h2 (hwc b hb)
  exact fun a ha b hb => key z hz1 a ha b hb (hzc a ha) (h3 b hb).symm

theorem cent_good (hTI : ∀ p : ℕ, p.Prime → ∀ (P Q : Sylow p G) (x : G), x ∈ P → x ∈ Q → x ≠ 1 →
    P = Q) {p : ℕ} (hp : p.Prime) (P : Sylow p G) {z : G} (hz : z ∈ P) (hz1 : z ≠ 1)
    (hzc : ∀ u ∈ P, u * z = z * u) {x y : G} (hx : x * z = z * x) (hx1 : x ≠ 1)
    (hy : y * x = x * y) : y * z = z * y := by
  obtain ⟨q, hq, m, hxq, hxm⟩ := exists_part hx1
  set x' := x ^ m with hx'
  have hxz' : x' * z = z * x' := (show Commute x z from hx).pow_left m
  rw [← mem_cent]
  apply mem_of_parts
  intro r hr s hyr
  rw [mem_cent]
  set y' := y ^ s with hy'
  have hyx' : y' * x' = x' * y' := (show Commute y x from hy).pow_pow s m
  by_cases hy1 : y' = 1
  · rw [hy1, one_mul, mul_one]
  obtain ⟨Q, hxQ⟩ := hxq.exists_syl hq
  obtain ⟨S, hyS⟩ := hyr.exists_syl hr
  -- commuting elements of the same prime power order lie in the same Sylow subgroup
  have same : ∀ {p : ℕ}, p.Prime → ∀ (P Q : Sylow p G) (a b : G), a ∈ P → b ∈ Q → a ≠ 1 → b ≠ 1 →
      a * b = b * a → P = Q := by
    intro p hp P Q a b ha hb ha1 hb1 hab
    obtain ⟨T, hT, hTm⟩ := nil_syl _ (hCN a ha1) hp
    obtain ⟨R, hR⟩ := syl_ex hp hT
    have h1 : a ∈ R := hR ((hTm a).mpr ⟨mem_cent.mpr rfl, PE.of_mem P.isPGroup' ha⟩)
    have h2 : b ∈ R := hR ((hTm b).mpr ⟨mem_cent.mpr hab.symm, PE.of_mem Q.isPGroup' hb⟩)
    exact (hTI p hp P R a ha h1 ha1).trans (hTI p hp Q R b hb h2 hb1).symm
  by_cases hpq : p = q
  · subst hpq
    have hPQ := same hp P Q z x' hz hxQ hz1 hxm hxz'.symm
    by_cases hpr : p = r
    · subst hpr
      have hQS := same hp Q S x' y' hxQ hyS hxm hy1 hyx'.symm
      rw [← hQS, ← hPQ] at hyS
      exact hzc _ hyS
    · rw [← hPQ] at hxQ
      exact (syl_comm hCN hp hr hpr P S hxQ hyS hxm hy1 hyx'.symm z hz y' hyS).symm
  · have hPQ := syl_comm hCN hp hq hpq P Q hz hxQ hz1 hxm hxz'.symm
    by_cases hqr : q = r
    · subst hqr
      have hQS := same hq Q S x' y' hxQ hyS hxm hy1 hyx'.symm
      rw [← hQS] at hyS
      exact (hPQ z hz y' hyS).symm
    · have hQS := syl_comm hCN hq hr hqr Q S hxQ hyS hxm hy1 hyx'.symm
      by_cases hpr : p = r
      · subst hpr
        obtain ⟨T, hT, hTm⟩ := nil_syl _ (hCN x' hxm) hp
        have h1 : (P : Subgroup G) ≤ T := fun a ha => (hTm a).mpr
          ⟨mem_cent.mpr (hPQ a ha x' hxQ), PE.of_mem P.isPGroup' ha⟩
        have h2 : (S : Subgroup G) ≤ T := fun a ha => (hTm a).mpr
          ⟨mem_cent.mpr (hQS x' hxQ a ha).symm, PE.of_mem S.isPGroup' ha⟩
        have h3 : y' ∈ (P : Subgroup G) := by
          rw [← P.is_maximal' hT h1, S.is_maximal' hT h2]; exact hyS
        exact hzc _ h3
      · exact nil_comm _ (hCN x' hxm) (mem_cent.mpr hyx') (mem_cent.mpr hxz'.symm)
          (((PE.of_mem P.isPGroup' hz).coprime hp (PE.not_dvd hp hr hpr hyr)).symm)

theorem local_data [IsSimpleGroup G] (hnc : ¬ IsMulCommutative G)
    (hTI : ∀ p : ℕ, p.Prime → ∀ (P Q : Sylow p G) (x : G), x ∈ P → x ∈ Q → x ≠ 1 → P = Q) :
    ∃ (K : Type) (_ : Finite K) (_ : Nonempty K) (A : K → Subgroup G),
      (∀ k, Good (A k)) ∧
      (∀ j k x t, x ∈ A j → x ≠ 1 → t * x * t⁻¹ ∈ A k → j = k) ∧
      (∀ x, x ≠ 1 → ∃ k t, t * x * t⁻¹ ∈ A k) ∧
      (∀ j k, j ≠ k → (Nat.card (A j)).Coprime (Nat.card (A k))) ∧
      ∀ k, Group.IsNilpotent (A k) := by
  let M := {B : Subgroup G // ∃ p : ℕ, p.Prime ∧ ∃ P : Sylow p G, ∃ z ∈ P, z ≠ 1 ∧
    (∀ u ∈ P, u * z = z * u) ∧ B = Subgroup.centralizer {z}}
  have hcent : ∀ B : M, ∀ x ∈ B.1, x ≠ 1 → ∀ y, y * x = x * y → y ∈ B.1 := by
    rintro ⟨B, p, hp, P, z, hz, hz1, hzc, rfl⟩ x hx hx1 y hy
    exact mem_cent.mpr (cent_good hCN hTI hp P hz hz1 hzc (mem_cent.mp hx) hx1 hy)
  have hne1 : ∀ x t : G, x ≠ 1 → t * x * t⁻¹ ≠ 1 := fun x t hx h => hx (by
    rwa [mul_inv_eq_one, mul_eq_left] at h)
  have hconj : ∀ x t z : G, z * x = x * z → t * z * t⁻¹ * (t * x * t⁻¹) =
      t * x * t⁻¹ * (t * z * t⁻¹) := by
    intro x t z h
    calc t * z * t⁻¹ * (t * x * t⁻¹) = t * (z * x) * t⁻¹ := by group
        _ = t * (x * z) * t⁻¹ := by rw [h]
        _ = _ := by group
  have hrel1 : ∀ (B B' : M) x t, x ∈ B.1 → x ≠ 1 → t * x * t⁻¹ ∈ B'.1 →
      ∀ w ∈ B.1, t * w * t⁻¹ ∈ B'.1 := by
    intro B B' x t hx hx1 hxt w hw
    obtain ⟨p, hp, P, z, hz, hz1, hzc, hB⟩ := B.2
    rw [hB, mem_cent] at hx hw
    have h1 := hcent B' _ hxt (hne1 x t hx1) _ (hconj x t z hx.symm)
    exact hcent B' _ h1 (hne1 z t hz1) _ (hconj z t w hw)
  have hrel : ∀ (B B' : M) x t, x ∈ B.1 → x ≠ 1 → t * x * t⁻¹ ∈ B'.1 →
      ∀ z, z ∈ B.1 ↔ t * z * t⁻¹ ∈ B'.1 := by
    intro B B' x t hx hx1 hxt z
    refine ⟨hrel1 B B' x t hx hx1 hxt z, fun h => ?_⟩
    have h1 := hrel1 B' B (t * x * t⁻¹) t⁻¹ hxt (hne1 x t hx1) (by
      have e : t⁻¹ * (t * x * t⁻¹) * t⁻¹⁻¹ = x := by group
      rw [e]; exact hx) _ h
    have e : t⁻¹ * (t * z * t⁻¹) * t⁻¹⁻¹ = z := by group
    rwa [e] at h1
  let r : Setoid M :=
    { r := fun B B' => ∃ t : G, ∀ x, x ∈ B.1 ↔ t * x * t⁻¹ ∈ B'.1
      iseqv := by
        refine ⟨fun B => ⟨1, fun x => by simp⟩, ?_, ?_⟩
        · rintro B B' ⟨t, ht⟩
          refine ⟨t⁻¹, fun x => ?_⟩
          rw [ht]
          have e : t * (t⁻¹ * x * t⁻¹⁻¹) * t⁻¹ = x := by group
          rw [e]
        · rintro B B' B'' ⟨t, ht⟩ ⟨s, hs⟩
          refine ⟨s * t, fun x => ?_⟩
          rw [ht, hs]
          have e : s * (t * x * t⁻¹) * s⁻¹ = s * t * x * (s * t)⁻¹ := by group
          rw [e] }
  let A : Quotient r → Subgroup G := fun k => (Quotient.out k).1
  have hjk : ∀ j k x t, x ∈ A j → x ≠ 1 → t * x * t⁻¹ ∈ A k → j = k := by
    intro j k x t hx hx1 hxt
    rw [← Quotient.out_eq j, ← Quotient.out_eq k]
    exact Quotient.sound ⟨t, hrel _ _ x t hx hx1 hxt⟩
  have hnt : ∀ k, ∃ x ∈ A k, x ≠ 1 := by
    intro k
    obtain ⟨p, hp, P, z, hz, hz1, hzc, hB⟩ := (Quotient.out k).2
    refine ⟨z, ?_, hz1⟩
    change z ∈ (Quotient.out k).1
    rw [hB, mem_cent]
  have hti : ∀ k, ∀ x ∈ A k, x ≠ 1 → ∀ t : G, t * x * t⁻¹ ∈ A k →
      t ∈ Subgroup.normalizer (A k : Set G) := by
    intro k x hx hx1 t ht
    rw [Subgroup.mem_normalizer_iff]
    exact hrel _ _ x t hx hx1 ht
  have hcent' : ∀ k, ∀ x ∈ A k, x ≠ 1 → ∀ y, y * x = x * y → y ∈ A k :=
    fun k => hcent (Quotient.out k)
  have hnil : ∀ k, Group.IsNilpotent (A k) := by
    intro k
    obtain ⟨p, hp, P, z, hz, hz1, hzc, hB⟩ := (Quotient.out k).2
    change Group.IsNilpotent (Quotient.out k).1
    rw [hB]
    exact hCN z hz1
  have hout : ∀ k, ∃ t ∈ Subgroup.normalizer (A k : Set G), t ∉ A k := by
    intro k
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hx1⟩ := hnt k
    have hn : Nontrivial (A k) := ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
    have := hnil k
    have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial (A k)
    apply h1.ne
    rw [eq_top_iff]
    intro y _
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    apply transfer_kill hnc
    intro n hy g hg
    exact hcon _ (hti k _ ((A k).pow_mem y.2 n) hy g hg)
  -- Sylow subgroups
  have hsyl : ∀ k p, p.Prime → p ∣ Nat.card (A k) →
      ∃ P : Sylow p G, (P : Subgroup G) ≤ A k ∧ ∃ z ∈ P, z ≠ 1 := by
    intro k p hp hpd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := A k) p hpd
    have hyo : orderOf (y : G) = p := by rw [Subgroup.orderOf_coe, hy]
    have hy1 : (y : G) ≠ 1 := by
      intro h; rw [h, orderOf_one] at hyo; exact hp.one_lt.ne hyo
    have hyP : PE p (y : G) := ⟨1, by rw [pow_one, ← hyo, pow_orderOf_eq_one]⟩
    obtain ⟨P, hP⟩ := hyP.exists_syl hp
    obtain ⟨z, hz, hz1, hzc⟩ := exists_central hp P hP hy1
    have hzA : z ∈ A k := hcent' k y y.2 hy1 _ (hzc y hP).symm
    exact ⟨P, fun u hu => hcent' k _ hzA hz1 u (hzc u hu), z, hz, hz1⟩
  have hin : ∀ x : G, x ≠ 1 → ∃ B : M, x ∈ B.1 := by
    intro x hx
    obtain ⟨q, hq, m, hxq, hxm⟩ := exists_part hx
    obtain ⟨Q, hQ⟩ := hxq.exists_syl hq
    obtain ⟨z, hz, hz1, hzc⟩ := exists_central hq Q hQ hxm
    let B : M := ⟨_, q, hq, Q, z, hz, hz1, hzc, rfl⟩
    exact ⟨B, hcent B (x ^ m) (mem_cent.mpr (hzc _ hQ)) hxm x (Commute.self_pow x m)⟩
  refine ⟨Quotient r, inferInstance, ?_, A, fun k => ⟨hcent' k, hti k, hnt k, hout k⟩,
    hjk, ?_, ?_, hnil⟩
  · obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨B, -⟩ := hin x hx
    exact ⟨⟦B⟧⟩
  · intro x hx
    obtain ⟨B, hB⟩ := hin x hx
    obtain ⟨t, ht⟩ : ∃ t : G, ∀ z, z ∈ B.1 ↔ t * z * t⁻¹ ∈ (Quotient.out ⟦B⟧).1 :=
      Setoid.symm (Quotient.mk_out B)
    exact ⟨⟦B⟧, t, (ht x).mp hB⟩
  · intro j k hne
    by_contra hcop
    obtain ⟨p, hp, hpj, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, hPA, z, hzP, hz1⟩ := hsyl j p hp hpj
    obtain ⟨Q, hQA, -⟩ := hsyl k p hp hpk
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    apply hne
    apply hjk j k z g (hPA hzP) hz1
    apply hQA
    change g * z * g⁻¹ ∈ Q
    rw [← hg]
    exact Subgroup.smul_mem_pointwise_smul z (MulAut.conj g) (P : Subgroup G) hzP

end Hall


universe u v

structure CompleteIrrepSystem (k : Type u) (G : Type v)
    [Field k] [Group G] [Fintype G] where
  ι : Type v
  fintypeι : Fintype ι
  decEqι : DecidableEq ι
  V : ι → Type u
  addCommGroup : ∀ i, AddCommGroup (V i)
  module : ∀ i, Module k (V i)
  finDim : ∀ i, FiniteDimensional k (V i)
  rep : ∀ i, letI := addCommGroup i; letI := module i; Representation k G (V i)
  irred : ∀ i, letI := addCommGroup i; letI := module i; (rep i).IsIrreducible
  pairwise_noniso : ∀ i j,
    letI := addCommGroup i; letI := addCommGroup j; letI := module i; letI := module j
    Nonempty ((rep i).Equiv (rep j)) → i = j
  complete : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) [σ.IsIrreducible],
    ∃ i : ι, letI := addCommGroup i; letI := module i; Nonempty ((rep i).Equiv σ)

/-- Character of the `i`-th representation in a complete system. -/
noncomputable def systemChar {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) (i : S.ι) (g : G) : k :=
  letI := S.addCommGroup i
  letI := S.module i
  (S.rep i).character g

/-- Dimension of the `i`-th representation in a complete system. -/
noncomputable def systemDim {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) (i : S.ι) : Nat :=
  letI := S.addCommGroup i
  letI := S.module i
  Module.finrank k (S.V i)

lemma card_ne_zero {k : Type u} [Field k] [CharZero k] {G : Type v} [Group G] [Fintype G] :
    (Nat.card G : k) ≠ 0 := by
  have hpos : 0 < Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

noncomputable instance instInvertibleCard {k : Type u} [Field k] [CharZero k] {G : Type v}
    [Group G] [Fintype G] : Invertible (Nat.card G : k) :=
  invertibleOfNonzero (card_ne_zero (k := k) (G := G))

section Part2

variable {k : Type u} {G : Type v}
  [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]

/-- Subspace of class functions G → k. -/
def ClassFun (k : Type u) (G : Type v) [Field k] [Group G] : Submodule k (G → k) where
  carrier := {f | ∀ g h : G, f (h * g * h⁻¹) = f g}
  add_mem' {f₁ f₂} h₁ h₂ g h := by simp [h₁ g h, h₂ g h]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf g h := by simp [hf g h]

noncomputable def classFunEquivConj (k : Type u) (G : Type v) [Field k] [Group G] :
    ClassFun k G ≃ₗ[k] (ConjClasses G → k) where
  toFun f := Quotient.lift (fun g => f.1 g) (by
    intro g₁ g₂ h
    rcases isConj_iff.mp h with ⟨x, rfl⟩
    exact (f.2 g₁ x).symm)
  map_add' f₁ f₂ := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl
  map_smul' a f := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl
  invFun φ := ⟨fun g => φ (ConjClasses.mk g), fun g h =>
    congrArg φ (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩).symm)⟩
  left_inv f := by
    apply Subtype.ext
    ext g
    rfl
  right_inv φ := by
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    rfl

noncomputable instance instFintypeConjClasses : Fintype (ConjClasses G) := by
  classical
  exact Fintype.ofSurjective ConjClasses.mk ConjClasses.mk_surjective

instance instFiniteDimensionalClassFun : FiniteDimensional k (ClassFun k G) :=
  (classFunEquivConj k G).symm.finiteDimensional

lemma finrank_classFun : Module.finrank k (ClassFun k G) = Nat.card (ConjClasses G) := by
  rw [(classFunEquivConj k G).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- Maschke complement for any subrepresentation of a finite-dimensional representation. -/
lemma exists_subrep_compl {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) (U : Subrepresentation ρ) :
    ∃ U' : Subrepresentation ρ, U ⊓ U' = ⊥ ∧ U ⊔ U' = ⊤ := by
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl U.toSubmodule
  let π0 : W →ₗ[k] W := U.toSubmodule.subtype.comp (Submodule.linearProjOfIsCompl U.toSubmodule V hV)
  have hπ0_mem : ∀ w : W, π0 w ∈ U.toSubmodule := fun w =>
    (Submodule.linearProjOfIsCompl U.toSubmodule V hV w).2
  have hπ0_id : ∀ u ∈ U.toSubmodule, π0 u = u := fun u hu => by
    change ((Submodule.linearProjOfIsCompl U.toSubmodule V hV u) : W) = u
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hV ⟨u, hu⟩)
  let π : W →ₗ[k] W :=
    (Nat.card G : k)⁻¹ • ∑ g : G, (ρ g).comp (π0.comp (ρ g⁻¹))
  have hπ_mem : ∀ w : W, π w ∈ U.toSubmodule := fun w => by
    apply U.toSubmodule.smul_mem
    rw [LinearMap.sum_apply]
    apply U.toSubmodule.sum_mem
    intro g _
    exact U.apply_mem_toSubmodule g (hπ0_mem _)
  have hπ_id : ∀ u ∈ U.toSubmodule, π u = u := fun u hu => by
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    have hterm : ∀ g : G, ρ g (π0 (ρ g⁻¹ u)) = u := fun g => by
      rw [hπ0_id _ (U.apply_mem_toSubmodule g⁻¹ hu)]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      ← Nat.card_eq_fintype_card, inv_mul_cancel₀ (card_ne_zero (k := k) (G := G)), one_smul]
  have hπ_comm : ∀ h : G, ∀ w : W, π (ρ h w) = ρ h (π w) := fun h w => by
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      map_smul, map_sum]
    congr 1
    have hw : ρ h⁻¹ (ρ h w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)).symm
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, Module.End.mul_apply, hw]
  let U' : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker π
      apply_mem_toSubmodule := fun g w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        rw [hπ_comm g w, hw, map_zero] }
  refine ⟨U', ?_, ?_⟩
  · apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_inf]
    change _ = (⊥ : Submodule k W)
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxU, hxK⟩
    change π x = 0 at hxK
    rw [hπ_id x hxU] at hxK
    exact hxK
  · apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_sup]
    change _ = (⊤ : Submodule k W)
    rw [eq_top_iff]
    intro w _
    rw [Submodule.mem_sup]
    refine ⟨π w, hπ_mem w, w - π w, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hπ_id (π w) (hπ_mem w), sub_self]

/-- Every nonzero finite-dimensional subrepresentation contains an irreducible one. -/
lemma exists_irred_le {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) :
    ∀ n : ℕ, ∀ U : Subrepresentation ρ, Module.finrank k U.toSubmodule = n → U ≠ ⊥ →
      ∃ M : Subrepresentation ρ, M ≤ U ∧ M.toRepresentation.IsIrreducible := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn hUne
    by_cases hirr : ∀ N : Subrepresentation ρ, N ≤ U → N = ⊥ ∨ N = U
    · refine ⟨U, le_rfl, ?_⟩
      have hne : Nontrivial (Subrepresentation U.toRepresentation) := by
        refine ⟨⟨⊥, ⊤, ?_⟩⟩
        intro h
        apply hUne
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊥ : Submodule k W)
        rw [Submodule.eq_bot_iff]
        intro u hu
        have htop : (⊤ : Subrepresentation U.toRepresentation).toSubmodule =
            (⊥ : Subrepresentation U.toRepresentation).toSubmodule :=
          congr_arg Subrepresentation.toSubmodule h.symm
        have : (⟨u, hu⟩ : U.toSubmodule) ∈ (⊥ : Submodule k U.toSubmodule) := by
          have h2 : (⊤ : Submodule k U.toSubmodule) = ⊥ := htop
          rw [← h2]; exact Submodule.mem_top
        exact congr_arg Subtype.val ((Submodule.mem_bot k).mp this)
      refine ⟨fun N => ?_⟩
      let N' : Subrepresentation ρ :=
        { toSubmodule := N.toSubmodule.map U.toSubmodule.subtype
          apply_mem_toSubmodule := fun g w hw => by
            rcases Submodule.mem_map.mp hw with ⟨⟨u, hu⟩, huN, rfl⟩
            exact Submodule.mem_map.mpr ⟨⟨ρ g u, U.apply_mem_toSubmodule g hu⟩,
              N.apply_mem_toSubmodule g huN, rfl⟩ }
      have hN'le : N' ≤ U := fun w hw => by
        rcases Submodule.mem_map.mp hw with ⟨⟨u, hu⟩, _, rfl⟩
        exact hu
      rcases hirr N' hN'le with hbot | htop
      · left
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊥ : Submodule k U.toSubmodule)
        rw [Submodule.eq_bot_iff]
        intro ⟨u, hu⟩ huN
        have : u ∈ N'.toSubmodule := Submodule.mem_map.mpr ⟨⟨u, hu⟩, huN, rfl⟩
        have hb : N'.toSubmodule = ⊥ := congr_arg Subrepresentation.toSubmodule hbot
        rw [hb] at this
        exact Subtype.ext ((Submodule.mem_bot k).mp this)
      · right
        apply Subrepresentation.toSubmodule_injective
        change _ = (⊤ : Submodule k U.toSubmodule)
        rw [eq_top_iff]
        intro ⟨u, hu⟩ _
        have ht : N'.toSubmodule = U.toSubmodule := congr_arg Subrepresentation.toSubmodule htop
        have : u ∈ N'.toSubmodule := by rw [ht]; exact hu
        rcases Submodule.mem_map.mp this with ⟨⟨u', hu'⟩, hu'N, heq⟩
        have : (⟨u', hu'⟩ : U.toSubmodule) = ⟨u, hu⟩ := Subtype.ext heq
        rwa [← this]
    · push Not at hirr
      rcases hirr with ⟨N, hNle, hNbot, hNne⟩
      have hlt : Module.finrank k N.toSubmodule < n := by
        rw [← hn]
        apply Submodule.finrank_lt_finrank_of_lt
        exact lt_of_le_of_ne hNle (fun h => hNne (Subrepresentation.toSubmodule_injective h))
      obtain ⟨M, hMN, hMirr⟩ := ih _ hlt N rfl hNbot
      exact ⟨M, le_trans hMN hNle, hMirr⟩

/-- Transported regular representation of G on Fin (Fintype.card G) → k (in Type u). -/
noncomputable def regRep (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G]
    (e : G ≃ Fin (Fintype.card G)) :
    Representation k G (Fin (Fintype.card G) → k) where
  toFun g :=
    { toFun := fun φ i => φ (e (g⁻¹ * e.symm i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ i; simp
  map_mul' g h := by
    refine LinearMap.ext fun φ => funext fun i => ?_
    change φ (e ((g * h)⁻¹ * e.symm i)) = φ (e (h⁻¹ * e.symm (e (g⁻¹ * e.symm i))))
    simp [mul_inv_rev, mul_assoc]

/-- Class function as element of ClassFun k G for the i-th irrep in S. -/
noncomputable def charClassFun (S : CompleteIrrepSystem k G) (i : S.ι) : ClassFun k G :=
  ⟨systemChar S i, fun g h => by
    letI := S.addCommGroup i
    letI := S.module i
    exact (S.rep i).char_conj g h⟩

lemma charClassFun_linearIndependent (S : CompleteIrrepSystem k G) :
    LinearIndependent k (charClassFun S) := by
  letI := S.fintypeι
  letI := S.decEqι
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  letI := S.addCommGroup j
  letI := S.module j
  letI := S.finDim j
  letI := S.irred j
  have h0 : (Nat.card G : k)⁻¹ * ∑ g : G,
      (∑ i : S.ι, c i * systemChar S i g) * systemChar S j g⁻¹ = 0 := by
    have hfun : ∀ g : G, ∑ i : S.ι, c i * systemChar S i g = 0 := fun g => by
      have h := congr_arg (fun f : ClassFun k G => f.1 g) hc
      simpa [charClassFun, smul_eq_mul] using h
    simp [hfun]
  have hsum : (Nat.card G : k)⁻¹ * ∑ g : G,
      (∑ i : S.ι, c i * systemChar S i g) * systemChar S j g⁻¹ = c j := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : S.ι, (Nat.card G : k)⁻¹ *
        ∑ g : G, c i * (systemChar S i g * systemChar S j g⁻¹) = if i = j then c j else 0 := by
      intro i
      letI := S.addCommGroup i
      letI := S.module i
      letI := S.finDim i
      letI := S.irred i
      rw [← Finset.mul_sum, mul_left_comm]
      have horth := Representation.char_orthonormal (S.rep i) (S.rep j)
      change c i * ((Nat.card G : k)⁻¹ * ∑ g : G, (S.rep i).character g * (S.rep j).character g⁻¹) = _
      rw [horth]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exact absurd (S.pairwise_noniso j i h1).symm h2
      · subst h2; exact absurd ⟨Representation.Equiv.refl _⟩ h1
      · simp
    simp_rw [hterm]
    simp
  rw [← hsum, h0]

lemma classFun_orth_eq_zero (S : CompleteIrrepSystem k G) (f : ClassFun k G)
    (horth : ∀ i : S.ι, ∑ g : G, f.1 g * systemChar S i g⁻¹ = 0) :
    f = 0 := by
  classical
  -- For any representation ρ, T_ρ = ∑ g, f g • ρ g⁻¹ is an intertwining map
  have hT_irred : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W) [σ.IsIrreducible],
      ∑ g : G, f.1 g • σ g⁻¹ = 0 := by
    intro W _ _ _ σ _
    obtain ⟨i, ⟨φ⟩⟩ := S.complete W σ
    letI := S.addCommGroup i
    letI := S.module i
    letI := S.finDim i
    letI := S.irred i
    let T : Representation.IntertwiningMap σ σ :=
      { toLinearMap := ∑ g : G, f.1 g • σ g⁻¹
        isIntertwining' := fun h => by
          ext w
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul]
          let e : G ≃ G :=
            { toFun := fun g => h * g * h⁻¹
              invFun := fun g => h⁻¹ * g * h
              left_inv := fun g => by group
              right_inv := fun g => by group }
          rw [← Fintype.sum_equiv e _ _ (fun g => by
            simp only [e, Equiv.coe_fn_mk, f.2 g h]
            have hmul : (h * g * h⁻¹)⁻¹ * h = h * g⁻¹ := by group
            rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])] }
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 T
    have hTeq : T.toLinearMap = c • LinearMap.id := by
      have h := congr_arg Representation.IntertwiningMap.toLinearMap hc
      ext w
      simpa [Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun h.symm w
    have htr : LinearMap.trace k W T.toLinearMap = 0 := by
      simp only [T, map_sum, map_smul, smul_eq_mul]
      have hch : ∀ g : G, LinearMap.trace k W (σ g⁻¹) = systemChar S i g⁻¹ := fun g => by
        change σ.character g⁻¹ = (S.rep i).character g⁻¹
        rw [Representation.char_iso φ]
      simp_rw [hch]
      exact horth i
    rw [hTeq, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    have hdim0 : (Module.finrank k W : k) ≠ 0 := by
      have hneW : Nontrivial W := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        have htop : (⊤ : Subrepresentation σ) = ⊥ := by
          apply Subrepresentation.toSubmodule_injective
          ext v; simp [Subsingleton.elim v 0]
        exact bot_ne_top htop.symm
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Module.finrank_pos)
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right hdim0
    rw [hc0, zero_smul] at hTeq
    exact hTeq
  -- Apply to regular representation on Fin (Fintype.card G) → k
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let ρ := regRep k G e
  let Treg : (Fin (Fintype.card G) → k) →ₗ[k] (Fin (Fintype.card G) → k) :=
    ∑ g : G, f.1 g • ρ g⁻¹
  have hTreg_comm : ∀ h : G, ∀ w, Treg (ρ h w) = ρ h (Treg w) := fun h w => by
    simp only [Treg, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    let econj : G ≃ G :=
      { toFun := fun g => h * g * h⁻¹
        invFun := fun g => h⁻¹ * g * h
        left_inv := fun g => by group
        right_inv := fun g => by group }
    rw [← Fintype.sum_equiv econj _ _ (fun g => by
      simp only [econj, Equiv.coe_fn_mk, f.2 g h]
      have hmul : (h * g * h⁻¹)⁻¹ * h = h * g⁻¹ := by group
      rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])]
  let U : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker Treg
      apply_mem_toSubmodule := fun g w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        rw [hTreg_comm g w, hw, map_zero] }
  have hUtop : U = ⊤ := by
    by_contra hne
    obtain ⟨U', hinf, hsup⟩ := exists_subrep_compl ρ U
    have hU'ne : U' ≠ ⊥ := by
      intro hbot
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨M, hMU', hMirr⟩ := exists_irred_le ρ _ U' rfl hU'ne
    have hTM := hT_irred M.toSubmodule M.toRepresentation
    have hMU : M ≤ U := by
      intro w hwM
      change w ∈ LinearMap.ker Treg
      rw [LinearMap.mem_ker]
      have h0 := LinearMap.congr_fun hTM ⟨w, hwM⟩
      have hval := congr_arg Subtype.val h0
      simpa [Treg, Subrepresentation.toRepresentation] using hval
    have hMbot : M = ⊥ := by
      rw [← le_bot_iff, ← hinf]
      exact le_inf hMU hMU'
    have hneM : Nontrivial (Subrepresentation M.toRepresentation) := hMirr.toNontrivial
    obtain ⟨x, y, hxy⟩ := hneM
    apply hxy
    apply Subrepresentation.toSubmodule_injective
    ext ⟨v, hv⟩
    have hv0 : v = 0 := by
      have : M.toSubmodule = ⊥ := congr_arg Subrepresentation.toSubmodule hMbot
      rw [this] at hv
      exact (Submodule.mem_bot k).mp hv
    have : (⟨v, hv⟩ : M.toSubmodule) = 0 := Subtype.ext hv0
    simp [this]
  have hTreg0 : Treg = 0 := by
    rw [← LinearMap.ker_eq_top]
    exact congr_arg Subrepresentation.toSubmodule hUtop
  apply Subtype.ext
  funext x
  have h0 : Treg (Pi.single (e 1) 1) (e x⁻¹) = 0 := by rw [hTreg0]; rfl
  have hcalc : Treg (Pi.single (e 1) 1) (e x⁻¹) = f.1 x := by
    simp only [Treg, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_single x]
    · show f.1 x * (Pi.single (e 1) (1 : k) : Fin (Fintype.card G) → k)
        (e (x⁻¹⁻¹ * e.symm (e x⁻¹))) = f.1 x
      simp
    · intro g hgx
      show f.1 g * (Pi.single (e 1) (1 : k) : Fin (Fintype.card G) → k)
        (e (g⁻¹⁻¹ * e.symm (e x⁻¹))) = 0
      have hne : e (g * x⁻¹) ≠ e 1 := by
        intro heq
        apply hgx
        exact mul_inv_eq_one.mp (e.injective heq)
      simp [Pi.single_eq_of_ne hne]
  simpa using hcalc.symm.trans h0

lemma card_irrep_eq_card_conjClasses (S : CompleteIrrepSystem k G) :
    letI := S.fintypeι
    Fintype.card S.ι = Nat.card (ConjClasses G) := by
  letI := S.fintypeι
  letI := S.decEqι
  have hle2 : Fintype.card S.ι ≤ Module.finrank k (ClassFun k G) :=
    (charClassFun_linearIndependent S).fintype_card_le_finrank
  let ev : ClassFun k G →ₗ[k] (S.ι → k) :=
    { toFun := fun f i => ∑ g : G, f.1 g * systemChar S i g⁻¹
      map_add' := fun f₁ f₂ => by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext i
        simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    exact classFun_orth_eq_zero S f (fun i => congr_fun (LinearMap.mem_ker.mp hf) i)
  have hle1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at hle1
  rw [finrank_classFun] at hle1 hle2
  omega

/-- Basis of ClassFun k G formed by the irreducible characters of S. -/
noncomputable def charBasis (S : CompleteIrrepSystem k G) :
    Module.Basis S.ι k (ClassFun k G) := by
  letI := S.fintypeι
  letI := S.decEqι
  refine basisOfLinearIndependentOfCardEqFinrank' (charClassFun S)
    (charClassFun_linearIndependent S) ?_
  rw [finrank_classFun, card_irrep_eq_card_conjClasses S]

lemma charBasis_apply (S : CompleteIrrepSystem k G) (i : S.ι) :
    charBasis S i = charClassFun S i := by
  simp [charBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

lemma classFun_expand (S : CompleteIrrepSystem k G) (f : ClassFun k G) :
    letI := S.fintypeι
    f = ∑ i : S.ι,
      ((Nat.card G : k)⁻¹ * ∑ g : G, f.1 g * systemChar S i g⁻¹) • charClassFun S i := by
  letI := S.fintypeι
  letI := S.decEqι
  have hsum := (charBasis S).sum_repr f
  have hcoeff : ∀ j : S.ι, (charBasis S).repr f j =
      (Nat.card G : k)⁻¹ * ∑ g : G, f.1 g * systemChar S j g⁻¹ := by
    intro j
    letI := S.addCommGroup j
    letI := S.module j
    letI := S.finDim j
    letI := S.irred j
    have hfg : ∀ g : G, f.1 g = ∑ i : S.ι, (charBasis S).repr f i * systemChar S i g := fun g => by
      have h := congr_arg (fun φ : ClassFun k G => φ.1 g) hsum.symm
      simpa [charBasis_apply, charClassFun, smul_eq_mul] using h
    simp_rw [hfg, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ i : S.ι, (Nat.card G : k)⁻¹ *
        ∑ g : G, (charBasis S).repr f i * (systemChar S i g * systemChar S j g⁻¹) =
          if i = j then (charBasis S).repr f j else 0 := by
      intro i
      letI := S.addCommGroup i
      letI := S.module i
      letI := S.finDim i
      letI := S.irred i
      rw [← Finset.mul_sum, mul_left_comm]
      have horth := Representation.char_orthonormal (S.rep i) (S.rep j)
      change (charBasis S).repr f i *
        ((Nat.card G : k)⁻¹ * ∑ g : G, (S.rep i).character g * (S.rep j).character g⁻¹) = _
      rw [horth]
      split_ifs with h1 h2 h2
      · subst h2; simp
      · exact absurd (S.pairwise_noniso j i h1).symm h2
      · subst h2; exact absurd ⟨Representation.Equiv.refl _⟩ h1
      · simp
    simp_rw [hterm]
    simp
  conv_lhs => rw [← hsum]
  congr 1
  ext i
  rw [hcoeff i, charBasis_apply]


end Part2

lemma isIrreducible_of_finrank_eq_one {k : Type u} [Field k] {G : Type v} [Group G]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (h1 : Module.finrank k V = 1) :
    ρ.IsIrreducible := by
  have hne : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h0 : Module.finrank k V = 0 := by
      have htop : (⊤ : Submodule k V) = ⊥ := congr_arg Subrepresentation.toSubmodule h.symm
      rw [← finrank_top k V, htop, finrank_bot]
    omega
  refine ⟨fun W => ?_⟩
  have hle : Module.finrank k W.toSubmodule ≤ 1 := by
    rw [← h1]; exact Submodule.finrank_le W.toSubmodule
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · left
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.finrank_eq_zero.mp h0
  · right
    apply Subrepresentation.toSubmodule_injective
    exact Submodule.eq_top_of_finrank_eq (h1'.trans h1.symm)


/-- Irreducibility is transported along an equivalence. -/
theorem irreducible_of_equiv {k : Type u} [Field k] {G : Type v} [Group G] {V W : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (φ : ρ.Equiv σ) [hρ : ρ.IsIrreducible] : σ.IsIrreducible := by
  have hφ : ∀ g v, φ (ρ g v) = σ g (φ v) := fun g v =>
    LinearMap.congr_fun (φ.isIntertwining' g) v
  let back : Subrepresentation σ → Subrepresentation ρ := fun N =>
    { toSubmodule := N.toSubmodule.comap φ.toLinearMap
      apply_mem_toSubmodule := fun g v hv => by
        change φ (ρ g v) ∈ N.toSubmodule
        rw [hφ]
        exact N.apply_mem_toSubmodule g hv }
  have hback : Function.Injective back := by
    intro N N' h
    apply Subrepresentation.toSubmodule_injective
    ext w
    obtain ⟨v, rfl⟩ := φ.toLinearEquiv.surjective w
    have h1 : v ∈ (back N).toSubmodule ↔ v ∈ (back N').toSubmodule := by rw [h]
    exact h1
  have hbot : back ⊥ = ⊥ := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    change φ v = 0 ↔ v = 0
    exact φ.toLinearEquiv.map_eq_zero_iff
  have htop : back ⊤ = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  have hne : Nontrivial (Subrepresentation σ) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have := hρ.toNontrivial
    exact bot_ne_top (hbot.symm.trans ((congrArg back h).trans htop))
  refine ⟨fun N => ?_⟩
  rcases hρ.eq_bot_or_eq_top (back N) with h | h
  · exact Or.inl (hback (h.trans hbot.symm))
  · exact Or.inr (hback (h.trans htop.symm))

/-- A complete system of irreducible representations exists. -/
theorem system_exists (G : Type) [Group G] [Fintype G] :
    ∃ S : CompleteIrrepSystem ℂ G, ∃ i, ∀ g, systemChar S i g = 1 := by
  classical
  let R := Σ n : ℕ, {ρ : Representation ℂ G (Fin n → ℂ) // ρ.IsIrreducible}
  let ch : R → ClassFun ℂ G := fun r => ⟨r.2.1.character, fun g h => r.2.1.char_conj g h⟩
  have hiso : ∀ r s : R, ch r = ch s → Nonempty (r.2.1.Equiv s.2.1) := by
    intro r s h
    have := r.2.2
    have := s.2.2
    have h1 := Representation.char_orthonormal s.2.1 r.2.1
    have h2 := Representation.char_orthonormal s.2.1 s.2.1
    rw [if_pos ⟨Representation.Equiv.refl _⟩] at h2
    have h3 : r.2.1.character = s.2.1.character := congrArg Subtype.val h
    rw [h3, h2] at h1
    by_contra hn
    rw [if_neg hn] at h1
    exact one_ne_zero h1
  have hli : LinearIndependent ℂ (fun c : Set.range ch => (c : ClassFun ℂ G)) := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    obtain ⟨r, hr⟩ := j.2
    have := r.2.2
    have h0 : (Nat.card G : ℂ)⁻¹ * ∑ g : G,
        (∑ i ∈ s, c i * i.1.1 g) * r.2.1.character g⁻¹ = 0 := by
      have hfun : ∀ g : G, ∑ i ∈ s, c i * i.1.1 g = 0 := fun g => by
        have h := congr_arg (fun f : ClassFun ℂ G => f.1 g) hc
        simpa [smul_eq_mul] using h
      simp [hfun]
    simp_rw [Finset.sum_mul, mul_assoc] at h0
    rw [Finset.sum_comm, Finset.mul_sum] at h0
    have hterm : ∀ i ∈ s, (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, c i * (i.1.1 g * r.2.1.character g⁻¹) = if i = j then c j else 0 := by
      intro i _
      obtain ⟨q, hq⟩ := i.2
      have := q.2.2
      rw [← Finset.mul_sum, mul_left_comm]
      have horth := Representation.char_orthonormal q.2.1 r.2.1
      have e : ∀ g, i.1.1 g = q.2.1.character g := fun g => by rw [← hq]
      simp_rw [e]
      rw [horth]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos (hiso r q (hr.trans hq.symm)), mul_one]
      · rw [if_neg hij, if_neg, mul_zero]
        rintro ⟨φ⟩
        apply hij
        apply Subtype.ext
        rw [← hq, ← hr]
        exact Subtype.ext (Representation.char_iso φ).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j, if_pos hj] at h0
    exact h0
  have hfin : Finite (Set.range ch) := hli.finite
  let _ : Fintype (Set.range ch) := Fintype.ofFinite _
  let e := Fintype.equivFin (Set.range ch)
  choose pick hpick using fun c : Set.range ch => c.2
  have hcomplete : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) [σ.IsIrreducible],
      ∃ i : Set.range ch, Nonempty ((pick i).2.1.Equiv σ) := by
    intro W _ _ _ σ _
    let b := (Module.finBasis ℂ W).equivFun
    let σ' : Representation ℂ G (Fin (Module.finrank ℂ W) → ℂ) :=
      { toFun := fun g => b.toLinearMap ∘ₗ σ g ∘ₗ b.symm.toLinearMap
        map_one' := by ext; simp
        map_mul' := fun g h => by
          refine LinearMap.ext fun x => ?_
          simp }
    let φ : σ.Equiv σ' := Representation.Equiv.mk b (fun g => by
      refine LinearMap.ext fun x => ?_
      simp [σ'])
    have hσ' : σ'.IsIrreducible := irreducible_of_equiv φ
    let r : R := ⟨_, σ', hσ'⟩
    obtain ⟨ψ⟩ := hiso (pick ⟨ch r, r, rfl⟩) r (hpick ⟨ch r, r, rfl⟩)
    exact ⟨_, ⟨ψ.trans φ.symm⟩⟩
  let S : CompleteIrrepSystem ℂ G :=
    { ι := Set.range ch
      fintypeι := inferInstance
      decEqι := inferInstance
      V := fun i => Fin (pick i).1 → ℂ
      addCommGroup := fun i => inferInstance
      module := fun i => inferInstance
      finDim := fun i => inferInstance
      rep := fun i => (pick i).2.1
      irred := fun i => (pick i).2.2
      pairwise_noniso := fun i j ⟨φ⟩ => by
        apply Subtype.ext
        rw [← hpick i, ← hpick j]
        exact Subtype.ext (Representation.char_iso φ)
      complete := fun W _ _ _ σ _ => hcomplete W σ }
  let τ : Representation ℂ G ℂ := Representation.trivial ℂ G ℂ
  have hτ : τ.IsIrreducible := isIrreducible_of_finrank_eq_one τ (Module.finrank_self ℂ)
  obtain ⟨i, ⟨φ⟩⟩ := hcomplete ℂ τ
  refine ⟨S, i, fun g => ?_⟩
  change (pick i).2.1.character g = 1
  rw [Representation.char_iso φ]
  simp [Representation.character, τ]

/-- The facts on irreducible characters that are used below. -/
theorem irr_exists (G : Type) [Group G] [Fintype G] :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (χ : I → G → ℂ) (d : I → ℕ) (i0 : I),
      (∀ i g h, χ i (h * g * h⁻¹) = χ i g) ∧ (∀ i, χ i 1 = d i) ∧ (∀ i, 0 < d i) ∧
      (∀ g, χ i0 g = 1) ∧
      (∀ i, ∑ g, χ i g * χ i g⁻¹ = (Nat.card G : ℂ)) ∧
      (∀ f : G → ℂ, (∀ g h, f (h * g * h⁻¹) = f g) → ∀ g, f g =
        ∑ i, ((Nat.card G : ℂ)⁻¹ * ∑ x, f x * χ i x⁻¹) * χ i g) ∧
      (∀ (A : Subgroup G) [Fintype A] (l : A →* ℂˣ) i, ∃ m : ℕ,
        ∑ x : A, χ i x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card A * m) ∧
      (∀ i j, i ≠ j → ∑ g, χ i g * χ j g⁻¹ = 0) ∧
      ∀ i j, ∃ c : ℕ, ∑ x, χ i x⁻¹ * χ j x⁻¹ = Nat.card G * c := by
  obtain ⟨S, i0, hi0⟩ := system_exists G
  let _ := S.fintypeι
  let _ := S.decEqι
  have hG : (Nat.card G : ℂ) ≠ 0 := card_ne_zero (k := ℂ) (G := G)
  refine ⟨S.ι, inferInstance, inferInstance, systemChar S, systemDim S, i0, ?_, ?_, ?_, hi0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i g h
    exact (charClassFun S i).2 g h
  · intro i
    let _ := S.addCommGroup i
    let _ := S.module i
    let _ := S.finDim i
    exact (S.rep i).char_one
  · intro i
    let _ := S.addCommGroup i
    let _ := S.module i
    have := S.finDim i
    have := S.irred i
    have hne : Nontrivial (S.V i) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have htop : (⊤ : Subrepresentation (S.rep i)) = ⊥ := by
        apply Subrepresentation.toSubmodule_injective
        ext v; simp [Subsingleton.elim v 0]
      have := (S.irred i).toNontrivial
      exact bot_ne_top htop.symm
    exact Module.finrank_pos (R := ℂ) (M := S.V i)
  · intro i
    let _ := S.addCommGroup i
    let _ := S.module i
    have := S.finDim i
    have := S.irred i
    have h := Representation.char_orthonormal (S.rep i) (S.rep i)
    rw [if_pos ⟨Representation.Equiv.refl _⟩] at h
    change ∑ g, (S.rep i).character g * (S.rep i).character g⁻¹ = _
    field_simp at h
    exact h
  · intro f hf g
    have h := congrArg (fun φ : ClassFun ℂ G => φ.1 g) (classFun_expand S ⟨f, hf⟩)
    simpa [charClassFun, smul_eq_mul] using h
  · intro A _ l i
    let _ := S.addCommGroup i
    let _ := S.module i
    have := S.finDim i
    let σ : Representation ℂ A (S.V i) := (S.rep i).comp A.subtype
    let ρ : Representation ℂ A ℂ :=
      { toFun := fun x => ((l x : ℂˣ) : ℂ) • LinearMap.id
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp [mul_comm] }
    have hA : (Nat.card A : ℂ) ≠ 0 := card_ne_zero (k := ℂ) (G := A)
    refine ⟨Module.finrank ℂ (Representation.IntertwiningMap ρ σ), ?_⟩
    have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
    rw [← h, mul_inv_cancel_left₀ hA]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ρ.character x⁻¹ = ((l x⁻¹ : ℂˣ) : ℂ) := by
      change LinearMap.trace ℂ ℂ (((l x⁻¹ : ℂˣ) : ℂ) • LinearMap.id) = _
      rw [map_smul, LinearMap.trace_id]; simp
    rw [h1]
    rfl
  · intro i j hij
    let _ := S.addCommGroup i
    let _ := S.module i
    have := S.finDim i
    have := S.irred i
    let _ := S.addCommGroup j
    let _ := S.module j
    have := S.finDim j
    have := S.irred j
    have h := Representation.char_orthonormal (S.rep i) (S.rep j)
    rw [if_neg fun h => hij (S.pairwise_noniso j i h).symm] at h
    change ∑ g, (S.rep i).character g * (S.rep j).character g⁻¹ = _
    field_simp at h
    rw [mul_zero] at h
    exact h
  · intro i j
    let _ := S.addCommGroup i
    let _ := S.module i
    have := S.finDim i
    let _ := S.addCommGroup j
    let _ := S.module j
    have := S.finDim j
    refine ⟨Module.finrank ℂ (Representation.IntertwiningMap (S.rep j) (S.rep i).dual), ?_⟩
    have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (S.rep j) (S.rep i).dual
    rw [← h, mul_inv_cancel_left₀ hG]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Representation.char_dual]
    rfl


/-! ### Linear characters of a finite commutative group -/

theorem dual_finite {B : Type*} [Group B] [Finite B] (hc : ∀ x y : B, x * y = y * x) :
    Finite (B →* ℂˣ) := by
  let _ : CommGroup B := { mul_comm := hc }
  have h := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity B ℂ
  exact Nat.finite_of_card_ne_zero (h ▸ Nat.card_pos.ne')

theorem dual_card {B : Type*} [Group B] [Finite B] (hc : ∀ x y : B, x * y = y * x) :
    Nat.card (B →* ℂˣ) = Nat.card B := by
  let _ : CommGroup B := { mul_comm := hc }
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity B ℂ

theorem dual_sep {B : Type*} [Group B] [Finite B] (hc : ∀ x y : B, x * y = y * x) {x : B}
    (hx : x ≠ 1) : ∃ l : B →* ℂˣ, l x ≠ 1 := by
  let _ : CommGroup B := { mul_comm := hc }
  exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity B ℂ hx

theorem orth1 {B : Type*} [Group B] [Fintype B] [DecidableEq (B →* ℂˣ)] (l l' : B →* ℂˣ) :
    ∑ x, ((l x : ℂˣ) : ℂ) * ((l' x⁻¹ : ℂˣ) : ℂ) = if l = l' then (Nat.card B : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp_rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]
    simp [Nat.card_eq_fintype_card]
  · obtain ⟨y, hy⟩ : ∃ y, l y ≠ l' y := by
      by_contra hcon
      push Not at hcon
      exact h (MonoidHom.ext hcon)
    have h1 : ((l y : ℂˣ) : ℂ) * ((l' y⁻¹ : ℂˣ) : ℂ) ≠ 1 := by
      rw [← Units.val_mul, Ne, Units.val_eq_one, map_inv, mul_inv_eq_one]
      exact hy
    have h2 : (((l y : ℂˣ) : ℂ) * ((l' y⁻¹ : ℂˣ) : ℂ)) *
        ∑ x, ((l x : ℂˣ) : ℂ) * ((l' x⁻¹ : ℂˣ) : ℂ) =
        ∑ x, ((l x : ℂˣ) : ℂ) * ((l' x⁻¹ : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => ?_
      simp only [Equiv.coe_mulLeft, map_mul, map_inv, mul_inv_rev, Units.val_mul]
      ring
    have h3 := sub_eq_zero.mpr h2
    rw [← sub_one_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1)

theorem orth2 {B : Type*} [Group B] [Fintype B] [Fintype (B →* ℂˣ)] [DecidableEq B]
    (hc : ∀ x y : B, x * y = y * x) (x : B) :
    ∑ l : B →* ℂˣ, ((l x : ℂˣ) : ℂ) = if x = 1 then (Nat.card B : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← dual_card hc, Nat.card_eq_fintype_card]
  · obtain ⟨k, hk⟩ := dual_sep hc h
    have h1 : ((k x : ℂˣ) : ℂ) ≠ 1 := by rwa [Ne, Units.val_eq_one]
    have h2 : ((k x : ℂˣ) : ℂ) * ∑ l : B →* ℂˣ, ((l x : ℂˣ) : ℂ) =
        ∑ l : B →* ℂˣ, ((l x : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun l => ?_
      simp
    have h3 := sub_eq_zero.mpr h2
    rw [← sub_one_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1)

theorem four1 {B : Type*} [Group B] [Fintype B] [Fintype (B →* ℂˣ)]
    (hc : ∀ x y : B, x * y = y * x) (f : B → ℂ) (m : (B →* ℂˣ) → ℕ)
    (hm : ∀ l, ∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card B * m l) : f 1 = ∑ l, (m l : ℂ) := by
  classical
  have h0 : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ h0
  rw [Finset.mul_sum]
  simp_rw [← hm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth2 hc, inv_eq_one]
  simp [mul_comm]

theorem four2 {B : Type*} [Group B] [Fintype B] [Fintype (B →* ℂˣ)]
    (hc : ∀ x y : B, x * y = y * x) (f : B → ℂ) (m : (B →* ℂˣ) → ℕ)
    (hm : ∀ l, ∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card B * m l) :
    ∑ x, f x * f x⁻¹ = Nat.card B * ∑ l, (m l : ℂ) ^ 2 := by
  classical
  have h0 : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ h0
  have e1 : (Nat.card B : ℂ) * (Nat.card B * ∑ l, (m l : ℂ) ^ 2) =
      ∑ l : B →* ℂˣ, (∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ)) * (∑ y, f y * ((l y⁻¹ : ℂˣ) : ℂ)) := by
    simp_rw [hm]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e1]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (B →* ℂˣ)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e2 : ∀ y, ∑ l : B →* ℂˣ, f x * ((l x⁻¹ : ℂˣ) : ℂ) * (f y * ((l y⁻¹ : ℂˣ) : ℂ)) =
      if y = x⁻¹ then Nat.card B * (f x * f y) else 0 := by
    intro y
    have e3 : ∀ l : B →* ℂˣ, f x * ((l x⁻¹ : ℂˣ) : ℂ) * (f y * ((l y⁻¹ : ℂˣ) : ℂ)) =
        f x * f y * ((l (x⁻¹ * y⁻¹) : ℂˣ) : ℂ) := by
      intro l; rw [map_mul, Units.val_mul]; ring
    simp_rw [e3]
    rw [← Finset.mul_sum, orth2 hc]
    have : x⁻¹ * y⁻¹ = 1 ↔ y = x⁻¹ := by
      rw [mul_inv_eq_one, eq_comm]
    simp only [this]
    split_ifs <;> ring
  simp_rw [e2]
  simp


/-! ### Induction from a nilpotent Hall subgroup -/

section Ind

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

/-- Conjugation by an element of the normalizer. -/
def cj (A : Subgroup G) (t : Subgroup.normalizer (A : Set G)) : A →* A where
  toFun x := ⟨t * x * (t : G)⁻¹, (Subgroup.mem_normalizer_iff.mp t.2 x).mp x.2⟩
  map_one' := by simp
  map_mul' x y := Subtype.ext (by simp)

theorem cj_mul (A : Subgroup G) (s t : Subgroup.normalizer (A : Set G)) :
    cj A (s * t) = (cj A s).comp (cj A t) := by
  ext x; simp [cj, mul_assoc]

theorem cj_one (A : Subgroup G) : cj A 1 = MonoidHom.id A := by
  ext x; simp [cj]

/-- Extension by zero. -/
noncomputable def ex (A : Subgroup G) (l : A →* ℂˣ) (g : G) : ℂ :=
  if h : g ∈ A then ((l ⟨g, h⟩ : ℂˣ) : ℂ) else 0

theorem ex_coe (A : Subgroup G) (l : A →* ℂˣ) (x : A) : ex A l x = ((l x : ℂˣ) : ℂ) := by
  simp [ex]

/-- The induced class function, times the order of `A`. -/
noncomputable def Phi (A : Subgroup G) (l : A →* ℂˣ) (g : G) : ℂ := ∑ t : G, ex A l (t * g * t⁻¹)

theorem Phi_conj (A : Subgroup G) (l : A →* ℂˣ) (g h : G) :
    Phi A l (h * g * h⁻¹) = Phi A l g := by
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun t => congrArg _ ?_
  simp only [Equiv.coe_mulRight]; group

theorem Phi_one (A : Subgroup G) (l : A →* ℂˣ) : Phi A l 1 = Nat.card G := by
  have : ∀ t : G, ex A l (t * 1 * t⁻¹) = 1 := fun t => by
    have h : t * 1 * t⁻¹ = ((1 : A) : G) := by simp
    rw [h, ex_coe]; simp
  simp only [Phi, this]
  simp [Nat.card_eq_fintype_card]

theorem sum_sub (A : Subgroup G) (f : G → ℂ) (h : ∀ x, x ∉ A → f x = 0) :
    ∑ x, f x = ∑ x : A, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (¬ · ∈ A))
    (fun x hx => h x (Finset.mem_filter.mp hx).2), add_zero]
  exact Finset.sum_subtype _ (by simp) f

theorem Phi_sum (A : Subgroup G) (l : A →* ℂˣ) (F : G → ℂ) (hF : ∀ g h, F (h * g * h⁻¹) = F g) :
    ∑ g, Phi A l g * F g⁻¹ = Nat.card G * ∑ x : A, ((l x : ℂˣ) : ℂ) * F (x : G)⁻¹ := by
  simp_rw [Phi, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ t : G, ∑ g, ex A l (t * g * t⁻¹) * F g⁻¹ =
      ∑ x : A, ((l x : ℂˣ) : ℂ) * F (x : G)⁻¹ := by
    intro t
    have h2 : ∑ g, ex A l (t * g * t⁻¹) * F g⁻¹ = ∑ g, ex A l g * F g⁻¹ := by
      refine Fintype.sum_equiv (MulAut.conj t).toEquiv _ _ fun g => ?_
      change _ = ex A l (t * g * t⁻¹) * F (t * g * t⁻¹)⁻¹
      rw [← hF g⁻¹ t]
      congr 2; group
    rw [h2, sum_sub A]
    · simp_rw [ex_coe]
    · intro x hx; simp [ex, hx]
  simp_rw [h1]
  simp [Nat.card_eq_fintype_card]

theorem sum_inv {B : Type*} [Group B] [Fintype B] (f g : B → ℂ) :
    ∑ x, f x * g x⁻¹ = ∑ x, g x * f x⁻¹ := by
  refine Fintype.sum_equiv (Equiv.inv B) _ _ fun x => ?_
  simp [mul_comm]

/-- Expansion of the inner product of two differences of induced characters. -/
theorem parseval {I : Type} [Fintype I] (χ : I → G → ℂ)
    (hcl : ∀ i g h, χ i (h * g * h⁻¹) = χ i g)
    (hexp : ∀ f : G → ℂ, (∀ g h, f (h * g * h⁻¹) = f g) → ∀ g, f g =
        ∑ i, ((Nat.card G : ℂ)⁻¹ * ∑ x, f x * χ i x⁻¹) * χ i g)
    (A B : Subgroup G) (l1 l2 : A →* ℂˣ) (l3 l4 : B →* ℂˣ) (u1 u2 v1 v2 : I → ℂ)
    (h1 : ∀ i, ∑ x : A, χ i x * ((l1 x⁻¹ : ℂˣ) : ℂ) = Nat.card A * u1 i)
    (h2 : ∀ i, ∑ x : A, χ i x * ((l2 x⁻¹ : ℂˣ) : ℂ) = Nat.card A * u2 i)
    (h3 : ∀ i, ∑ x : B, χ i x * ((l3 x⁻¹ : ℂˣ) : ℂ) = Nat.card B * v1 i)
    (h4 : ∀ i, ∑ x : B, χ i x * ((l4 x⁻¹ : ℂˣ) : ℂ) = Nat.card B * v2 i) :
    (Nat.card A * Nat.card B * ∑ i, (u1 i - u2 i) * (v1 i - v2 i) =
      ∑ x : A, (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) *
        (Phi B l3 (x : G)⁻¹ - Phi B l4 (x : G)⁻¹)) ∧
    ∑ i, (u1 i - u2 i) * χ i 1 = 0 := by
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hA : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have co : ∀ (D : Subgroup G) (l : D →* ℂˣ) (w : I → ℂ),
      (∀ i, ∑ x : D, χ i x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card D * w i) →
      ∀ i, ∑ x, Phi D l x * χ i x⁻¹ = Nat.card G * (Nat.card D * w i) := by
    intro D l w h i
    rw [Phi_sum D l (χ i) (hcl i), ← h i]
    congr 1
    exact sum_inv (fun x : D => ((l x : ℂˣ) : ℂ)) (fun x : D => χ i x)
  let w : G → ℂ := fun g => Phi A l1 g - Phi A l2 g
  let w' : G → ℂ := fun g => Phi B l3 g - Phi B l4 g
  have hw : ∀ g h, w (h * g * h⁻¹) = w g := fun g h => by simp only [w, Phi_conj]
  have hw' : ∀ g h, w' (h * g * h⁻¹) = w' g := fun g h => by simp only [w', Phi_conj]
  have hwc : ∀ g, w g = ∑ i, (Nat.card A * (u1 i - u2 i)) * χ i g := by
    intro g
    rw [hexp w hw g]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [w, sub_mul, Finset.sum_sub_distrib]
    rw [co A l1 u1 h1, co A l2 u2 h2]
    field_simp
  have hwc' : ∀ i, ∑ x, χ i x * w' x⁻¹ = Nat.card G * (Nat.card B * (v1 i - v2 i)) := by
    intro i
    rw [sum_inv]
    simp only [w', sub_mul, Finset.sum_sub_distrib]
    rw [co B l3 v1 h3, co B l4 v2 h4]
    ring
  constructor
  · apply mul_left_cancel₀ hG
    have e1 : ∑ x, w x * w' x⁻¹ = Nat.card G * ∑ x : A,
        (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) * w' (x : G)⁻¹ := by
      simp only [w, sub_mul, Finset.sum_sub_distrib]
      rw [Phi_sum A l1 w' hw', Phi_sum A l2 w' hw']
      ring
    refine Eq.trans ?_ e1
    simp_rw [hwc, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hwc']
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have e1 := hwc 1
    simp only [w, Phi_one, sub_self, mul_assoc] at e1
    rw [← Finset.mul_sum] at e1
    exact (mul_eq_zero.mp e1.symm).resolve_left hA

variable {A : Subgroup G}

theorem Phi_good (hA : Good A) (l l' : A →* ℂˣ) (x : A) :
    Phi A l x - Phi A l' x = ∑ t : Subgroup.normalizer (A : Set G),
      (((l (cj A t x) : ℂˣ) : ℂ) - ((l' (cj A t x) : ℂˣ) : ℂ)) := by
  by_cases hx : x = 1
  · subst hx
    simp [Phi_one]
  · have hx1 : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
    rw [Phi, Phi, ← Finset.sum_sub_distrib, sum_sub (Subgroup.normalizer (A : Set G))]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have h : (t : G) * x * (t : G)⁻¹ = ((cj A t x : A) : G) := rfl
      rw [h, ex_coe, ex_coe]
    · intro t ht
      have : t * x * t⁻¹ ∉ A := fun h => ht (hA.ti x x.2 hx1 t h)
      simp [ex, this]

/-- The number of elements of the normalizer that carry `l'` to `l`. -/
noncomputable def R (A : Subgroup G) (l l' : A →* ℂˣ) : ℂ :=
  ∑ t : Subgroup.normalizer (A : Set G), if l = l'.comp (cj A t) then 1 else 0

theorem pair_same (hA : Good A) (l1 l2 l3 l4 : A →* ℂˣ) :
    ∑ x : A, (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) *
        (Phi A l3 (x : G)⁻¹ - Phi A l4 (x : G)⁻¹) =
      Nat.card A * (R A l1 l3 - R A l1 l4 - R A l2 l3 + R A l2 l4) := by
  have h : ∀ x : A, Phi A l3 (x : G)⁻¹ - Phi A l4 (x : G)⁻¹ =
      ∑ t : Subgroup.normalizer (A : Set G),
      (((l3.comp (cj A t) x⁻¹ : ℂˣ) : ℂ) - ((l4.comp (cj A t) x⁻¹ : ℂˣ) : ℂ)) :=
    fun x => Phi_good hA l3 l4 x⁻¹
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ t : Subgroup.normalizer (A : Set G),
      ∑ x : A, (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) *
      (((l3.comp (cj A t) x⁻¹ : ℂˣ) : ℂ) - ((l4.comp (cj A t) x⁻¹ : ℂˣ) : ℂ)) =
      Nat.card A * ((if l1 = l3.comp (cj A t) then 1 else 0) -
        (if l1 = l4.comp (cj A t) then 1 else 0) - (if l2 = l3.comp (cj A t) then 1 else 0) +
        (if l2 = l4.comp (cj A t) then 1 else 0)) := by
    intro t
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, orth1]
    split_ifs <;> ring
  simp_rw [h2]
  rw [← Finset.mul_sum]
  simp only [R, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem pair_cross {B : Subgroup G} (h : ∀ x t : G, x ∈ A → x ≠ 1 → t * x * t⁻¹ ∉ B)
    (l1 l2 : A →* ℂˣ) (l3 l4 : B →* ℂˣ) :
    ∑ x : A, (((l1 x : ℂˣ) : ℂ) - ((l2 x : ℂˣ) : ℂ)) *
        (Phi B l3 (x : G)⁻¹ - Phi B l4 (x : G)⁻¹) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x = 1
  · subst hx; simp
  · have hx1 : (x : G)⁻¹ ≠ 1 := fun h => hx (Subtype.ext (inv_eq_one.mp h))
    have h0 : ∀ l : B →* ℂˣ, Phi B l (x : G)⁻¹ = 0 := fun l =>
      Finset.sum_eq_zero fun t _ => by
        simp [ex, h _ t (A.inv_mem x.2) hx1]
    rw [h0, h0, sub_self, mul_zero]

/-- An element of the normalizer that fixes a nontrivial linear character lies in `A`. -/
theorem fix_mem (hA : Good A) {l : A →* ℂˣ} (hl : l ≠ 1) {t : Subgroup.normalizer (A : Set G)}
    (h : l.comp (cj A t) = l) : (t : G) ∈ A := by
  by_contra ht
  apply hl
  have hinj : Function.Injective (fun x : A => cj A t x * x⁻¹) := by
    intro x y hxy
    simp only at hxy
    have hz : cj A t (y⁻¹ * x) = y⁻¹ * x := by
      rw [map_mul, map_inv]
      have h1 : cj A t x = cj A t y * y⁻¹ * x := by rw [← hxy]; group
      rw [h1]; group
    by_contra hne
    have hne' : ((y⁻¹ * x : A) : G) ≠ 1 := fun h =>
      hne (inv_mul_eq_one.mp (Subtype.ext h : y⁻¹ * x = 1)).symm
    apply ht
    apply hA.cent _ (y⁻¹ * x).2 hne'
    have h2 : (t : G) * (y⁻¹ * x : A) * (t : G)⁻¹ = (y⁻¹ * x : A) := congrArg Subtype.val hz
    exact mul_inv_eq_iff_eq_mul.mp h2
  have hsurj := Finite.surjective_of_injective hinj
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  have := DFunLike.congr_fun h x
  simp only [MonoidHom.comp_apply] at this
  simp [map_mul, this]

theorem fix_of_mem (l : A →* ℂˣ) {t : Subgroup.normalizer (A : Set G)}
    (ht : (t : G) ∈ A) : l.comp (cj A t) = l := by
  ext x
  have : cj A t x = ⟨t, ht⟩ * x * (⟨t, ht⟩ : A)⁻¹ := rfl
  rw [MonoidHom.comp_apply, this, map_mul, map_mul, map_inv, mul_comm (l _), mul_inv_cancel_right]

theorem comp_inj (l l' : A →* ℂˣ) (t : Subgroup.normalizer (A : Set G)) :
    l.comp (cj A t) = l' ↔ l = l'.comp (cj A t⁻¹) := by
  constructor
  · rintro rfl
    rw [MonoidHom.comp_assoc, ← cj_mul, mul_inv_cancel, cj_one, MonoidHom.comp_id]
  · rintro rfl
    rw [MonoidHom.comp_assoc, ← cj_mul, inv_mul_cancel, cj_one, MonoidHom.comp_id]

theorem R_rel (hA : Good A) {l l' : A →* ℂˣ} (hl : l' ≠ 1)
    (h : ∃ t, l = l'.comp (cj A t)) : R A l l' = Nat.card A := by
  obtain ⟨s, rfl⟩ := h
  rw [R, Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun x _ => ⟨x, Subgroup.le_normalizer x.2⟩ * s) ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cj_mul, ← MonoidHom.comp_assoc, fix_of_mem l' (t := ⟨x, _⟩) x.2]
  · intro x _ y _ hxy
    have := mul_right_cancel hxy
    exact Subtype.ext
      (congrArg (fun z : Subgroup.normalizer (A : Set G) => (z : G)) this)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have h1 : l'.comp (cj A (t * s⁻¹)) = l' := by
      rw [cj_mul, ← MonoidHom.comp_assoc, ← ht, MonoidHom.comp_assoc, ← cj_mul, mul_inv_cancel,
        cj_one, MonoidHom.comp_id]
    exact ⟨⟨_, fix_mem hA hl h1⟩, Finset.mem_univ _, by
      apply Subtype.ext; simp⟩

theorem R_nrel {l l' : A →* ℂˣ} (h : ¬ ∃ t, l = l'.comp (cj A t)) : R A l l' = 0 := by
  push Not at h
  simp [R, h]

theorem R_one : R A 1 1 = Nat.card (Subgroup.normalizer (A : Set G)) := by
  simp [R, Nat.card_eq_fintype_card]

theorem R_one_left {l : A →* ℂˣ} (hl : l ≠ 1) : R A 1 l = 0 := by
  apply R_nrel
  rintro ⟨t, ht⟩
  exact hl (((comp_inj l 1 t).mp ht.symm).trans (MonoidHom.one_comp _))

theorem R_one_right {l : A →* ℂˣ} (hl : l ≠ 1) : R A l 1 = 0 := by
  apply R_nrel
  rintro ⟨t, ht⟩
  exact hl (ht.trans (MonoidHom.one_comp _))

/-- Conjugacy of nontrivial linear characters. -/
def orb (A : Subgroup G) : Setoid {l : A →* ℂˣ // l ≠ 1} where
  r l l' := ∃ t, l.1 = l'.1.comp (cj A t)
  iseqv := by
    refine ⟨fun l => ⟨1, by rw [cj_one, MonoidHom.comp_id]⟩, ?_, ?_⟩
    · rintro l l' ⟨t, ht⟩
      exact ⟨t⁻¹, (comp_inj _ _ _).mp ht.symm⟩
    · rintro l l' l'' ⟨t, ht⟩ ⟨s, hs⟩
      exact ⟨s * t, by rw [ht, hs, cj_mul, MonoidHom.comp_assoc]⟩

theorem orb_card (hA : Good A) [Fintype {l : A →* ℂˣ // l ≠ 1}]
    (l' : {l : A →* ℂˣ // l ≠ 1}) :
    Nat.card A * (Finset.univ.filter fun l => (orb A).r l l').card =
      Nat.card (Subgroup.normalizer (A : Set G)) := by
  have h1 : ∑ l : {l : A →* ℂˣ // l ≠ 1}, R A l.1 l'.1 =
      Nat.card (Subgroup.normalizer (A : Set G)) := by
    simp only [R]
    rw [Finset.sum_comm]
    have h2 : ∀ t : Subgroup.normalizer (A : Set G),
        (∑ l : {l : A →* ℂˣ // l ≠ 1}, if l.1 = l'.1.comp (cj A t) then (1 : ℂ) else 0) = 1 := by
      intro t
      have hne : l'.1.comp (cj A t) ≠ 1 := fun h =>
        l'.2 (((comp_inj _ _ t).mp h).trans (MonoidHom.one_comp _))
      rw [Fintype.sum_eq_single ⟨_, hne⟩]
      · simp
      · intro l hl
        rw [if_neg fun h => hl (Subtype.ext h)]
    simp [h2, Nat.card_eq_fintype_card]
  have h3 : ∀ l : {l : A →* ℂˣ // l ≠ 1}, R A l.1 l'.1 =
      if (orb A).r l l' then (Nat.card A : ℂ) else 0 := by
    intro l
    split_ifs with h
    · exact R_rel hA l'.2 h
    · exact R_nrel h
  simp_rw [h3] at h1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
  rw [mul_comm]
  exact_mod_cast h1

/-- Sum over the nontrivial linear characters by orbits. -/
theorem orb_sum (hA : Good A) [Fintype {l : A →* ℂˣ // l ≠ 1}] [Fintype (Quotient (orb A))]
    {e : ℕ} (he : Nat.card (Subgroup.normalizer (A : Set G)) = Nat.card A * e)
    (f : {l : A →* ℂˣ // l ≠ 1} → ℂ) (hf : ∀ l l', (orb A).r l l' → f l = f l') :
    ∑ l, f l = e * ∑ τ : Quotient (orb A), f τ.out := by
  rw [← Finset.sum_fiberwise Finset.univ (fun l => (Quotient.mk (orb A) l)) f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 : ∀ l, Quotient.mk (orb A) l = τ ↔ (orb A).r l τ.out := by
    intro l
    conv_lhs => rw [← Quotient.out_eq τ]
    exact Quotient.eq
  have h2 : ∀ l ∈ Finset.univ.filter (fun l => Quotient.mk (orb A) l = τ), f l = f τ.out :=
    fun l hl => hf _ _ ((h1 l).mp (Finset.mem_filter.mp hl).2)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  congr 2
  simp_rw [h1]
  have := orb_card hA τ.out
  rw [he] at this
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this

/-- Sum of a class function over the group. -/
theorem class_sum {K : Type} [Fintype K] (A : K → Subgroup G) (hA : ∀ k, Good (A k))
    (hjk : ∀ j k x t, x ∈ A j → x ≠ 1 → t * x * t⁻¹ ∈ A k → j = k)
    (hcov : ∀ x, x ≠ 1 → ∃ k t, t * x * t⁻¹ ∈ A k)
    (F : G → ℂ) (hF : ∀ g h, F (h * g * h⁻¹) = F g) :
    ∑ g, F g = F 1 + ∑ k, (Nat.card G : ℂ) / Nat.card (Subgroup.normalizer (A k : Set G)) *
      (∑ x : A k, F x - F 1) := by
  have h1 : ∀ k, ∑ g, ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
      Nat.card G * (∑ x : A k, F x - F 1) := by
    intro k
    rw [Finset.sum_comm]
    have h2 : ∀ t : G, ∑ g, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
        ∑ x : A k, F x - F 1 := by
      intro t
      have h3 : ∑ g, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
          ∑ g, (if g ∈ A k ∧ g ≠ 1 then F g else 0) := by
        refine Fintype.sum_equiv (MulAut.conj t).toEquiv _ _ fun g => ?_
        change _ = if t * g * t⁻¹ ∈ A k ∧ t * g * t⁻¹ ≠ 1 then F (t * g * t⁻¹) else 0
        rw [hF]
        have : t * g * t⁻¹ ≠ 1 ↔ g ≠ 1 := by
          rw [Ne, mul_inv_eq_one, mul_eq_left]
        simp only [this]
      rw [h3, sum_sub (A k) _ (fun x hx => by simp [hx])]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : A k)),
        ← Finset.add_sum_erase _ (fun x : A k => F x) (Finset.mem_univ (1 : A k))]
      have h4 : ∀ x ∈ Finset.univ.erase (1 : A k),
          (if (x : G) ∈ A k ∧ (x : G) ≠ 1 then F x else 0) = F x := by
        intro x hx
        rw [if_pos ⟨x.2, fun h => Finset.ne_of_mem_erase hx (Subtype.ext h)⟩]
      rw [Finset.sum_congr rfl h4]
      simp
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have h2 : ∀ g : G, g ≠ 1 → ∑ k, (Nat.card (Subgroup.normalizer (A k : Set G)) : ℂ)⁻¹ *
      ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) = F g := by
    intro g hg
    obtain ⟨k, s, hs⟩ := hcov g hg
    have hs1 : s * g * s⁻¹ ≠ 1 := by rwa [Ne, mul_inv_eq_one, mul_eq_left]
    have hst : ∀ t : G, t * s⁻¹ * (s * g * s⁻¹) * (t * s⁻¹)⁻¹ = t * g * t⁻¹ := fun t => by group
    rw [Fintype.sum_eq_single k]
    · have h3 : ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
          Nat.card (Subgroup.normalizer (A k : Set G)) * F g := by
        have h4 : ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) =
            ∑ t : G, (if t ∈ Subgroup.normalizer (A k : Set G) then F g else 0) := by
          refine Fintype.sum_equiv (Equiv.mulRight s⁻¹) _ _ fun t => ?_
          change _ = if t * s⁻¹ ∈ Subgroup.normalizer (A k : Set G) then F g else 0
          have : (t * g * t⁻¹ ∈ A k ∧ g ≠ 1) ↔
              t * s⁻¹ ∈ Subgroup.normalizer (A k : Set G) := by
            rw [← hst t]
            exact ⟨fun h => (hA k).ti _ hs hs1 _ h.1,
              fun h => ⟨(Subgroup.mem_normalizer_iff.mp h _).mp hs, hg⟩⟩
          by_cases h : t * g * t⁻¹ ∈ A k ∧ g ≠ 1
          · rw [if_pos h, if_pos (this.mp h)]
          · rw [if_neg h, if_neg fun h' => h (this.mpr h')]
        rw [h4, sum_sub (Subgroup.normalizer (A k : Set G)) _ (fun x hx => by simp [hx])]
        simp [Nat.card_eq_fintype_card]
      rw [h3, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    · intro j hj
      rw [Finset.sum_eq_zero, mul_zero]
      intro t _
      rw [if_neg]
      rintro ⟨h, -⟩
      rw [← hst t] at h
      exact hj (hjk k j _ _ hs hs1 h).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  congr 1
  have h3 : ∑ g ∈ Finset.univ.erase (1 : G), F g = ∑ g : G,
      ∑ k, (Nat.card (Subgroup.normalizer (A k : Set G)) : ℂ)⁻¹ *
      ∑ t : G, (if t * g * t⁻¹ ∈ A k ∧ g ≠ 1 then F g else 0) := by
    rw [← Finset.add_sum_erase _ (fun g : G => ∑ k, _) (Finset.mem_univ (1 : G))]
    rw [Finset.sum_congr rfl fun g hg => (h2 g (Finset.ne_of_mem_erase hg)).symm]
    simp
  rw [h3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, h1]
  ring

end Ind
/-! ### Linear characters of a finite group -/

theorem ab_finite (B : Type*) [Group B] [Finite B] : Finite (B →* ℂˣ) :=
  have := dual_finite (B := Abelianization B) mul_comm
  Finite.of_equiv _ (Abelianization.lift (G := B) (A := ℂˣ)).symm

theorem ab_card (B : Type*) [Group B] [Finite B] :
    Nat.card (B →* ℂˣ) = Nat.card (Abelianization B) := by
  rw [← dual_card (B := Abelianization B) mul_comm]
  exact Nat.card_congr (Abelianization.lift (G := B) (A := ℂˣ))

theorem unit_conj {B : Type*} [Group B] [Finite B] (l : B →* ℂˣ) (x : B) :
    ((l x⁻¹ : ℂˣ) : ℂ) = (starRingEnd ℂ) ((l x : ℂˣ) : ℂ) := by
  have h1 : ((l x : ℂˣ) : ℂ) ^ Nat.card B = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  have h2 : ‖((l x : ℂˣ) : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 Nat.card_pos.ne'
  rw [map_inv, Units.val_inv_eq_inv_val]
  exact (Complex.inv_eq_conj h2)

/-- The values of a function outside the kernels of the linear characters, by the projection to the
span of these characters. -/
theorem proj_ineq {B : Type*} [Group B] [Fintype B] [Fintype (B →* ℂˣ)] (f : B → ℂ)
    (hf : ∀ x, f x⁻¹ = (starRingEnd ℂ) (f x)) (m : (B →* ℂˣ) → ℕ)
    (hm : ∀ l, ∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card B * m l) :
    ‖f 1‖ ^ 2 + Nat.card B * (∑ l, (m l : ℝ) ^ 2 -
      (∑ l, (m l : ℝ)) ^ 2 / Fintype.card (B →* ℂˣ)) ≤ ∑ x, ‖f x‖ ^ 2 := by
  classical
  have ha : (Fintype.card (B →* ℂˣ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set a : ℝ := (Fintype.card (B →* ℂˣ) : ℝ) with hadef
  set s : ℝ := ∑ l, (m l : ℝ) with hs
  let c : (B →* ℂˣ) → ℝ := fun l => m l - s / a
  have hc0 : ∑ l, c l = 0 := by
    simp only [c]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hs, ← hadef]
    field_simp
    ring
  let q : B → ℂ := fun x => ∑ l : B →* ℂˣ, (c l : ℂ) * ((l x : ℂˣ) : ℂ)
  have hq1 : q 1 = 0 := by
    simp only [q, map_one, Units.val_one, mul_one]
    exact_mod_cast hc0
  have hqc : ∀ x, q x⁻¹ = (starRingEnd ℂ) (q x) := by
    intro x
    simp only [q, map_sum, map_mul, Complex.conj_ofReal, unit_conj]
  set Q : ℝ := Nat.card B * (∑ l, (m l : ℝ) ^ 2 - s ^ 2 / a) with hQ
  have hcm : ∑ l, c l * m l = ∑ l, (m l : ℝ) ^ 2 - s ^ 2 / a := by
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← hs]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => (pow_two _).symm
    · ring
  have hcc : ∑ l, c l * c l = ∑ l, (m l : ℝ) ^ 2 - s ^ 2 / a := by
    rw [← hcm]
    have : ∀ l, c l * c l = c l * m l - c l * (s / a) := fun l => by
      simp only [c]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc0, zero_mul, sub_zero]
  have e1 : ∑ x, f x * q x⁻¹ = (Q : ℂ) := by
    simp only [q, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l : B →* ℂˣ, ∑ x, f x * ((c l : ℂ) * ((l x⁻¹ : ℂˣ) : ℂ)) =
        Nat.card B * ((c l * m l : ℝ) : ℂ) := by
      intro l
      have h := hm l
      calc _ = (c l : ℂ) * ∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by rw [h]; push_cast; ring
    simp_rw [this]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hcm, hQ]
    push_cast; ring
  have e2 : ∑ x, q x * q x⁻¹ = (Q : ℂ) := by
    have h0 : ∀ l, ∑ x, q x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card B * c l := by
      intro l
      simp only [q, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, orth1]
      simp [mul_comm]
    have : ∀ x, q x * q x⁻¹ = ∑ l : B →* ℂˣ, (c l : ℂ) * (q x * ((l x⁻¹ : ℂˣ) : ℂ)) := by
      intro x
      conv_lhs => rw [show q x⁻¹ = ∑ l : B →* ℂˣ, (c l : ℂ) * ((l x⁻¹ : ℂˣ) : ℂ) from rfl]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h0]
    have h3 : ∀ l, (c l : ℂ) * (Nat.card B * c l) = Nat.card B * ((c l * c l : ℝ) : ℂ) := by
      intro l; push_cast; ring
    simp_rw [h3]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hcc, hQ]
    push_cast; ring
  have e3 : ∑ x, q x * f x⁻¹ = (Q : ℂ) := by rw [← e1, sum_inv]
  have hsq : ∀ g : B → ℂ, (∀ x, g x⁻¹ = (starRingEnd ℂ) (g x)) →
      ∑ x, g x * g x⁻¹ = ((∑ x, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    intro g hg
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e4 : ∑ x, ‖f x - q x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 - Q := by
    have h1 := hsq (fun x => f x - q x) (fun x => by simp only [hf, hqc, map_sub])
    have h2 := hsq f hf
    apply Complex.ofReal_injective
    rw [← h1, Complex.ofReal_sub, ← h2]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [e1, e2, e3]
    ring
  have e5 : ‖f 1 - q 1‖ ^ 2 ≤ ∑ x, ‖f x - q x‖ ^ 2 :=
    Finset.single_le_sum (f := fun x => ‖f x - q x‖ ^ 2) (fun x _ => by positivity)
      (Finset.mem_univ 1)
  rw [hq1, sub_zero, e4] at e5
  linarith

theorem four_inv {B : Type*} [Group B] [Fintype B] [Fintype (B →* ℂˣ)]
    (hc : ∀ x y : B, x * y = y * x) (f : B → ℂ) (m : (B →* ℂˣ) → ℕ)
    (hm : ∀ l, ∑ x, f x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card B * m l) (x : B) :
    f x = ∑ l : B →* ℂˣ, (m l : ℂ) * ((l x : ℂˣ) : ℂ) := by
  classical
  have h0 : (Nat.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ h0
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, ← hm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ y, ∑ l : B →* ℂˣ, f y * ((l y⁻¹ : ℂˣ) : ℂ) * ((l x : ℂˣ) : ℂ) =
      if y = x then Nat.card B * f x else 0 := by
    intro y
    have e3 : ∀ l : B →* ℂˣ, f y * ((l y⁻¹ : ℂˣ) : ℂ) * ((l x : ℂˣ) : ℂ) =
        f y * ((l (y⁻¹ * x) : ℂˣ) : ℂ) := by
      intro l; rw [map_mul, Units.val_mul]; ring
    simp_rw [e3]
    rw [← Finset.mul_sum, orth2 hc]
    simp only [inv_mul_eq_one]
    split_ifs with h
    · rw [h]; ring
    · ring
  simp_rw [e]
  simp

/-- A nilpotent group whose largest commutative quotient has prime order is commutative. -/
theorem comm_of_ab {B : Type*} [Group B] [Finite B] (hB : Group.IsNilpotent B) {p : ℕ}
    (hp : p.Prime) (h : Nat.card (Abelianization B) = p) : ∀ x y : B, x * y = y * x := by
  have : Fact p.Prime := ⟨hp⟩
  have hcy : IsCyclic (Abelianization B) := isCyclic_of_prime_card h
  obtain ⟨g', hg'⟩ := hcy.exists_generator
  obtain ⟨g, rfl⟩ : ∃ g, Abelianization.of g = g' := QuotientGroup.mk_surjective g'
  suffices htop : Subgroup.zpowers g = ⊤ by
    intro x y
    obtain ⟨i, rfl⟩ := htop ▸ Subgroup.mem_top x
    obtain ⟨j, rfl⟩ := htop ▸ Subgroup.mem_top y
    exact (Commute.refl g).zpow_zpow i j
  by_contra hne
  obtain ⟨M, hM, hgM⟩ := (eq_top_or_exists_le_coatom (Subgroup.zpowers g)).resolve_left hne
  have hMn : M.Normal := ((Group.isNilpotent_of_finite_tfae (G := B)).out 0 2 rfl rfl).mp hB M hM
  have hnt : Nontrivial (B ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial (B ⧸ M)
  have hcM : commutator B ≤ M := by
    let K := (commutator (B ⧸ M)).comap (QuotientGroup.mk' M)
    have hK : K ≠ ⊤ := by
      intro h
      apply hlt.ne
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y
      exact (h ▸ Subgroup.mem_top x : x ∈ K)
    have hMK : M ≤ K := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact Subgroup.one_mem _
    have hKM : K = M := by
      by_contra h
      exact hK (hM.2 _ (lt_of_le_of_ne hMK (Ne.symm h)))
    rw [← hKM]
    have h1 := Abelianization.commutator_subset_ker
      ((Abelianization.of (G := B ⧸ M)).comp (QuotientGroup.mk' M))
    intro x hx
    have h2 := MonoidHom.mem_ker.mp (h1 hx)
    rw [Subgroup.mem_comap, ← Abelianization.ker_of]
    exact h2
  apply hM.1
  rw [eq_top_iff]
  intro x _
  obtain ⟨n, hn⟩ := hg' (Abelianization.of x)
  have h1 : (g ^ n)⁻¹ * x ∈ commutator B := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, inv_mul_eq_one]
    exact hn
  have h2 := M.mul_mem (M.zpow_mem (hgM (Subgroup.mem_zpowers g)) n) (hcM h1)
  rwa [mul_inv_cancel_left] at h2

/-! ### Complex conjugation of the irreducible characters -/

section Conj

variable {G : Type} [Group G] [Fintype G] {I : Type} [Fintype I] [DecidableEq I]
  (χ : I → G → ℂ)

theorem char_vals (hint : ∀ (A : Subgroup G) [Fintype A] (l : A →* ℂˣ) i, ∃ m : ℕ,
      ∑ x : A, χ i x * ((l x⁻¹ : ℂˣ) : ℂ) = Nat.card A * m) (i : I) (g : G) :
    χ i g⁻¹ = (starRingEnd ℂ) (χ i g) ∧ IsIntegral ℤ (χ i g) := by
  classical
  let A := Subgroup.zpowers g
  let _ : Fintype A := Fintype.ofFinite _
  have := ab_finite A
  let _ : Fintype (A →* ℂˣ) := Fintype.ofFinite _
  choose m hm using fun l => hint A l i
  have hc : ∀ x y : A, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact Subtype.ext ((Commute.refl g).zpow_zpow a b)
  have h := four_inv hc (fun x : A => χ i x) m hm
  have h1 := h ⟨g, Subgroup.mem_zpowers g⟩
  have h2 := h ⟨g, Subgroup.mem_zpowers g⟩⁻¹
  simp only [Subgroup.coe_inv] at h1 h2
  constructor
  · rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, unit_conj, map_natCast]
  · rw [h1]
    refine IsIntegral.sum _ fun l _ => IsIntegral.mul ?_ ?_
    · exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (m l : ℤ))
    · exact IsIntegral.of_pow (n := Nat.card A) Nat.card_pos (by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
        exact isIntegral_one)

theorem conj_exists
    (hcl : ∀ i g h, χ i (h * g * h⁻¹) = χ i g)
    (hnm : ∀ i, ∑ g, χ i g * χ i g⁻¹ = (Nat.card G : ℂ))
    (hexp : ∀ f : G → ℂ, (∀ g h, f (h * g * h⁻¹) = f g) → ∀ g, f g =
        ∑ i, ((Nat.card G : ℂ)⁻¹ * ∑ x, f x * χ i x⁻¹) * χ i g)
    (hdual : ∀ i j, ∃ c : ℕ, ∑ x, χ i x⁻¹ * χ j x⁻¹ = Nat.card G * c) (i : I) :
    ∃ j, ∀ g, χ j g = χ i g⁻¹ := by
  have hG0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  choose c hc using hdual i
  have h1 : ∀ g, χ i g⁻¹ = ∑ j, (c j : ℂ) * χ j g := by
    intro g
    rw [hexp (fun g => χ i g⁻¹) (fun g h => by
      have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
      simp only [this, hcl]) g]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc, inv_mul_cancel_left₀ hG0]
  have h2 : ∑ j, c j ^ 2 = 1 := by
    have e1 : (Nat.card G : ℂ) = Nat.card G * ∑ j, (c j : ℂ) ^ 2 := by
      conv_lhs => rw [← hnm i, sum_inv]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e2 : ∑ x, χ i x * ((c j : ℂ) * χ j x) = c j * ∑ x, χ i x⁻¹ * χ j x⁻¹ := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
        simp; ring
      rw [e2, hc]; ring
    have e3 : (Nat.card G : ℂ) * ((∑ j, c j ^ 2 : ℕ) : ℂ) = Nat.card G * 1 := by
      push_cast; rw [mul_one]; exact e1.symm
    exact_mod_cast mul_left_cancel₀ hG0 e3
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h2
  have h3 : 1 ≤ c j ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hj)
  have h4 : ∑ x ∈ Finset.univ.erase j, c x ^ 2 = 0 := by omega
  have h5 : c j = 1 := by
    have : c j ^ 2 = 1 := by omega
    exact (Nat.pow_eq_one.mp this).resolve_right (by decide)
  refine ⟨j, fun g => ?_⟩
  rw [h1, Fintype.sum_eq_single j, h5]
  · simp
  · intro x hx
    have := (Finset.sum_eq_zero_iff.mp h4) x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
    rw [pow_eq_zero_iff (by decide)] at this
    rw [this]; simp

/-- In a group of odd order only the principal character is real. -/
theorem real_char (hodd : Odd (Nat.card G))
    (hint : ∀ g i, IsIntegral ℤ (χ i g)) (i0 : I) (hi0 : ∀ g, χ i0 g = 1)
    (hnm : ∀ i, ∑ g, χ i g * χ i g⁻¹ = (Nat.card G : ℂ))
    (hor : ∀ i j, i ≠ j → ∑ g, χ i g * χ j g⁻¹ = 0) (i : I) (h : ∀ g, χ i g⁻¹ = χ i g) :
    i = i0 := by
  classical
  by_contra hne
  let R := integralClosure ℤ ℂ
  let a : G → R := fun g => ⟨χ i g, hint g i⟩
  have hainv : ∀ g, a g⁻¹ = a g := fun g => Subtype.ext (h g)
  let φ := Ideal.Quotient.mk (Ideal.span {(2 : R)})
  have h2 : φ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self 2)
  have hinv : ∀ g : G, g ≠ 1 → g⁻¹ ≠ g := by
    intro g hg h'
    have h3 : g ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← h']; exact inv_mul_cancel g
    have h4 := orderOf_dvd_of_pow_eq_one h3
    have h5 : Odd (orderOf g) := hodd.of_dvd_nat (orderOf_dvd_natCard g)
    rcases (Nat.dvd_prime Nat.prime_two).mp h4 with h6 | h6
    · exact hg (orderOf_eq_one_iff.mp h6)
    · rw [h6] at h5; exact absurd h5 (by decide)
  have key : ∀ b : G → R, (∀ g, b g⁻¹ = b g) → φ (∑ g, b g) = φ (b 1) := by
    intro b hb
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), map_add, map_sum]
    rw [Finset.sum_involution (fun g _ => g⁻¹), add_zero]
    · intro g _
      rw [hb, ← two_mul, ← map_ofNat φ 2]
      change φ 2 * _ = 0
      rw [h2, zero_mul]
    · intro g hg _
      exact hinv g (Finset.ne_of_mem_erase hg)
    · intro g hg
      exact Finset.mem_erase.mpr ⟨inv_ne_one.mpr (Finset.ne_of_mem_erase hg), Finset.mem_univ _⟩
    · intro g _
      exact inv_inv g
  have e1 : ∑ g, a g = 0 := by
    apply Subtype.ext
    have h3 := hor i i0 hne
    simp only [hi0, mul_one] at h3
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h3
  have e2 : ∑ g, a g * a g = (Nat.card G : R) := by
    apply Subtype.ext
    have h3 := hnm i
    simp only [h] at h3
    rw [AddSubmonoidClass.coe_finsetSum]
    simpa using h3
  have e3 := key a hainv
  rw [e1, map_zero] at e3
  have e4 := key (fun g => a g * a g) (fun g => by rw [hainv])
  rw [e2, map_mul, ← e3, mul_zero] at e4
  obtain ⟨r, hr⟩ := hodd
  rw [hr] at e4
  push_cast at e4
  rw [map_add, map_mul, h2, zero_mul, zero_add, map_one] at e4
  have e5 : (1 : R) ∈ Ideal.span {(2 : R)} := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_one]; exact e4)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp e5
  have h7 : (z : ℂ) = algebraMap ℚ ℂ (1 / 2) := by
    have h8 : (1 : ℂ) = 2 * z := congrArg Subtype.val hz
    have h9 : algebraMap ℚ ℂ (1 / 2) = 1 / 2 := by simp
    rw [h9, h8]; ring
  have h9 : IsIntegral ℤ (1 / 2 : ℚ) := by
    have h10 : IsIntegral ℤ (z : ℂ) := z.2
    rw [h7] at h10
    exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp h10
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp h9
  have h11 : (2 * w : ℚ) = 1 := by
    have : (w : ℚ) = 1 / 2 := by simpa using hw
    rw [this]; norm_num
  have : (2 * w : ℤ) = 1 := by exact_mod_cast h11
  omega

end Conj


/-! ### Combinatorics of the multiplicities -/

/-- An integer vector of norm `2` and weighted degree `0` is a difference of two unit vectors. -/
theorem two_norm {I : Type*} [Fintype I] [DecidableEq I] (v d : I → ℤ) (hd : ∀ i, 0 < d i)
    (h2 : ∑ i, v i * v i = 2) (h0 : ∑ i, v i * d i = 0) :
    ∃ x y, x ≠ y ∧ ∀ i, v i = (if i = x then 1 else 0) - (if i = y then 1 else 0) := by
  have key : ∀ w : I → ℤ, ∑ i, w i * w i = 2 → ∑ i, w i * d i = 0 → ∃ x, 0 < w x := by
    intro w hw2 hw0
    by_contra h
    push Not at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos
      (fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (hd i).le)).mp hw0
    have h3 : ∀ i, w i = 0 := fun i =>
      (mul_eq_zero.mp (h1 i (Finset.mem_univ i))).resolve_right (hd i).ne'
    simp [h3] at hw2
  obtain ⟨x, hx⟩ := key v h2 h0
  obtain ⟨y, hy⟩ := key (fun i => - v i) (by simpa using h2) (by simpa using h0)
  have hxy : x ≠ y := by rintro rfl; omega
  have hle : ∀ s : Finset I, ∑ i ∈ s, v i * v i ≤ 2 := fun s => h2 ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => mul_self_nonneg (v i))
  have h3 := hle {x, y}
  rw [Finset.sum_pair hxy] at h3
  have hx1 : v x = 1 := by nlinarith
  have hy1 : v y = -1 := by nlinarith
  refine ⟨x, y, hxy, fun i => ?_⟩
  by_cases hix : i = x
  · subst hix; simp [hxy, hx1]
  · by_cases hiy : i = y
    · subst hiy; simp [hix, hy1]
    · have h4 := hle {i, x, y}
      rw [Finset.sum_insert (by simp [hix, hiy]), Finset.sum_pair hxy, hx1, hy1] at h4
      have : v i = 0 := by nlinarith [mul_self_nonneg (v i)]
      simp [hix, hiy, this]

theorem unit_prod {I : Type*} [Fintype I] [DecidableEq I] (x y z w : I) :
    ∑ i, (((if i = x then 1 else 0) - (if i = y then 1 else 0) : ℤ) *
      ((if i = z then 1 else 0) - (if i = w then 1 else 0))) =
    (if x = z then 1 else 0) - (if x = w then 1 else 0) - (if y = z then 1 else 0) +
      (if y = w then 1 else 0) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Vectors with pairwise differences of norm `2` form a star. -/
theorem star {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    (v : T → I → ℤ) (d : I → ℤ) (hd : ∀ i, 0 < d i) (hT : 2 ≤ Fintype.card T)
    (h2 : ∀ s t, s ≠ t → ∑ i, (v s i - v t i) * (v s i - v t i) = 2)
    (h1 : ∀ r s t, r ≠ s → r ≠ t → s ≠ t → ∑ i, (v r i - v s i) * (v r i - v t i) = 1)
    (h0 : ∀ s t, ∑ i, (v s i - v t i) * d i = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ X : T → I, Function.Injective X ∧ ∃ n : I → ℤ,
      ∀ t i, v t i = n i + ε * (if i = X t then 1 else 0) := by
  obtain ⟨t0, t1, h01⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card T)
  have hex : ∀ t, ∃ p : I × I, t ≠ t0 → p.1 ≠ p.2 ∧
      ∀ i, v t0 i - v t i = (if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0) := by
    intro t
    by_cases ht : t = t0
    · obtain ⟨x, y, -, -⟩ := two_norm _ d hd (h2 t0 t1 h01) (h0 t0 t1)
      exact ⟨(x, y), fun h => absurd ht h⟩
    · obtain ⟨x, y, hxy, h⟩ := two_norm _ d hd (h2 t0 t (Ne.symm ht)) (h0 t0 t)
      exact ⟨(x, y), fun _ => ⟨hxy, h⟩⟩
  choose p hp using hex
  have hpair : ∀ s t, s ≠ t0 → t ≠ t0 → s ≠ t →
      ((p s).1 = (p t).1 ∧ (p s).2 ≠ (p t).2) ∨ ((p s).1 ≠ (p t).1 ∧ (p s).2 = (p t).2) := by
    intro s t hs ht hst
    have h := h1 t0 s t (Ne.symm hs) (Ne.symm ht) hst
    simp only [(hp s hs).2, (hp t ht).2] at h
    rw [unit_prod] at h
    have e1 := (hp s hs).1
    have e2 := (hp t ht).1
    by_cases c1 : (p s).1 = (p t).1
    · refine Or.inl ⟨c1, fun c2 => ?_⟩
      have c3 : (p s).1 ≠ (p t).2 := fun h => e2 (c1 ▸ h)
      have c4 : (p s).2 ≠ (p t).1 := fun h => e1 (c1.trans h.symm)
      rw [if_pos c1, if_pos c2, if_neg c3, if_neg c4] at h
      omega
    · refine Or.inr ⟨c1, ?_⟩
      by_contra c2
      rw [if_neg c1, if_neg c2] at h
      split_ifs at h <;> omega
  by_cases hA : ∀ t, t ≠ t0 → (p t).1 = (p t1).1
  · refine ⟨1, Or.inl rfl, fun t => if t = t0 then (p t1).1 else (p t).2, ?_,
      fun i => v t0 i - (if i = (p t1).1 then 1 else 0), ?_⟩
    · intro s t hst
      simp only at hst
      by_contra hne
      split_ifs at hst with a b b
      · exact hne (a.trans b.symm)
      · exact (hp t b).1 ((hA t b).trans hst)
      · exact (hp s a).1 ((hA s a).trans hst.symm)
      · rcases hpair s t a b hne with h | h
        · exact h.2 hst
        · exact h.1 ((hA s a).trans (hA t b).symm)
    · intro t i
      by_cases ht : t = t0
      · subst ht; simp
      · have := (hp t ht).2 i
        rw [hA t ht] at this
        simp only [ht, if_false]
        linarith
  · push Not at hA
    obtain ⟨s, hs, hsx⟩ := hA
    have hst1 : s ≠ t1 := fun h => hsx (by rw [h])
    have hs1 : (p s).2 = (p t1).2 := by
      rcases hpair s t1 hs h01.symm hst1 with h | h
      · exact absurd h.1 hsx
      · exact h.2
    have hB : ∀ t, t ≠ t0 → (p t).2 = (p t1).2 := by
      intro t ht
      by_cases c1 : t = t1
      · rw [c1]
      by_cases c2 : t = s
      · rw [c2, hs1]
      rcases hpair t t1 ht h01.symm c1 with h | h
      · rcases hpair t s ht hs c2 with h' | h'
        · exact absurd (h'.1.symm.trans h.1) hsx
        · exact h'.2.trans hs1
      · exact h.2
    refine ⟨-1, Or.inr rfl, fun t => if t = t0 then (p t1).2 else (p t).1, ?_,
      fun i => v t0 i + (if i = (p t1).2 then 1 else 0), ?_⟩
    · intro s t hst
      simp only at hst
      by_contra hne
      split_ifs at hst with a b b
      · exact hne (a.trans b.symm)
      · exact (hp t b).1 (hst.symm.trans (hB t b).symm)
      · exact (hp s a).1 (hst.trans (hB s a).symm)
      · rcases hpair s t a b hne with h | h
        · exact h.2 ((hB s a).trans (hB t b).symm)
        · exact h.1 hst
    · intro t i
      by_cases ht : t = t0
      · subst ht
        by_cases hi : i = (p t1).2 <;> simp [hi]
      · have := (hp t ht).2 i
        rw [hB t ht] at this
        simp only [ht, if_false]
        linarith

/-- The final numerical estimate. -/
theorem numeric {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] (s e a : K → ℕ) (N : ℕ)
    (u : K → ℝ) (C : K → K → ℤ) (hs2 : ∀ k, 2 ≤ s k) (hse : ∀ k, Even (s k))
    (heo : ∀ k, Odd (e k)) (he3 : ∀ k, 3 ≤ e k) (ha : ∀ k, a k = s k * e k + 1)
    (hane : ∀ j k, j ≠ k → a j ≠ a k) (haN : ∀ k, 3 * (a k * e k) ≤ N)
    (hpar : ∀ j k, j ≠ k → C j k ≠ 0 ∨ C k j ≠ 0)
    (hcol : ∀ k, ∑ j ∈ Finset.univ.erase k, (s j : ℝ) * (C j k : ℝ) ^ 2 ≤ e k - 1)
    (hrow : ∀ k, ∑ j ∈ Finset.univ.erase k, (C k j : ℝ) ^ 2 * (s j / a j) < e k / a k)
    (hu : ∀ k, u k ≤ 1 / e k) (hu7 : ∀ k, a k = 7 → e k = 3 → u k ≤ 2 / 7)
    (hcls : (1 : ℝ) = 1 / N + ∑ k, u k) : False := by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  have hsq : ∀ z : ℤ, z ≠ 0 → (1 : ℝ) ≤ (z : ℝ) ^ 2 := fun z hz => by
    have : 1 ≤ z ^ 2 := by have := sq_nonneg z; have := pow_ne_zero 2 hz; omega
    exact_mod_cast this
  have hapos : ∀ j, (0 : ℝ) < a j := fun j => by rw [ha]; positivity
  have he3r : ∀ j, (3 : ℝ) ≤ e j := fun j => by exact_mod_cast he3 j
  have hs2r : ∀ j, (2 : ℝ) ≤ s j := fun j => by exact_mod_cast hs2 j
  have hE := he3r k
  have hS := hs2r k
  have har : ∀ j, (a j : ℝ) = s j * e j + 1 := fun j => by rw [ha]; push_cast; ring
  have hak := har k
  have hNk : 3 * ((a k : ℝ) * e k) ≤ N := by exact_mod_cast haN k
  -- bounds `B` and `w` for the ratios
  have main : ∀ B w : ℝ, 0 ≤ B → 0 < w → (∀ j, j ≠ k → 1 / (e j : ℝ) ≤ s j * B) →
      (∀ j, j ≠ k → 1 / (e j : ℝ) ≤ w * (s j / a j)) →
      1 < 1 / (N : ℝ) + u k + w * (e k / a k) + (e k - 1) * B := by
    intro B w hB0 hw0 hB hw
    have h1 : ∑ j ∈ Finset.univ.erase k, u j ≤
        w * ∑ j ∈ Finset.univ.erase k, (C k j : ℝ) ^ 2 * (s j / a j) +
        (∑ j ∈ Finset.univ.erase k, (s j : ℝ) * (C j k : ℝ) ^ 2) * B := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => (hu j).trans ?_
      have hjk := Finset.ne_of_mem_erase hj
      have hr : (0 : ℝ) ≤ w * (s j / a j) := by positivity
      have hb : (0 : ℝ) ≤ s j * B := by positivity
      rcases hpar j k hjk with h | h
      · have h2 := hsq _ h
        have h3 := hB j hjk
        have h4 : (0 : ℝ) ≤ w * ((C k j : ℝ) ^ 2 * (s j / a j)) := by positivity
        nlinarith
      · have h2 := hsq _ h
        have h3 := hw j hjk
        have h4 : (0 : ℝ) ≤ s j * (C j k : ℝ) ^ 2 * B := by positivity
        nlinarith
    have h2 := hcls
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h2
    have h3 := mul_lt_mul_of_pos_left (hrow k) hw0
    have h4 := mul_le_mul_of_nonneg_right (hcol k) hB0
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by have := hapos k; positivity) hNk
  have hN1 : 1 / (N : ℝ) ≤ 1 / (3 * (a k * e k)) :=
    one_div_le_one_div_of_le (by have := hapos k; positivity) hNk
  -- the ratio, from a lower bound of `s j * e j`
  have hratio : ∀ j (c : ℝ), 0 < c → c ≤ s j * e j →
      1 / (e j : ℝ) ≤ (1 + 1 / c) * (s j / a j) := by
    intro j c hc h
    have h3 := he3r j
    have h2 := hs2r j
    have e1 : 1 / (e j : ℝ) = (1 + 1 / (s j * e j)) * (s j / a j) := by
      rw [har]; field_simp
    rw [e1]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := one_div_le_one_div_of_le hc h
    linarith
  rcases (hs2 k).eq_or_lt with h2 | h2
  · -- `s k = 2`
    have hcase : ∀ j, j ≠ k → 2 * ((e k : ℝ) + 2) ≤ s j * e j := by
      intro j hj
      have hej := hk j (Finset.mem_univ j)
      rcases (hs2 j).eq_or_lt with h | h
      · have hne : e j ≠ e k := fun h' => hane j k hj (by rw [ha, ha, h', ← h, ← h2])
        obtain ⟨x, hx⟩ := heo j
        obtain ⟨y, hy⟩ := heo k
        have : e k + 2 ≤ e j := by omega
        have : (e k : ℝ) + 2 ≤ e j := by exact_mod_cast this
        rw [← h]; push_cast; linarith
      · obtain ⟨x, hx⟩ := hse j
        have : 4 ≤ s j := by omega
        have h4 : (4 : ℝ) ≤ s j := by exact_mod_cast this
        have h5 : (e k : ℝ) ≤ e j := by exact_mod_cast hej
        nlinarith
    have hB : ∀ j, j ≠ k → 1 / (e j : ℝ) ≤ s j * (1 / (2 * (e k + 2))) := by
      intro j hj
      have h3 := he3r j
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith [hcase j hj]
    have h := main _ (1 + 1 / (2 * ((e k : ℝ) + 2))) (by positivity) (by positivity) hB
      (fun j hj => hratio j _ (by positivity) (hcase j hj))
    rw [← h2] at hak
    push_cast at hak
    by_cases he : e k = 3
    · have h7 := hu7 k (by rw [ha, ← h2, he]) he
      rw [he] at hak h hN1
      push_cast at hak h hN1
      rw [hak] at h hN1
      norm_num at h hN1
      linarith
    · have he5 : 5 ≤ e k := by
        obtain ⟨y, hy⟩ := heo k
        have := he3 k
        omega
      have hu1 := hu k
      have h6 : 1 / (3 * ((a k : ℝ) * e k)) + 1 / e k +
          (1 + 1 / (2 * ((e k : ℝ) + 2))) * (e k / a k) +
          (e k - 1) * (1 / (2 * (e k + 2))) ≤ 1 := by
        rw [hak]
        obtain ⟨t, ht⟩ : ∃ t : ℝ, (e k : ℝ) = t + 5 := ⟨e k - 5, by ring⟩
        have ht0 : 0 ≤ t := by
          have : (5 : ℝ) ≤ e k := by exact_mod_cast he5
          linarith
        rw [ht]
        have e1 : 1 - (1 / (3 * ((2 * (t + 5) + 1) * (t + 5))) + 1 / (t + 5) +
            (1 + 1 / (2 * (t + 5 + 2))) * ((t + 5) / (2 * (t + 5) + 1)) +
            (t + 5 - 1) * (1 / (2 * (t + 5 + 2)))) =
            (6 * (t + 5) * (t + 7) * (2 * t + 11) - 2 * (t + 7) - 6 * (t + 7) * (2 * t + 11) -
              3 * (t + 5) ^ 2 * (2 * t + 15) - 3 * (t + 4) * (t + 5) * (2 * t + 11)) /
            (6 * (t + 5) * (t + 7) * (2 * t + 11)) := by
          have h1 : t + 5 ≠ 0 := by positivity
          have h2 : t + 7 ≠ 0 := by positivity
          have h3 : 2 * t + 11 ≠ 0 := by positivity
          have h4 : t + 5 + 2 = t + 7 := by ring
          have h5 : 2 * (t + 5) + 1 = 2 * t + 11 := by ring
          rw [h4, h5]
          field_simp
          ring
        rw [← sub_nonneg, e1]
        apply div_nonneg _ (by positivity)
        ring_nf
        positivity
      linarith
  · have hs4 : 4 ≤ s k := by obtain ⟨x, hx⟩ := hse k; omega
    have h4 : (4 : ℝ) ≤ s k := by exact_mod_cast hs4
    have hB : ∀ j, j ≠ k → 1 / (e j : ℝ) ≤ s j * (1 / (2 * e k)) := by
      intro j hj
      have hej : (e k : ℝ) ≤ e j := by exact_mod_cast hk j (Finset.mem_univ j)
      have h5 := hs2r j
      have h6 := he3r j
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h := main _ (1 + 1 / 6) (by positivity) (by positivity) hB
      (fun j _ => hratio j 6 (by norm_num) (by nlinarith [hs2r j, he3r j]))
    have e1 : (e k : ℝ) / a k ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (hapos k) (by norm_num), hak]; nlinarith
    have e2 := hu k
    have e3 : 1 / (3 * ((a k : ℝ) * e k)) ≤ 1 / 117 := by
      apply one_div_le_one_div_of_le (by norm_num)
      rw [hak]; nlinarith
    have e4 : 1 / (e k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hE
    have e5 : ((e k : ℝ) - 1) * (1 / (2 * e k)) = 1 / 2 - 1 / 2 * (1 / e k) := by
      field_simp
    linarith


theorem comb {K I : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype I] [DecidableEq I]
    (T : K → Type) [∀ k, Fintype (T k)] [∀ k, DecidableEq (T k)] (e a : K → ℕ) (N : ℕ)
    (u : K → ℝ) (d : I → ℤ) (i0 : I) (m1 : K → I → ℤ) (m : ∀ k, T k → I → ℤ)
    (hs2 : ∀ k, 2 ≤ Fintype.card (T k)) (hse : ∀ k, Even (Fintype.card (T k)))
    (heo : ∀ k, Odd (e k)) (he3 : ∀ k, 3 ≤ e k)
    (ha : ∀ k, a k = Fintype.card (T k) * e k + 1) (hane : ∀ j k, j ≠ k → a j ≠ a k)
    (haN : ∀ k, 3 * (a k * e k) ≤ N) (hd : ∀ i, 0 < d i)
    (h1 : ∀ k s t, s ≠ t → ∑ i, (m k s i - m k t i) * (m k s i - m k t i) = 2)
    (h1' : ∀ k r s t, r ≠ s → r ≠ t → s ≠ t →
      ∑ i, (m k r i - m k s i) * (m k r i - m k t i) = 1)
    (h2 : ∀ k t, ∑ i, (m1 k i - m k t i) * (m1 k i - m k t i) = e k + 1)
    (h3 : ∀ k s t, s ≠ t → ∑ i, (m1 k i - m k t i) * (m k s i - m k t i) = 1)
    (h4 : ∀ j k, j ≠ k → ∀ s t s' t', ∑ i, (m j s i - m j t i) * (m k s' i - m k t' i) = 0)
    (h5 : ∀ j k, j ≠ k → ∀ t s' t', ∑ i, (m1 j i - m j t i) * (m k s' i - m k t' i) = 0)
    (h6 : ∀ j k, j ≠ k → ∀ t t', ∑ i, (m1 j i - m j t i) * (m1 k i - m k t' i) = 0)
    (hdeg : ∀ k s t, ∑ i, (m k s i - m k t i) * d i = 0)
    (h01 : ∀ k, m1 k i0 = 1) (h0 : ∀ k t, m k t i0 = 0)
    (σ : I → I) (hσ1 : ∀ i, σ (σ i) = i) (hσ2 : ∀ i, σ i = i → i = i0)
    (τ : ∀ k, T k → T k) (hτ : ∀ k, Function.Injective (τ k))
    (hσm : ∀ k t i, m k t (σ i) = m k (τ k t) i) (hσm1 : ∀ k i, m1 k (σ i) = m1 k i)
    (hσ0 : σ i0 = i0)
    (hnorm : ∀ i, (d i : ℝ) ^ 2 + ∑ k, (N : ℝ) / (a k * e k) *
      (a k * ((m1 k i : ℝ) ^ 2 + e k * ∑ t, (m k t i : ℝ) ^ 2) -
        ((m1 k i : ℝ) + e k * ∑ t, (m k t i : ℝ)) ^ 2) ≤ N)
    (hu : ∀ k, u k ≤ 1 / e k) (hu7 : ∀ k, a k = 7 → e k = 3 → u k ≤ 2 / 7)
    (hcls : (1 : ℝ) = 1 / N + ∑ k, u k) : False := by
  choose ε hε X hXinj n hmn using fun k =>
    star (m k) d hd (hs2 k) (h1 k) (h1' k) (hdeg k)
  have hεε : ∀ k, ε k * ε k = 1 := fun k => by rcases hε k with h | h <;> rw [h] <;> rfl
  have hε0 : ∀ k, ε k ≠ 0 := fun k => by rcases hε k with h | h <;> rw [h] <;> decide
  have hother : ∀ k (t : T k), ∃ s, s ≠ t := fun k t => by
    have : Nontrivial (T k) := Fintype.one_lt_card_iff_nontrivial.mp (hs2 k)
    exact exists_ne t
  -- `i0` is not exceptional
  have hX0 : ∀ k t, X k t ≠ i0 := by
    intro k t h
    obtain ⟨s, hs⟩ := hother k t
    have e1 := hmn k t i0
    have e2 := hmn k s i0
    rw [h0, if_pos h.symm] at e1
    rw [h0, if_neg (fun h' => hs (hXinj k (h'.symm.trans h.symm)))] at e2
    have := hε0 k
    simp at e1 e2
    omega
  have hn0 : ∀ k, n k i0 = 0 := fun k => by
    have : Nonempty (T k) := Fintype.card_pos_iff.mp (by have := hs2 k; omega)
    obtain ⟨t⟩ := this
    have e1 := hmn k t i0
    rw [h0, if_neg (fun h => hX0 k t h.symm)] at e1
    simpa using e1.symm
  -- different families are disjoint
  have hdisj : ∀ j k, j ≠ k → ∀ s t, X j s ≠ X k t := by
    intro j k hjk s t h
    obtain ⟨s', hs⟩ := hother j s
    obtain ⟨t', ht⟩ := hother k t
    have e1 := h4 j k hjk s s' t t'
    have e2 : ∀ i, (m j s i - m j s' i) * (m k t i - m k t' i) = ε j * ε k *
        (((if i = X j s then 1 else 0) - (if i = X j s' then 1 else 0)) *
        ((if i = X k t then 1 else 0) - (if i = X k t' then 1 else 0))) := by
      intro i; rw [hmn j s, hmn j s', hmn k t, hmn k t']; ring
    simp_rw [e2] at e1
    rw [← Finset.mul_sum, unit_prod, if_pos h, if_neg (fun h' => ht (hXinj k (h'.symm.trans h))),
      if_neg (fun h' => hs (hXinj j (h'.trans h.symm)))] at e1
    have := mul_ne_zero (hε0 j) (hε0 k)
    rcases mul_eq_zero.mp e1 with h' | h'
    · exact this h'
    · split_ifs at h' <;> omega
  -- all indices
  let E : Option (Σ k, T k) → I := fun o => o.elim i0 fun p => X p.1 p.2
  have hEinj : Function.Injective E := by
    rintro (_ | ⟨j, s⟩) (_ | ⟨k, t⟩) h
    · rfl
    · exact absurd h.symm (hX0 k t)
    · exact absurd h (hX0 j s)
    · by_cases hjk : j = k
      · subst hjk
        have : s = t := hXinj j h
        rw [this]
      · exact absurd h (hdisj j k hjk s t)
  have hsum : ∀ f : I → ℤ, (∀ i, 0 ≤ f i) → f i0 + ∑ k, ∑ t, f (X k t) ≤ ∑ i, f i := by
    intro f hf
    have h1 : f i0 + ∑ k, ∑ t, f (X k t) = ∑ o, f (E o) := by
      rw [Fintype.sum_option, Fintype.sum_sigma]
      rfl
    rw [h1, ← Finset.sum_image (f := f) (g := E) hEinj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf i
  -- the constants
  let b : K → I → ℤ := fun k i => m1 k i - n k i
  have hb : ∀ k t i, m1 k i - m k t i = b k i - ε k * (if i = X k t then 1 else 0) := by
    intro k t i; rw [hmn k t]; simp only [b]; ring
  have hconst : ∀ j k s t, b k (X j s) = b k (X j t) := by
    intro j k s t
    by_cases hst : s = t
    · rw [hst]
    have e2 : ∀ (r : T k) (f : I → ℤ), ∑ i, (b k i - ε k * (if i = X k r then 1 else 0)) * f i =
        ∑ i, b k i * f i - ε k * f (X k r) := by
      intro r f
      simp only [sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e3 : ∑ i, b k i * (m j s i - m j t i) = ε j * (b k (X j s) - b k (X j t)) := by
      have : ∀ i, b k i * (m j s i - m j t i) =
          ε j * ((if i = X j s then b k i else 0) - (if i = X j t then b k i else 0)) := by
        intro i; rw [hmn j s, hmn j t]; split_ifs <;> ring
      simp_rw [this]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
    by_cases hjk : j = k
    · subst hjk
      have e1 := h3 j s t hst
      simp_rw [hb] at e1
      rw [e2, e3, hmn j s, hmn j t, if_pos rfl,
        if_neg (fun h => hst (hXinj j h).symm)] at e1
      have h9 := hεε j
      have : ε j * (b j (X j s) - b j (X j t)) = 0 := by linear_combination e1 - h9
      have := (mul_eq_zero.mp this).resolve_left (hε0 j)
      omega
    · obtain ⟨r, -⟩ : ∃ r : T k, True := by
        have : Nonempty (T k) := Fintype.card_pos_iff.mp (by have := hs2 k; omega)
        exact ⟨this.some, trivial⟩
      have e1 := h5 k j (Ne.symm hjk) r s t
      simp_rw [hb] at e1
      rw [e2, e3, hmn j s, hmn j t, if_neg (fun h => hdisj j k hjk s r h.symm),
        if_neg (fun h => hdisj j k hjk t r h.symm)] at e1
      have : ε j * (b k (X j s) - b k (X j t)) = 0 := by linear_combination e1
      have := (mul_eq_zero.mp this).resolve_left (hε0 j)
      omega
  have hne : ∀ k, Nonempty (T k) := fun k =>
    Fintype.card_pos_iff.mp (by have := hs2 k; omega)
  let t0 : ∀ k, T k := fun k => (hne k).some
  let C : K → K → ℤ := fun j k => b k (X j (t0 j))
  have hC : ∀ j k t, b k (X j t) = C j k := fun j k t => hconst j k t (t0 j)
  have hb0 : ∀ k, b k i0 = 1 := fun k => by simp only [b]; rw [h01, hn0]; rfl
  have hown : ∀ k, 0 ≤ (Fintype.card (T k) : ℤ) * C k k ^ 2 - 2 * ε k * C k k := by
    intro k
    have h2' : (2 : ℤ) ≤ Fintype.card (T k) := by exact_mod_cast hs2 k
    have h3 : 0 ≤ C k k ^ 2 - ε k * C k k := by
      rcases hε k with h | h <;> rw [h]
      · rcases le_or_gt (C k k) 0 with h | h <;> nlinarith
      · rcases le_or_gt 0 (C k k) with h | h <;> nlinarith
    nlinarith [sq_nonneg (C k k)]
  have hbσ : ∀ k i, b k (σ i) = b k i := by
    intro k i
    simp only [b]
    rw [hσm1]
    congr 1
    obtain ⟨s, hs⟩ := hother k (t0 k)
    have e1 := hσm k (t0 k) i
    have e2 := hσm k s i
    rw [hmn k (t0 k), hmn k (τ k (t0 k))] at e1
    rw [hmn k s, hmn k (τ k s)] at e2
    have h1 : ¬ (σ i = X k (t0 k) ∧ σ i = X k s) := fun h => hs (hXinj k (h.2.symm.trans h.1))
    have h2 : ¬ (i = X k (τ k (t0 k)) ∧ i = X k (τ k s)) := fun h =>
      hs (hτ k (hXinj k (h.2.symm.trans h.1)))
    rcases hε k with h | h <;> rw [h] at e1 e2 <;> split_ifs at e1 e2 <;> first | omega | tauto
  apply numeric (fun k => Fintype.card (T k)) e a N u C hs2 hse heo he3 ha hane haN
  · -- parity
    intro j k hjk
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    have e1 := h6 j k hjk (t0 j) (t0 k)
    simp_rw [hb] at e1
    have e2 : ∀ i, (b j i - ε j * (if i = X j (t0 j) then 1 else 0)) *
        (b k i - ε k * (if i = X k (t0 k) then 1 else 0)) = b j i * b k i := by
      intro i
      by_cases h1 : i = X j (t0 j)
      · have h2 : b k i = 0 := by rw [h1]; exact c1
        rw [h2, if_neg (fun h => hdisj j k hjk _ _ (h1.symm.trans h))]; ring
      · by_cases h2 : i = X k (t0 k)
        · have h3 : b j i = 0 := by rw [h2]; exact c2
          rw [h3, if_neg h1]; ring
        · rw [if_neg h1, if_neg h2]; ring
    simp_rw [e2] at e1
    have e3 := congrArg (Int.cast : ℤ → ZMod 2) e1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hb0, hb0] at e3
    push_cast at e3
    rw [Finset.sum_involution (fun i _ => σ i)] at e3
    · exact absurd e3 (by decide)
    · intro i _
      rw [hbσ, hbσ]
      exact CharTwo.add_self_eq_zero _
    · intro i hi _ h
      exact Finset.ne_of_mem_erase hi (hσ2 i h)
    · intro i hi
      refine Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hi ?_, Finset.mem_univ _⟩
      rw [← hσ1 i, h, hσ0]
    · intro i _
      exact hσ1 i
  · -- columns
    intro k
    have e1 := h2 k (t0 k)
    simp_rw [hb] at e1
    have e0 := hsum _ (fun i => mul_self_nonneg (b k i - ε k * (if i = X k (t0 k) then 1 else 0)))
    rw [hb0, if_neg (fun h => hX0 _ _ h.symm),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e0
    have e2 : ∑ t, (b k (X k t) - ε k * (if X k t = X k (t0 k) then 1 else 0)) *
        (b k (X k t) - ε k * (if X k t = X k (t0 k) then 1 else 0)) =
        Fintype.card (T k) * C k k ^ 2 - 2 * ε k * C k k + 1 := by
      simp_rw [hC, (hXinj k).eq_iff]
      have : ∀ t, (C k k - ε k * (if t = t0 k then 1 else 0)) *
          (C k k - ε k * (if t = t0 k then 1 else 0)) =
          C k k ^ 2 + (if t = t0 k then (1 - 2 * ε k * C k k) else 0) := by
        intro t
        split_ifs
        · linear_combination hεε k
        · ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp; ring
    have e3 : ∀ j ∈ Finset.univ.erase k,
        ∑ t, (b k (X j t) - ε k * (if X j t = X k (t0 k) then 1 else 0)) *
        (b k (X j t) - ε k * (if X j t = X k (t0 k) then 1 else 0)) =
        Fintype.card (T j) * C j k ^ 2 := by
      intro j hj
      simp_rw [hC, if_neg (hdisj j k (Finset.ne_of_mem_erase hj) _ _)]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [e2, Finset.sum_congr rfl e3, e1] at e0
    have e4 : ∑ j ∈ Finset.univ.erase k, (Fintype.card (T j) : ℤ) * C j k ^ 2 ≤ e k - 1 := by
      have := hown k
      simp only [mul_zero, sub_zero, mul_one] at e0
      linarith
    exact_mod_cast e4
  · -- rows
    intro k
    have hNpos : (0 : ℝ) < N := by
      have h := haN k
      have h3 := he3 k
      have h4 : 0 < a k := by rw [ha]; omega
      have : 0 < N := lt_of_lt_of_le (by positivity) h
      exact_mod_cast this
    have hak : ∀ j, (a j : ℝ) = Fintype.card (T j) * e j + 1 := fun j => by
      rw [ha]; push_cast; ring
    have hapos : ∀ j, (0 : ℝ) < a j := fun j => by rw [hak]; positivity
    have hepos : ∀ j, (0 : ℝ) < e j := fun j => by
      have := he3 j; exact_mod_cast (by omega : 0 < e j)
    set i := X k (t0 k) with hi
    have e1 := hnorm i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e1
    have hm1 : ∀ j, m1 j i = n j i + C k j := fun j => by
      have := hC k j (t0 k); simp only [b] at this; rw [← hi] at this; omega
    have e2 : ∀ j ∈ Finset.univ.erase k, (N : ℝ) / (a j * e j) *
        (a j * ((m1 j i : ℝ) ^ 2 + e j * ∑ t, (m j t i : ℝ) ^ 2) -
          ((m1 j i : ℝ) + e j * ∑ t, (m j t i : ℝ)) ^ 2) =
        N * ((C k j : ℝ) ^ 2 * (Fintype.card (T j) / a j)) := by
      intro j hj
      have hjk := Finset.ne_of_mem_erase hj
      have hm : ∀ t, m j t i = n j i := fun t => by
        rw [hmn j t, if_neg (hdisj k j (Ne.symm hjk) _ _)]; ring
      simp_rw [hm, hm1]
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      have h1 := (hapos j).ne'
      have h2 := (hepos j).ne'
      rw [hak] at h1 ⊢
      push_cast
      field_simp
      ring
    have e3 : (N : ℝ) * (1 - e k / a k) ≤ (N : ℝ) / (a k * e k) *
        (a k * ((m1 k i : ℝ) ^ 2 + e k * ∑ t, (m k t i : ℝ) ^ 2) -
          ((m1 k i : ℝ) + e k * ∑ t, (m k t i : ℝ)) ^ 2) := by
      have hm : ∀ t, m k t i = n k i + ε k * (if t = t0 k then 1 else 0) := fun t => by
        rw [hmn k t]
        have : (i = X k t) ↔ (t = t0 k) := by
          rw [hi, (hXinj k).eq_iff, eq_comm]
        simp only [this]
      have hs1 : ∑ t, m k t i = Fintype.card (T k) * n k i + ε k := by
        simp_rw [hm]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp
      have hs3 : ∑ t, (m k t i) ^ 2 =
          Fintype.card (T k) * n k i ^ 2 + 2 * ε k * n k i + 1 := by
        have : ∀ t, (m k t i) ^ 2 = n k i ^ 2 +
            (if t = t0 k then (2 * ε k * n k i + 1) else 0) := by
          intro t
          rw [hm]
          split_ifs
          · linear_combination hεε k
          · ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp; ring
      have hs3' : ∑ t, (m k t i : ℝ) ^ 2 =
          Fintype.card (T k) * (n k i : ℝ) ^ 2 + 2 * ε k * n k i + 1 := by exact_mod_cast hs3
      have hs1' : ∑ t, (m k t i : ℝ) = Fintype.card (T k) * n k i + ε k := by exact_mod_cast hs1
      have hεr : (ε k : ℝ) * ε k = 1 := by exact_mod_cast hεε k
      have ho : (0 : ℝ) ≤ Fintype.card (T k) * (C k k : ℝ) ^ 2 - 2 * ε k * C k k := by
        exact_mod_cast hown k
      rw [hs3', hs1', hm1]
      have h1 := hapos k
      have h2 := hepos k
      have e5 : (N : ℝ) * (1 - e k / a k) = (N : ℝ) / (a k * e k) * (e k * (a k - e k)) := by
        field_simp
      rw [e5]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← sub_nonneg]
      have e6 : (a k : ℝ) * (((n k i + C k k : ℤ) : ℝ) ^ 2 +
          e k * (Fintype.card (T k) * (n k i : ℝ) ^ 2 + 2 * ε k * n k i + 1)) -
          (((n k i + C k k : ℤ) : ℝ) + e k * (Fintype.card (T k) * n k i + ε k)) ^ 2 -
          e k * (a k - e k) =
          e k * (Fintype.card (T k) * (C k k : ℝ) ^ 2 - 2 * ε k * C k k) := by
        rw [hak]; push_cast
        linear_combination (-(e k : ℝ) ^ 2) * hεr
      rw [e6]
      positivity
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum] at e1
    have hdpos : (0 : ℝ) < (d i : ℝ) ^ 2 := by
      have : (0 : ℝ) < d i := by exact_mod_cast hd i
      positivity
    have e7 : (N : ℝ) * ∑ j ∈ Finset.univ.erase k,
        ((C k j : ℝ) ^ 2 * (Fintype.card (T j) / a j)) < N * (e k / a k) := by linarith
    exact lt_of_mul_lt_mul_left e7 hNpos.le
  · exact hu
  · exact hu7
  · exact hcls
/-! ### The theorem of Feit, Hall and Thompson -/

open scoped Classical in
/-- Feit, Hall and Thompson: a finite simple group of odd order with solvable proper subgroups is
commutative if the centralizers of the nontrivial elements are nilpotent. -/
theorem nilpotent_case {G : Type} [Group G] [Finite G] [IsSimpleGroup G] (hodd : Odd (Nat.card G))
    (hsol : ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)
    (hCN : ∀ x : G, x ≠ 1 → Group.IsNilpotent (Subgroup.centralizer {x})) :
    IsMulCommutative G := by
  by_contra hnc
  let _ := Fintype.ofFinite G
  obtain ⟨K, hK, hKn, A, hA, hjk, hcov, hcop, hnil⟩ := local_data hCN hnc
    fun p hp P Q x hP hQ hx => syl_ti hnc hodd hsol hCN hp P Q hP hQ hx
  let _ := Fintype.ofFinite K
  have hfin : ∀ k, Finite (A k →* ℂˣ) := fun k => ab_finite (A k)
  let _ : ∀ k, Fintype (A k →* ℂˣ) := fun k => Fintype.ofFinite _
  let _ : ∀ k, Fintype (Quotient (orb (A k))) := fun k => Fintype.ofFinite _
  obtain ⟨I, _, _, χ, d, i0, hcl, hd1, hd, hi0, hnm, hexp, hint, hor, hdual⟩ := irr_exists G
  choose m hm using fun k i l => hint (A k) l i
  let e : K → ℕ := fun k => (A k).relIndex (Subgroup.normalizer (A k : Set G))
  have hNe : ∀ k, Nat.card (Subgroup.normalizer (A k : Set G)) = Nat.card (A k) * e k := by
    intro k
    have h1 := ((A k).subgroupOf (Subgroup.normalizer (A k : Set G))).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv] at h1
    exact h1.symm
  have hG0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ha0 : ∀ k, (Nat.card (A k) : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hepos : ∀ k, 0 < e k := fun k => by
    have h1 : 0 < Nat.card (A k) * e k := hNe k ▸ Nat.card_pos
    exact Nat.pos_of_mul_pos_left h1
  have he0 : ∀ k, (e k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hepos k).ne'
  -- multiplicities are constant on orbits
  have hinv : ∀ k i (l l' : {l : A k →* ℂˣ // l ≠ 1}), (orb (A k)).r l l' →
      m k i l.1 = m k i l'.1 := by
    rintro k i l l' ⟨t, ht⟩
    have hbij : Function.Bijective (cj (A k) t) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨cj (A k) t⁻¹, fun x => ?_, fun x => ?_⟩
      · have := DFunLike.congr_fun (cj_mul (A k) t⁻¹ t) x
        rw [inv_mul_cancel, cj_one] at this
        exact this.symm
      · have := DFunLike.congr_fun (cj_mul (A k) t t⁻¹) x
        rw [mul_inv_cancel, cj_one] at this
        exact this.symm
    have h1 : ∑ x : A k, χ i x * ((l.1 x⁻¹ : ℂˣ) : ℂ) =
        ∑ x : A k, χ i x * ((l'.1 x⁻¹ : ℂˣ) : ℂ) := by
      rw [← hbij.sum_comp (fun x : A k => χ i x * ((l'.1 x⁻¹ : ℂˣ) : ℂ))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : χ i (cj (A k) t x) = χ i x := hcl i x t
      rw [h2, ht, ← map_inv]
      rfl
    rw [hm, hm] at h1
    exact_mod_cast mul_left_cancel₀ (ha0 k) h1
  have hsplit : ∀ k (f : (A k →* ℂˣ) → ℂ),
      (∀ l l' : {l : A k →* ℂˣ // l ≠ 1}, (orb (A k)).r l l' → f l.1 = f l'.1) →
      ∑ l, f l = f 1 + e k * ∑ τ : Quotient (orb (A k)), f τ.out.1 := by
    intro k f hf
    rw [Fintype.sum_eq_add_sum_subtype_ne f 1, orb_sum (hA k) (hNe k) (fun l => f l.1) hf]
  let a : K → ℕ := fun k => Fintype.card (A k →* ℂˣ)
  have hab : ∀ k, a k = Nat.card (Abelianization (A k)) := fun k => by
    rw [← ab_card, Nat.card_eq_fintype_card]
  have ha : ∀ k, a k = Fintype.card (Quotient (orb (A k))) * e k + 1 := by
    intro k
    have h1 := hsplit k (fun _ => 1) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have h2 : (a k : ℂ) = ((Fintype.card (Quotient (orb (A k))) * e k + 1 : ℕ) : ℂ) := by
      change (Fintype.card (A k →* ℂˣ) : ℂ) = _
      rw [h1]; push_cast; ring
    exact_mod_cast h2
  have had : ∀ k, a k ∣ Nat.card (A k) := fun k => by
    rw [hab]; exact Subgroup.card_quotient_dvd_card (commutator (A k))
  have hacard : ∀ k, 1 < a k := fun k => by
    obtain ⟨x, hx, hx1⟩ := (hA k).nt
    have : Nontrivial (A k) := ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
    have := hnil k
    have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial (A k)
    have : Nontrivial (Abelianization (A k)) := QuotientGroup.nontrivial_iff.mpr h1.ne
    rw [hab]
    exact Finite.one_lt_card
  have hane : ∀ j k, j ≠ k → a j ≠ a k := by
    intro j k hj h
    have h1 := Nat.Coprime.coprime_dvd_left (had j) (Nat.Coprime.coprime_dvd_right (had k)
      (hcop j k hj))
    rw [h, Nat.coprime_self] at h1
    exact (hacard k).ne' h1
  have haodd : ∀ k, Odd (a k) := fun k =>
    (hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)).of_dvd_nat (had k)
  have heodd : ∀ k, Odd (e k) := fun k =>
    (hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card
      (Subgroup.normalizer (A k : Set G)))).of_dvd_nat (hNe k ▸ Dvd.intro_left _ rfl)
  have he3 : ∀ k, 3 ≤ e k := fun k => by
    have h1 : e k ≠ 1 := fun h => by
      obtain ⟨t, ht, htA⟩ := (hA k).out
      exact htA (Subgroup.relIndex_eq_one.mp h ht)
    obtain ⟨r, hr⟩ := heodd k
    omega
  have hTe : ∀ k, Even (Fintype.card (Quotient (orb (A k)))) := fun k => by
    have h1 := haodd k
    rw [ha k] at h1
    by_contra h
    rw [Nat.not_even_iff_odd] at h
    have h2 := (h.mul (heodd k)).add_one
    exact (Nat.not_odd_iff_even.mpr h2) h1
  have hT2 : ∀ k, 2 ≤ Fintype.card (Quotient (orb (A k))) := fun k => by
    have h1 := hacard k
    rw [ha k] at h1
    have h2 : Fintype.card (Quotient (orb (A k))) ≠ 0 := fun h => by
      rw [h] at h1; simp at h1
    obtain ⟨r, hr⟩ := hTe k
    omega
  -- inner products
  have hpv := fun j k (l1 l2 : A j →* ℂˣ) (l3 l4 : A k →* ℂˣ) =>
    parseval χ hcl hexp (A j) (A k) l1 l2 l3 l4 (fun i => (m j i l1 : ℂ))
      (fun i => (m j i l2 : ℂ)) (fun i => (m k i l3 : ℂ)) (fun i => (m k i l4 : ℂ))
      (fun i => hm j i l1) (fun i => hm j i l2) (fun i => hm k i l3) (fun i => hm k i l4)
  have hcross : ∀ j k, j ≠ k → ∀ (l1 l2 : A j →* ℂˣ) (l3 l4 : A k →* ℂˣ),
      ∑ i, ((m j i l1 : ℤ) - m j i l2) * ((m k i l3 : ℤ) - m k i l4) = 0 := by
    intro j k hj l1 l2 l3 l4
    have h1 := (hpv j k l1 l2 l3 l4).1
    rw [pair_cross fun x t hx hx1 h => hj (hjk j k x t hx hx1 h)] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (ha0 j) (ha0 k))
    exact_mod_cast h2
  have hsame : ∀ k (l1 l2 l3 l4 : A k →* ℂˣ) (z : ℤ),
      R (A k) l1 l3 - R (A k) l1 l4 - R (A k) l2 l3 + R (A k) l2 l4 = Nat.card (A k) * z →
      ∑ i, ((m k i l1 : ℤ) - m k i l2) * ((m k i l3 : ℤ) - m k i l4) = z := by
    intro k l1 l2 l3 l4 z hz
    have h1 := (hpv k k l1 l2 l3 l4).1
    rw [pair_same (hA k), hz, mul_assoc] at h1
    have h2 := mul_left_cancel₀ (ha0 k) (mul_left_cancel₀ (ha0 k) h1)
    exact_mod_cast h2
  have hRs : ∀ k (s : Quotient (orb (A k))), R (A k) s.out.1 s.out.1 = Nat.card (A k) :=
    fun k s => R_rel (hA k) s.out.2 ((orb (A k)).refl _)
  have hRn : ∀ k (s t : Quotient (orb (A k))), s ≠ t → R (A k) s.out.1 t.out.1 = 0 :=
    fun k s t hst => R_nrel fun h => hst (Quotient.out_equiv_out.mp h)
  have hR1 : ∀ k, R (A k) 1 1 = Nat.card (A k) * e k := fun k => by
    rw [R_one, hNe]; push_cast; rfl
  have hRl : ∀ k (s : Quotient (orb (A k))), R (A k) 1 s.out.1 = 0 := fun k s =>
    R_one_left s.out.2
  have hRr : ∀ k (s : Quotient (orb (A k))), R (A k) s.out.1 1 = 0 := fun k s =>
    R_one_right s.out.2
  have hm0 : ∀ k (l : A k →* ℂˣ), m k i0 l = if l = 1 then 1 else 0 := by
    intro k l
    have h1 := hm k i0 l
    have h2 := orth1 (1 : A k →* ℂˣ) l
    simp only [MonoidHom.one_apply, Units.val_one] at h2
    simp only [hi0] at h1
    rw [h1] at h2
    by_cases hl : l = 1
    · rw [if_pos hl.symm] at h2
      rw [if_pos hl]
      exact_mod_cast mul_left_cancel₀ (ha0 k) (h2.trans (mul_one _).symm)
    · rw [if_neg (Ne.symm hl)] at h2
      rw [if_neg hl]
      exact_mod_cast (mul_eq_zero.mp h2).resolve_left (ha0 k)
  have hvals := fun i g => char_vals χ hint i g
  choose σ hσ using fun i => conj_exists χ hcl hnm hexp hdual i
  have hχne : ∀ i j, (∀ g, χ i g = χ j g) → i = j := by
    intro i j h
    by_contra hij
    have h1 := hor i j hij
    simp_rw [← h] at h1
    rw [hnm] at h1
    exact hG0 h1
  have hσσ : ∀ i, σ (σ i) = i := fun i => hχne _ _ fun g => by rw [hσ, hσ, inv_inv]
  have hσr : ∀ i, σ i = i → i = i0 := fun i h =>
    real_char χ hodd (fun g i => (hvals i g).2) i0 hi0 hnm hor i fun g => by rw [← hσ, h]
  have hσ0 : σ i0 = i0 := hχne _ _ fun g => by rw [hσ, hi0, hi0]
  have hσm : ∀ k i l, m k (σ i) l = m k i l⁻¹ := by
    intro k i l
    have h1 := hm k (σ i) l
    simp_rw [hσ] at h1
    have h2 : ∑ x : A k, χ i (x : G)⁻¹ * ((l x⁻¹ : ℂˣ) : ℂ) =
        ∑ x : A k, χ i x * ((l⁻¹ x⁻¹ : ℂˣ) : ℂ) := by
      refine Fintype.sum_equiv (Equiv.inv (A k)) _ _ fun x => ?_
      simp
    rw [h2, hm] at h1
    exact_mod_cast (mul_left_cancel₀ (ha0 k) h1).symm
  have hinvne : ∀ k (l : {l : A k →* ℂˣ // l ≠ 1}), l.1⁻¹ ≠ 1 := by
    intro k l h
    apply l.2
    ext x
    have h1 : (l.1 x)⁻¹ = 1 := DFunLike.congr_fun h x
    rw [inv_eq_one.mp h1]; rfl
  let τ : ∀ k, Quotient (orb (A k)) → Quotient (orb (A k)) := fun k t =>
    Quotient.mk _ ⟨t.out.1⁻¹, hinvne k t.out⟩
  have hτ1 : ∀ k (t : Quotient (orb (A k))),
      (orb (A k)).r (τ k t).out ⟨t.out.1⁻¹, hinvne k t.out⟩ := fun k t => Quotient.mk_out _
  have hτ : ∀ k, Function.Injective (τ k) := by
    intro k s t h
    obtain ⟨g, hg⟩ : (orb (A k)).r ⟨s.out.1⁻¹, hinvne k s.out⟩ ⟨t.out.1⁻¹, hinvne k t.out⟩ :=
      Quotient.exact h
    apply Quotient.out_equiv_out.mp
    refine ⟨g, ?_⟩
    apply MonoidHom.ext
    intro x
    have h1 : (s.out.1 x)⁻¹ = (t.out.1 (cj (A k) g x))⁻¹ := DFunLike.congr_fun hg x
    exact inv_injective h1
  have hcs := class_sum A hA hjk hcov
  have hh0 : ∀ k, (0 : ℝ) < Nat.card (A k) := fun k => Nat.cast_pos.mpr Nat.card_pos
  have he0r : ∀ k, (0 : ℝ) < e k := fun k => Nat.cast_pos.mpr (hepos k)
  have ha0r : ∀ k, (0 : ℝ) < a k := fun k => Nat.cast_pos.mpr (by have := hacard k; omega)
  have hG0r : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  refine comb (fun k => Quotient (orb (A k))) e a (Nat.card G)
    (fun k => ((Nat.card (A k) : ℝ) - 1) / (Nat.card (A k) * e k))
    (fun i => (d i : ℤ)) i0 (fun k i => (m k i 1 : ℤ)) (fun k τ i => (m k i τ.out.1 : ℤ))
    hT2 hTe heodd he3 ha hane ?_ (fun i => by exact_mod_cast hd i)
    ?_ ?_ ?_ ?_ (fun j k hj _ _ _ _ => hcross j k hj _ _ _ _)
    (fun j k hj _ _ _ => hcross j k hj _ _ _ _) (fun j k hj _ _ => hcross j k hj _ _ _ _)
    ?_ ?_ ?_ σ hσσ hσr τ hτ ?_ ?_ hσ0 ?_ ?_ ?_ ?_
  · intro k
    have h1 : 3 ≤ (Subgroup.normalizer (A k : Set G)).index := by
      have h2 : Odd (Subgroup.normalizer (A k : Set G)).index :=
        hodd.of_dvd_nat (Subgroup.index_dvd_card _)
      have h3 : (Subgroup.normalizer (A k : Set G)).index ≠ 1 := by
        intro h
        have h4 : (A k).Normal := Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h)
        obtain ⟨x, hx, hx1⟩ := (hA k).nt
        rcases h4.eq_bot_or_eq_top with h5 | h5
        · rw [h5, Subgroup.mem_bot] at hx; exact hx1 hx
        · obtain ⟨t, -, ht⟩ := (hA k).out
          exact ht (h5 ▸ Subgroup.mem_top t)
      obtain ⟨r, hr⟩ := h2
      omega
    rw [← (Subgroup.normalizer (A k : Set G)).index_mul_card, hNe]
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos (had k)))
  · intro k s t hst
    apply hsame
    rw [hRs, hRs, hRn k s t hst, hRn k t s hst.symm]; push_cast; ring
  · intro k r s t hrs hrt hst
    apply hsame
    rw [hRs, hRn k r t hrt, hRn k s r hrs.symm, hRn k s t hst]; push_cast; ring
  · intro k t
    apply hsame
    rw [hR1, hRl, hRr, hRs]; push_cast; ring
  · intro k s t hst
    apply hsame
    rw [hRl, hRl, hRn k t s hst.symm, hRs]; push_cast; ring
  · intro k s t
    have h1 := (hpv k k s.out.1 t.out.1 1 1).2
    simp_rw [hd1] at h1
    exact_mod_cast h1
  · intro k
    rw [hm0, if_pos rfl]; rfl
  · intro k t
    rw [hm0, if_neg t.out.2]; rfl
  · intro k t i
    rw [hσm]
    exact_mod_cast (hinv k i _ _ (hτ1 k t)).symm
  · intro k i
    have h1 : (1 : A k →* ℂˣ)⁻¹ = 1 := by
      ext x
      have h2 : (1 : A k →* ℂˣ)⁻¹ x = (1 : ℂˣ)⁻¹ := rfl
      rw [h2, inv_one]; rfl
    rw [hσm, h1]
  · intro i
    have hsq : ∀ g, χ i g * χ i g⁻¹ = ((‖χ i g‖ ^ 2 : ℝ) : ℂ) := fun g => by
      rw [(hvals i g).1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 := hcs (fun g => χ i g * χ i g⁻¹) (fun g h => by
      have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
      simp only [this, hcl])
    rw [hnm] at h1
    simp only [hsq, hNe] at h1
    have h2 : (Nat.card G : ℝ) = ‖χ i 1‖ ^ 2 + ∑ k, (Nat.card G : ℝ) / (Nat.card (A k) * e k : ℕ) *
        (∑ x : A k, ‖χ i x‖ ^ 2 - ‖χ i 1‖ ^ 2) := by
      apply Complex.ofReal_injective
      push_cast
      push_cast at h1
      exact h1
    have h3 : ‖χ i 1‖ = d i := by rw [hd1]; simp
    conv_rhs => rw [h2, h3]
    push_cast
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    have h4 := proj_ineq (fun x : A k => χ i x) (fun x => (hvals i x).1) (m k i) (hm k i)
    simp only [Subgroup.coe_one, h3] at h4
    have hsplitR : ∀ f : (A k →* ℂˣ) → ℝ, (∀ l l' : {l : A k →* ℂˣ // l ≠ 1},
        (orb (A k)).r l l' → f l.1 = f l'.1) →
        ∑ l, f l = f 1 + e k * ∑ τ : Quotient (orb (A k)), f τ.out.1 := by
      intro f hf
      apply Complex.ofReal_injective
      push_cast
      exact hsplit k (fun l => (f l : ℂ)) fun l l' h => by rw [hf l l' h]
    rw [hsplitR (fun l => (m k i l : ℝ)) (fun l l' h => by rw [hinv k i l l' h]),
      hsplitR (fun l => (m k i l : ℝ) ^ 2) (fun l l' h => by rw [hinv k i l l' h])] at h4
    change _ + _ * (_ - _ / (a k : ℝ)) ≤ _ at h4
    have h5 := hh0 k
    have h6 := he0r k
    have h7 := ha0r k
    have h8 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr h4)
      (show (0 : ℝ) ≤ Nat.card G / (Nat.card (A k) * e k) by positivity)
    refine le_trans (le_of_eq ?_) h8
    field_simp
  · intro k
    have h5 := hh0 k
    have h6 := he0r k
    change ((Nat.card (A k) : ℝ) - 1) / (Nat.card (A k) * e k) ≤ 1 / e k
    rw [div_le_div_iff₀ (by positivity) h6]
    nlinarith
  · intro k h7 h3
    have hc := comm_of_ab (hnil k) (by decide : Nat.Prime 7) (by rw [← hab]; exact h7)
    have h8 : Nat.card (A k) = 7 := by
      rw [← dual_card hc, Nat.card_eq_fintype_card]; exact h7
    change ((Nat.card (A k) : ℝ) - 1) / (Nat.card (A k) * e k) ≤ 2 / 7
    rw [h8, h3]; norm_num
  · have h1 := hcs (fun _ => 1) (fun _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, hNe] at h1
    have h2 : (Nat.card G : ℝ) = 1 + ∑ k, (Nat.card G : ℝ) / (Nat.card (A k) * e k : ℕ) *
        (Nat.card (A k) - 1) := by
      apply Complex.ofReal_injective
      push_cast
      push_cast at h1
      exact h1
    apply mul_left_cancel₀ hG0r.ne'
    rw [mul_add, mul_one_div_cancel hG0r.ne', mul_one, Finset.mul_sum]
    refine h2.trans (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    push_cast
    ring

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro S _ _ _ hodd hsol _ hCN
  rintro ⟨p, _, P, hP⟩
  have h := OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.nilpotent_case hodd hsol hCN
  exact hP ⟨⟨fun x y => Subtype.ext (h.is_comm.comm (x : S) y)⟩⟩
