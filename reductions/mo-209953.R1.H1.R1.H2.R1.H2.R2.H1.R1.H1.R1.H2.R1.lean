import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
Feit and Thompson, general case: split by the rank of the primes

The claim: a finite nonabelian simple group of odd order with solvable proper subgroups has no
element of prime order with a centralizer that is not nilpotent.

Proved here, with no extra hypotheses:

* `aut_trivial`: an automorphism of prime order `r > p`, `p` odd, of a finite `p`-group without
  elementary abelian subgroups of order `p ^ 3` is trivial.
* `fusion`: if `N(D) / C(D)` is a `p`-group for each `p`-subgroup `D`, then a Sylow `p`-subgroup
  controls its own fusion (Alperin-type induction on the intersection, `syl_conj`).
* `frob_transfer`: so (Frobenius, by transfer) in a nonabelian simple group some `p`-subgroup `D`
  has `N(D) / C(D)` not a `p`-group.
* `rank_three`: the smallest prime divisor `p` of the order has an elementary abelian subgroup of
  order `p ^ 3`.

The two cases:

* `H1`: each prime divisor of the order has an elementary abelian subgroup of order `p ^ 3`.
* `H2`: some prime divisor `q` has none. Then `q` is larger than the smallest prime divisor, and
  the primes of `|N(D) : C(D)|` for `q`-subgroups `D` are at most `q`, one of them below `q`.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-- An automorphism of prime order `q` of a group of order `p` or `p ^ 2`, `q ≠ p`, forces
`q ∣ p ^ 2 - 1`, by counting fixed points. -/
theorem prime_dvd_of_aut {P : Type*} [Group P] [Finite P] {p q k : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hqp : q ≠ p) (hk : k ≤ 2) (hP : Nat.card P = p ^ k) (φ : MulAut P)
    (hφ : orderOf φ = q) : q ∣ p ^ 2 - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : IsPGroup q (zpowers φ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hφ, pow_one])
  have hmod := hz.card_modEq_card_fixedPoints P
  let F : Subgroup P := MonoidHom.eqLocus φ.toMonoidHom (MonoidHom.id P)
  have hF : Nat.card (MulAction.fixedPoints (zpowers φ) P) = Nat.card F := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun a => ⟨fun h => h ⟨φ, mem_zpowers φ⟩, fun h g => ?_⟩
    have h1 : φ ∈ MulAction.stabilizer (MulAut P) a := h
    exact (Subgroup.zpowers_le.mpr h1) g.2
  rw [hF, hP] at hmod
  obtain ⟨j, hj, hjc⟩ := (Nat.dvd_prime_pow hp).mp (hP ▸ Subgroup.card_subgroup_dvd_card F)
  rw [hjc] at hmod
  have hlt : j ≠ k := by
    intro h
    have htop : F = ⊤ := Subgroup.eq_top_of_card_eq F (by rw [hjc, hP, h])
    have h1 : φ = 1 := by
      ext a
      have ha : a ∈ F := htop ▸ Subgroup.mem_top a
      exact ha
    rw [h1, orderOf_one] at hφ
    exact hq.one_lt.ne hφ
  have hd : q ∣ p ^ k - p ^ j := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hp.pos hj)).mp hmod.symm
  have hfac : p ^ k - p ^ j = p ^ j * (p ^ (k - j) - 1) := by
    rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hj, mul_one]
  rw [hfac] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)) hqp
  · refine h.trans ?_
    have h2 : k - j ∣ 2 := by
      have : k - j = 1 ∨ k - j = 2 := by omega
      rcases this with h | h <;> simp [h]
    exact Nat.pow_sub_one_dvd_pow_sub_one p h2

/-- If an automorphism `φ` with `φ ^ r = 1`, `r ≠ p`, moves an element `x` of a `p`-group by a
fixed element, then it fixes `x`. -/
theorem fix_of_step {D : Type*} [Group D] {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrp : r ≠ p)
    (hD : IsPGroup p D) (φ : MulAut D) (hφ : φ ^ r = 1) {x : D}
    (h : φ (x⁻¹ * φ x) = x⁻¹ * φ x) : φ x = x := by
  have hk : ∀ k : ℕ, (φ ^ k) x = x * (x⁻¹ * φ x) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, h, pow_succ', ← mul_assoc,
        mul_inv_cancel_left]
  have h1 := hk r
  rw [hφ, MulAut.one_apply] at h1
  have h2 : (x⁻¹ * φ x) ^ r = 1 := (mul_eq_left.mp h1.symm)
  obtain ⟨j, hj⟩ := hD (x⁻¹ * φ x)
  have hc : Nat.Coprime r (p ^ j) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hr hp).mpr hrp)
  have h3 : x⁻¹ * φ x = 1 := by
    have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hj)
    rw [hc.gcd_eq_one] at h4
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
  exact (inv_mul_eq_one.mp h3).symm

/-- An automorphism of prime order `r > p`, `p` odd, of a group of order at most `p ^ 2` is
trivial. -/
theorem small_aut {D : Type*} [Group D] [Finite D] {p r k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hrp : p < r) (hk : k ≤ 2) (hD : Nat.card D = p ^ k) (φ : MulAut D)
    (hφ : φ ^ r = 1) : φ = 1 := by
  by_contra hne
  have ho : orderOf φ = r :=
    ((Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hφ)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have h1 := prime_dvd_of_aut hp hr hrp.ne' hk hD φ ho
  have h2 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have := Nat.sq_sub_sq p 1
    simpa using this
  have hp3 := hp.two_le
  rw [h2] at h1
  rcases hr.dvd_mul.mp h1 with h | h
  · have h3 : r = p + 1 := le_antisymm (Nat.le_of_dvd (by omega) h) hrp
    have h4 := hp.odd_of_ne_two hp2
    have h5 := hr.odd_of_ne_two (by omega)
    rw [h3] at h5
    exact (Nat.not_odd_iff_even.mpr h4.add_one) h5
  · have := Nat.le_of_dvd (by omega) h
    omega

/-- Powers of a product in class two. -/
theorem class_two_pow {D : Type*} [Group D] {a b z : D} (hz : ∀ g, z * g = g * z)
    (h : b * a = a * b * z) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n * z ^ (n * (n - 1) / 2) := by
  have hz' : ∀ (k : ℕ) (g : D), z ^ k * g = g * z ^ k := fun k g =>
    (Commute.pow_left (show Commute z g from hz g) k)
  have h1 : ∀ n : ℕ, b ^ n * a = a * b ^ n * z ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc b ^ (n + 1) * a = b ^ n * (b * a) := by rw [pow_succ, mul_assoc]
        _ = (b ^ n * a) * b * z := by rw [h]; simp only [mul_assoc]
        _ = a * b ^ n * (z ^ n * b) * z := by rw [ih]; simp only [mul_assoc]
        _ = a * b ^ (n + 1) * z ^ (n + 1) := by rw [hz']; simp only [pow_succ, mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
      rw [← Finset.sum_range_id_mul_two, ← Finset.sum_range_id_mul_two,
        Nat.mul_div_cancel _ two_pos, Nat.mul_div_cancel _ two_pos, Finset.sum_range_succ, add_comm]
    calc (a * b) ^ (n + 1) = a ^ n * b ^ n * (z ^ (n * (n - 1) / 2) * (a * b)) := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = a ^ n * (b ^ n * a) * b * z ^ (n * (n - 1) / 2) := by rw [hz']; simp only [mul_assoc]
      _ = a ^ n * a * b ^ n * (z ^ n * b) * z ^ (n * (n - 1) / 2) := by
          rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [hz', ht, pow_add z, pow_succ a, pow_succ b]; simp only [mul_assoc]

/-- Elementary abelian subgroups have order at most `p ^ 2` if none has order `p ^ 3`. -/
theorem ea_card {D : Type*} [Group D] [Finite D] {p : ℕ} (hp : p.Prime)
    (hE : ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
      Nat.card E ≠ p ^ 3) (E : Subgroup D) (h1 : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (h2 : ∀ a ∈ E, a ^ p = 1) : ∃ k ≤ 2, Nat.card E = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p E := fun a => ⟨1, by
    rw [pow_one]; exact Subtype.ext (h2 a a.2)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  refine ⟨k, ?_, hk⟩
  by_contra hlt
  obtain ⟨F, hF⟩ := Sylow.exists_subgroup_card_pow_prime (G := E) p (n := 3)
    (hk ▸ pow_dvd_pow p (by omega))
  refine hE (F.map E.subtype) ?_ ?_ ?_
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    exact h1 _ a.2 _ b.2
  · rintro _ ⟨a, -, rfl⟩
    exact h2 _ a.2
  · rw [Subgroup.card_map_of_injective E.subtype_injective, hF]

/-- A nontrivial finite `p`-group has a proper subgroup that contains all `p`-th powers and all
commutators. -/
theorem exists_max {D : Type*} [Group D] [Finite D] [Nontrivial D] {p : ℕ} (hp : p.Prime)
    (hD : IsPGroup p D) : ∃ M : Subgroup D, M ≠ ⊤ ∧ (∀ x : D, x ^ p ∈ M) ∧
      ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ M := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hD
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := D)
    rw [hk, pow_zero] at this
    omega
  obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := D) p (n := k - 1)
    (hk ▸ pow_dvd_pow p (by omega))
  have hi : M.index = p := by
    have h1 := M.index_mul_card
    rw [hM, hk] at h1
    have h2 : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h1
  have hn : M.Normal := by
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [hi, hk, hp.pow_minFac hk0]
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Subgroup.index_top] at hi
    exact hp.one_lt.ne hi
  · intro x
    have := M.pow_index_mem x
    rwa [hi] at this
  · intro a b
    have hc : Nat.card (D ⧸ M) = p := hi
    have := isCyclic_of_prime_card hc
    rw [← QuotientGroup.eq_one_iff]
    have h1 := (IsCyclic.isMulCommutative (α := D ⧸ M)).is_comm.comm (a : D ⧸ M) (b : D ⧸ M)
    change (a : D ⧸ M) * b * (a : D ⧸ M)⁻¹ * (b : D ⧸ M)⁻¹ = 1
    rw [h1]
    group

/-- An automorphism of prime order `r > p` of a finite `p`-group, `p` odd, without elementary
abelian subgroups of order `p ^ 3` is trivial. -/
theorem aut_trivial {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp2 : p ≠ 2) (hrp : p < r) :
    ∀ n : ℕ, ∀ (D : Type) [Group D] [Finite D], Nat.card D = n → IsPGroup p D →
      (∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) →
        Nat.card E ≠ p ^ 3) → ∀ φ : MulAut D, φ ^ r = 1 → φ = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro D _ _ hn hD hE φ hφ
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have hnt : Nontrivial D := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hne (MulEquiv.ext fun x => Subsingleton.elim _ _)
  have hstep : ∀ x, φ (x⁻¹ * φ x) = x⁻¹ * φ x → φ x = x := fun x h =>
    fix_of_step hp hr hrp.ne' hD φ hφ h
  -- proper invariant subgroups are fixed
  have hfix : ∀ K : Subgroup D, K ≠ ⊤ → (∀ x ∈ K, φ x ∈ K) → ∀ x ∈ K, φ x = x := by
    intro K hK hinv
    let g : K →* K := (φ.toMonoidHom.comp K.subtype).codRestrict K fun x => hinv x x.2
    have hg : ∀ x : K, ((g x : K) : D) = φ x := fun x => rfl
    have hinj : Function.Injective g := fun a b hab => Subtype.ext
      (φ.injective (by rw [← hg, ← hg, hab]))
    let ψ : MulAut K := MulEquiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
    have hψ : ∀ x : K, ((ψ x : K) : D) = φ x := fun x => rfl
    have hψk : ∀ (k : ℕ) (x : K), (((ψ ^ k) x : K) : D) = (φ ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ihk =>
        intro x
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hψ, ihk]
    have hlt : Nat.card K < n := by
      rw [← hn]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group K) fun h =>
        hK (Subgroup.eq_top_of_card_eq K h)
    have h1 := ih _ hlt K rfl (hD.to_subgroup K) (by
      intro E h1 h2 h3
      refine hE (E.map K.subtype) ?_ ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact congrArg Subtype.val (h1 a ha b hb)
      · rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (h2 a ha)
      · rw [Subgroup.card_map_of_injective K.subtype_injective, h3]) ψ (by
      ext x
      rw [hψk, hφ]; rfl)
    intro x hx
    have h2 := hψ ⟨x, hx⟩
    rw [h1] at h2
    exact h2.symm
  -- the elements `x⁻¹ * φ x` generate
  have hgen : Subgroup.closure (Set.range fun x => x⁻¹ * φ x) = ⊤ := by
    by_contra hL
    refine hne (MulEquiv.ext fun x => hstep x ?_)
    refine hfix _ hL ?_ _ (Subgroup.subset_closure ⟨x, rfl⟩)
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      exact Subgroup.subset_closure ⟨φ x, by simp⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  -- proper normal invariant subgroups are central
  have hcen : ∀ K : Subgroup D, K ≠ ⊤ → (∀ x ∈ K, φ x ∈ K) → (∀ x ∈ K, ∀ g, g * x * g⁻¹ ∈ K) →
      ∀ x ∈ K, ∀ g, g * x = x * g := by
    intro K hK hinv hnor x hx
    have h1 : Subgroup.closure (Set.range fun x => x⁻¹ * φ x) ≤ Subgroup.centralizer {x} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      have h2 := hfix K hK hinv _ (hnor x hx g)
      rw [map_mul, map_mul, map_inv, hfix K hK hinv x hx] at h2
      refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
      have h3 : φ g * x = g * x * g⁻¹ * φ g := by rw [← h2]; group
      change g⁻¹ * φ g * x = x * (g⁻¹ * φ g)
      rw [mul_assoc, h3]; group
    intro g
    exact Subgroup.mem_centralizer_singleton_iff.mp (h1 (hgen ▸ Subgroup.mem_top g))
  -- the subgroup generated by powers and commutators
  let S : Set D := (Set.range fun x : D => x ^ p) ∪
    Set.range fun q : D × D => q.1 * q.2 * q.1⁻¹ * q.2⁻¹
  let N : Subgroup D := Subgroup.closure S
  have hNt : N ≠ ⊤ := by
    obtain ⟨M, hM, h1, h2⟩ := exists_max hp hD
    intro h
    apply hM
    rw [eq_top_iff, ← h, Subgroup.closure_le]
    rintro _ (⟨x, rfl⟩ | ⟨q, rfl⟩)
    · exact h1 x
    · exact h2 _ _
  have hNmap : ∀ f : D →* D, ∀ x ∈ N, f x ∈ N := by
    intro f y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      apply Subgroup.subset_closure
      rcases hy with ⟨x, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨f x, by simp⟩
      · exact Or.inr ⟨(f q.1, f q.2), by simp⟩
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha
  have hNi : ∀ x ∈ N, φ x ∈ N := hNmap φ.toMonoidHom
  have hNn : ∀ x ∈ N, ∀ g, g * x * g⁻¹ ∈ N := fun x hx g =>
    hNmap (MulAut.conj g).toMonoidHom x hx
  have hNc := hcen N hNt hNi hNn
  have hpow : ∀ x : D, x ^ p ∈ N := fun x => Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have hcom : ∀ a b : D, a * b * a⁻¹ * b⁻¹ ∈ N := fun a b =>
    Subgroup.subset_closure (Or.inr ⟨(a, b), rfl⟩)
  have hdiv : p ∣ p * (p - 1) / 2 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    refine ⟨m, ?_⟩
    have : p - 1 = m * 2 := by omega
    rw [this, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
  -- `p`-th power is multiplicative
  have hmul : ∀ a b : D, (a * b) ^ p = a ^ p * b ^ p := by
    intro a b
    let z := b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹
    have hzN : z ∈ N := hcom b⁻¹ a⁻¹
    have hz : ∀ g, z * g = g * z := fun g => (hNc z hzN g).symm
    have h1 : b * a = a * b * z := by simp only [z]; group
    have hzp : z ^ p = 1 := by
      have h2 := class_two_pow (a := a) (b := b) hz h1
      have h3 : ∀ n : ℕ, b * a ^ n = a ^ n * b * z ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have h5 : z ^ n * a = a * z ^ n := Commute.pow_left (show Commute z a from hz a) n
          calc b * a ^ (n + 1) = (b * a ^ n) * a := by rw [pow_succ, mul_assoc]
            _ = a ^ n * b * (z ^ n * a) := by rw [ihn]; simp only [mul_assoc]
            _ = a ^ n * (b * a) * z ^ n := by rw [h5]; simp only [mul_assoc]
            _ = a ^ n * a * b * (z * z ^ n) := by rw [h1]; simp only [mul_assoc]
            _ = _ := by rw [← pow_succ', ← pow_succ]
      have h4 := h3 p
      rw [hNc _ (hpow a) b] at h4
      exact (mul_eq_left.mp h4.symm)
    rw [class_two_pow hz h1 p]
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, pow_mul, hzp, one_pow, mul_one]
  have hexp : ∀ x : D, x ^ p = 1 := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range fun x => x⁻¹ * φ x) := hgen ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      change (x⁻¹ * φ x) ^ p = 1
      rw [hmul, ← map_pow, hfix N hNt hNi _ (hpow x), inv_pow, inv_mul_cancel]
    | one => exact one_pow _
    | mul a b _ _ ha hb => rw [hmul, ha, hb, one_mul]
    | inv a _ ha => rw [inv_pow, ha, inv_one]
  by_cases hab : ∀ a b : D, a * b = b * a
  · obtain ⟨k, hk, hc⟩ := ea_card hp hE ⊤ (fun a _ b _ => hab a b) fun a _ => hexp a
    rw [Subgroup.card_top] at hc
    exact hne (small_aut hp hr hp2 hrp hk hc φ hφ)
  push Not at hab
  obtain ⟨x, b, hxb⟩ := hab
  let Z := Subgroup.center D
  have hZm : ∀ z ∈ Z, ∀ g, g * z = z * g := fun z hz g => Subgroup.mem_center_iff.mp hz g
  have hxZ : x ∉ Z := fun h => hxb (hZm x h b).symm
  have hbig : ∀ T : Set D, (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) →
      ∃ k ≤ 2, Nat.card (Subgroup.closure T) = p ^ k := by
    intro T hT
    refine ea_card hp hE _ ?_ fun a _ => hexp a
    intro a ha b hb
    have := Subgroup.isMulCommutative_closure hT
    exact congrArg Subtype.val (this.is_comm.comm (⟨a, ha⟩ : Subgroup.closure T) ⟨b, hb⟩)
  let E := Subgroup.closure ((Z : Set D) ∪ {x})
  have hZE : Z ≤ E := fun z hz => Subgroup.subset_closure (Or.inl hz)
  have hxE : x ∈ E := Subgroup.subset_closure (Or.inr rfl)
  obtain ⟨k, hk, hkE⟩ := hbig ((Z : Set D) ∪ {x}) (by
    rintro a (ha | rfl) b (hb | rfl)
    · exact hZm b hb a
    · exact (hZm a ha _).symm
    · exact hZm b hb _
    · rfl)
  have hkE' : Nat.card E = p ^ k := hkE
  have hZpos : 1 < Nat.card Z := by
    have := hD.center_nontrivial
    exact Finite.one_lt_card
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (hD.to_subgroup Z)
  have hj1 : j ≠ 0 := by rintro rfl; rw [hj] at hZpos; simp at hZpos
  have hjk : j < k := by
    have h1 : Nat.card Z < Nat.card E := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le hZE) fun h => hxZ ?_
      rw [Subgroup.eq_of_le_of_card_ge hZE h.ge]
      exact hxE
    rw [hj, hkE'] at h1
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h1
  have hj' : j = 1 := by omega
  have hk' : k = 2 := by omega
  subst hj' hk'
  have hCE : Subgroup.centralizer {x} ≤ E := by
    intro w hw
    have hw' := Subgroup.mem_centralizer_singleton_iff.mp hw
    let E' := Subgroup.closure ((Z : Set D) ∪ {x, w})
    obtain ⟨m, hm, hmE⟩ := hbig ((Z : Set D) ∪ {x, w}) (by
      rintro a (ha | rfl | rfl) b (hb | rfl | rfl)
      · exact hZm b hb a
      · exact (hZm a ha _).symm
      · exact (hZm a ha _).symm
      · exact hZm b hb _
      · rfl
      · exact hw'.symm
      · exact hZm b hb _
      · exact hw'
      · rfl)
    have hEE : E ≤ E' := Subgroup.closure_mono (by
      rintro a (ha | rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl))
    have : E = E' := Subgroup.eq_of_le_of_card_ge hEE (by
      rw [hkE']
      exact hmE.le.trans (Nat.pow_le_pow_right hp.pos hm))
    rw [this]
    exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have hNZ : N ≤ Z := fun z hz => Subgroup.mem_center_iff.mpr (hNc z hz)
  let f : D →* Z := MonoidHom.mk' (fun d => ⟨d * x * d⁻¹ * x⁻¹, hNZ (hcom d x)⟩) (by
    intro a b
    apply Subtype.ext
    change a * b * x * (a * b)⁻¹ * x⁻¹ = a * x * a⁻¹ * x⁻¹ * (b * x * b⁻¹ * x⁻¹)
    have h1 := hNc _ (hcom b x) (a * x * a⁻¹ * x⁻¹)
    have h2 := hNc _ (hcom b x) a
    rw [h1]
    calc a * b * x * (a * b)⁻¹ * x⁻¹ = (a * (b * x * b⁻¹ * x⁻¹)) * (x * a⁻¹ * x⁻¹) := by group
      _ = _ := by rw [h2]; group)
  have hker : f.ker ≤ E := by
    intro d hd
    apply hCE
    have h1 : d * x * d⁻¹ * x⁻¹ = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hd)
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by
      have h2 := mul_inv_eq_one.mp h1
      exact mul_inv_eq_iff_eq_mul.mp h2)
  have hcD : Nat.card D ≤ p ^ 3 := by
    have h1 := f.ker.index_mul_card
    rw [Subgroup.index_ker] at h1
    have h2 : Nat.card f.range ≤ p := by
      have := Subgroup.card_le_card_group f.range
      rwa [hj, pow_one] at this
    have h3 : Nat.card f.ker ≤ p ^ 2 := hkE' ▸ Subgroup.card_le_of_le hker
    calc Nat.card D = Nat.card f.range * Nat.card f.ker := h1.symm
      _ ≤ p * p ^ 2 := Nat.mul_le_mul h2 h3
      _ = p ^ 3 := by ring
  have hZi : ∀ z ∈ Z, φ z ∈ Z := by
    intro z hz
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨g, rfl⟩ := φ.surjective g
    rw [← map_mul, ← map_mul, hZm z hz g]
  have hZt : Z ≠ ⊤ := fun h => hxZ (h ▸ Subgroup.mem_top x)
  have hmapZ : Z.map φ.toMonoidHom = Z := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hZi z hz
    · rw [Subgroup.card_map_of_injective φ.injective]
  let ψ : MulAut (D ⧸ Z) := QuotientGroup.congr Z Z φ hmapZ
  have hψ : ∀ d : D, ψ (d : D ⧸ Z) = ((φ d : D) : D ⧸ Z) := fun d => rfl
  have hψk : ∀ (k : ℕ) (d : D), (ψ ^ k) (d : D ⧸ Z) = (((φ ^ k) d : D) : D ⧸ Z) := by
    intro k
    induction k with
    | zero => intro d; simp
    | succ k ihk =>
      intro d
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ihk, hψ]
  obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp (hD.to_quotient Z)
  have hi2 : i ≤ 2 := by
    have h1 := Z.index_mul_card
    change Nat.card (D ⧸ Z) * Nat.card Z = _ at h1
    rw [hi, hj, ← pow_add] at h1
    rw [← h1] at hcD
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcD
    omega
  have hψ1 : ψ = 1 := small_aut hp hr hp2 hrp hi2 hi ψ (by
    ext d
    induction d using QuotientGroup.induction_on with
    | H d => rw [hψk, hφ]; rfl)
  refine hne (MulEquiv.ext fun d => hstep d ?_)
  refine hfix Z hZt hZi _ ?_
  have h1 := hψ d
  rw [hψ1] at h1
  exact QuotientGroup.eq.mp h1

/-- Normalizers grow in `p`-groups. -/
theorem norm_grow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) {T P : Subgroup G} (hP : IsPGroup p P) (hTP : T ≤ P)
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

/-- If `N(D) / C(D)` is a `p`-group and `K ≤ N(D)` has index prime to `p`, then
`N(D) = K C(D)`. -/
theorem split_norm {G : Type*} [Group G] [Finite G] {p j : ℕ} (hp : p.Prime) {D K : Subgroup G}
    (hj : (centralizer (D : Set G)).relIndex (normalizer (D : Set G)) = p ^ j)
    (hKp : ¬ p ∣ K.relIndex (normalizer (D : Set G))) {g : G} (hg : g ∈ normalizer (D : Set G)) :
    ∃ k ∈ K, ∃ c ∈ centralizer (D : Set G), k * c = g := by
  let N := normalizer (D : Set G)
  let C' := (centralizer (D : Set G)).subgroupOf N
  let K' := K.subgroupOf N
  have hn : C'.Normal := by
    have h : D.normalizerMonoidHom.ker = C' := D.normalizerMonoidHom_ker
    rw [← h]; infer_instance
  have h1 : (K' ⊔ C').index ∣ p ^ j := hj ▸ Subgroup.index_dvd_of_le le_sup_right
  have h2 : (K' ⊔ C').index ∣ K'.index := Subgroup.index_dvd_of_le le_sup_left
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp h1
  have hi0 : i = 0 := by
    by_contra h
    exact hKp (((dvd_pow_self p h).trans hi.symm.dvd).trans h2)
  rw [hi0, pow_zero, Subgroup.index_eq_one] at hi
  have hm : (⟨g, hg⟩ : N) ∈ K' ⊔ C' := hi ▸ Subgroup.mem_top _
  obtain ⟨k, hk, c, hc, hkc⟩ := Subgroup.mem_sup_of_normal_right.mp hm
  exact ⟨k, hk, c, hc, congrArg Subtype.val hkc⟩

/-- Two `p`-subgroups of `N(D)` lie in a common `p`-subgroup after conjugation by an element of
`C(D)`. -/
theorem join_conj {G : Type*} [Group G] [Finite G] {p j : ℕ} (hp : p.Prime) {D A B : Subgroup G}
    (hj : (centralizer (D : Set G)).relIndex (normalizer (D : Set G)) = p ^ j)
    (hA : A ≤ normalizer (D : Set G)) (hB : B ≤ normalizer (D : Set G)) (hAp : IsPGroup p A)
    (hBp : IsPGroup p B) : ∃ c ∈ centralizer (D : Set G), ∃ T : Subgroup G, IsPGroup p T ∧
      A ≤ T ∧ ∀ b ∈ B, c * b * c⁻¹ ∈ T := by
  have : Fact p.Prime := ⟨hp⟩
  let N := normalizer (D : Set G)
  obtain ⟨S, hS⟩ := (hAp.comap_of_injective N.subtype N.subtype_injective).exists_le_sylow
  obtain ⟨T, hT⟩ := (hBp.comap_of_injective N.subtype N.subtype_injective).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N T S
  let K : Subgroup G := (S : Subgroup N).map N.subtype
  have hKN : K.subgroupOf N = S := Subgroup.comap_map_eq_self_of_injective N.subtype_injective _
  have hKp : ¬ p ∣ K.relIndex N := by
    change ¬ p ∣ (K.subgroupOf N).index
    rw [hKN]; exact S.not_dvd_index
  obtain ⟨k, hk, c, hc, hkc⟩ := split_norm hp hj hKp g.2
  refine ⟨c, hc, K, S.isPGroup'.map _, fun a ha => ⟨⟨a, hA ha⟩, hS ha, rfl⟩, fun b hb => ?_⟩
  have h1 : g * ⟨b, hB hb⟩ * g⁻¹ ∈ (S : Subgroup N) := by
    rw [← hg]
    exact ⟨⟨b, hB hb⟩, hT hb, rfl⟩
  have h2 : (g : G) * b * (g : G)⁻¹ ∈ K := ⟨_, h1, rfl⟩
  have h3 := K.mul_mem (K.mul_mem (K.inv_mem hk) h2) hk
  rw [← hkc] at h3
  convert h3 using 1
  group

/-- Two Sylow subgroups are conjugate by an element that centralizes their intersection, if
`N(D) / C(D)` is a `p`-group for each `p`-subgroup `D`. -/
theorem syl_conj {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hN : ∀ D : Subgroup G, IsPGroup p D →
      ∃ j, (centralizer (D : Set G)).relIndex (normalizer (D : Set G)) = p ^ j) :
    ∀ n : ℕ, ∀ P Q : Sylow p G, Nat.card G - Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) = n →
      ∃ c ∈ centralizer (((P : Subgroup G) ⊓ Q : Subgroup G) : Set G), c • P = Q := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro P Q hn
  by_cases hPQ : P = Q
  · exact ⟨1, Subgroup.one_mem _, by rw [one_smul, hPQ]⟩
  set D : Subgroup G := (P : Subgroup G) ⊓ Q with hD
  have hDP : D ≠ P := fun h => hPQ (Sylow.ext
    (P.is_maximal' Q.isPGroup' (h ▸ inf_le_right : (P : Subgroup G) ≤ Q))).symm
  have hDQ : D ≠ Q := fun h => hPQ (Sylow.ext
    (Q.is_maximal' P.isPGroup' (h ▸ inf_le_left : (Q : Subgroup G) ≤ P)))
  obtain ⟨A, hDA, hAP, hAN, hAc⟩ := norm_grow hp P.isPGroup' inf_le_left hDP
  obtain ⟨B, hDB, hBQ, hBN, hBc⟩ := norm_grow hp Q.isPGroup' inf_le_right hDQ
  obtain ⟨j, hj⟩ := hN D (P.isPGroup'.to_le inf_le_left)
  obtain ⟨c, hc, T, hT, hAT, hBT⟩ := join_conj hp hj hAN hBN (P.isPGroup'.to_le hAP)
    (Q.isPGroup'.to_le hBQ)
  obtain ⟨P1, hP1⟩ := hT.exists_le_sylow
  have hle : ∀ H : Subgroup G, Nat.card H ≤ Nat.card G := fun H => Subgroup.card_le_card_group H
  have hc1 : Nat.card D < Nat.card ((P : Subgroup G) ⊓ P1 : Subgroup G) :=
    hAc.trans_le (Subgroup.card_le_of_le (le_inf hAP (hAT.trans hP1)))
  have hBm : B.map (MulAut.conj c).toMonoidHom ≤ (P1 : Subgroup G) ⊓ (c • Q : Sylow p G) := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨hP1 (hBT b hb), ⟨b, hBQ hb, rfl⟩⟩
  have hc2 : Nat.card D < Nat.card ((P1 : Subgroup G) ⊓ (c • Q : Sylow p G) : Subgroup G) := by
    refine hBc.trans_le ?_
    rw [← Subgroup.card_map_of_injective (f := (MulAut.conj c).toMonoidHom) (K := B)
      (MulAut.conj c).injective]
    exact Subgroup.card_le_of_le hBm
  obtain ⟨a, ha, haP⟩ := ih _ (by have := hle ((P : Subgroup G) ⊓ P1); omega) P P1 rfl
  obtain ⟨b, hb, hbP⟩ := ih _ (by
    have := hle ((P1 : Subgroup G) ⊓ (c • Q : Sylow p G)); omega) P1 (c • Q) rfl
  have haD : a ∈ centralizer (D : Set G) :=
    Subgroup.centralizer_le (le_inf inf_le_left (hDA.trans (hAT.trans hP1)) : D ≤ _) ha
  have hbD : b ∈ centralizer (D : Set G) := by
    refine Subgroup.centralizer_le (?_ : D ≤ _) hb
    intro d hd
    refine hBm ⟨d, hDB hd, ?_⟩
    change c * d * c⁻¹ = d
    rw [← Subgroup.mem_centralizer_iff.mp hc d hd, mul_inv_cancel_right]
  refine ⟨c⁻¹ * b * a, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) hbD) haD, ?_⟩
  rw [mul_smul, mul_smul, haP, hbP, inv_smul_smul]

/-- Under the same condition a Sylow subgroup controls its own fusion. -/
theorem fusion {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hN : ∀ D : Subgroup G, IsPGroup p D →
      ∃ j, (centralizer (D : Set G)).relIndex (normalizer (D : Set G)) = p ^ j)
    (P : Sylow p G) {x g : G} (hx : x ∈ P) (hg : g * x * g⁻¹ ∈ P) :
    ∃ u ∈ P, g * x * g⁻¹ = u * x * u⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hxQ : x ∈ (g⁻¹ • P : Sylow p G) := by
    refine ⟨g * x * g⁻¹, hg, ?_⟩
    change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x
    group
  obtain ⟨c, hc, hcP⟩ := syl_conj hp hN _ P (g⁻¹ • P) rfl
  have hcx := Subgroup.mem_centralizer_iff.mp hc x ⟨hx, hxQ⟩
  have hgc : g * c ∈ normalizer ((P : Subgroup G) : Set G) := by
    refine Sylow.smul_eq_iff_mem_normalizer.mp ?_
    rw [mul_smul, hcP, smul_inv_smul]
  obtain ⟨j, hj⟩ := hN P P.isPGroup'
  have hPp : ¬ p ∣ (P : Subgroup G).relIndex (normalizer ((P : Subgroup G) : Set G)) := fun h =>
    P.not_dvd_index (h.trans (Subgroup.relIndex_dvd_index_of_le Subgroup.le_normalizer))
  obtain ⟨u, hu, v, hv, huv⟩ := split_norm hp hj hPp hgc
  refine ⟨u, hu, ?_⟩
  have hvx := Subgroup.mem_centralizer_iff.mp hv x hx
  calc g * x * g⁻¹ = g * (x * c) * c⁻¹ * g⁻¹ := by group
    _ = (g * c) * x * (g * c)⁻¹ := by rw [hcx]; group
    _ = u * (v * x) * v⁻¹ * u⁻¹ := by rw [← huv]; group
    _ = u * x * u⁻¹ := by rw [← hvx]; group

/-- Frobenius: in a nonabelian simple group whose order is divisible by `p`, some `p`-subgroup
`D` has `N(D) / C(D)` not a `p`-group. -/
theorem frob_transfer {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G)
    (hN : ∀ D : Subgroup G, IsPGroup p D →
      ∃ j, (centralizer (D : Set G)).relIndex (normalizer (D : Set G)) = p ^ j) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  let φ : (P : Subgroup G) →* Abelianization P := Abelianization.of
  have htr : ∀ x : G, MonoidHom.transfer φ x = 1 := by
    intro x
    rcases (inferInstance : (MonoidHom.transfer φ).ker.Normal).eq_bot_or_eq_top with h | h
    · refine absurd ⟨⟨fun a b => ?_⟩⟩ hnc
      apply (MonoidHom.ker_eq_bot_iff _).mp h
      rw [map_mul, map_mul, mul_comm]
    · exact MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top _)
  have hφ1 : ∀ x : (P : Subgroup G), φ x = 1 := by
    intro x
    have h1 := htr x
    let _ := Fintype.ofFinite (G ⧸ (P : Subgroup G))
    let _ := Fintype.ofFinite
      (Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G)) (G ⧸ (P : Subgroup G))))
    rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot] at h1
    have h2 : ∀ q : Quotient (MulAction.orbitRel (Subgroup.zpowers (x : G))
        (G ⧸ (P : Subgroup G))),
        φ ⟨q.out.out⁻¹ * (x : G) ^ Function.minimalPeriod (((x : G)) • ·) q.out * q.out.out,
          QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) x q.out⟩ =
        φ x ^ Function.minimalPeriod (((x : G)) • ·) q.out := by
      intro q
      have hm := QuotientGroup.out_conj_pow_minimalPeriod_mem (P : Subgroup G) (x : G) q.out
      obtain ⟨u, hu, h⟩ := fusion hp hN P (x := (x : G) ^
        Function.minimalPeriod (((x : G)) • ·) q.out) (g := q.out.out⁻¹)
        (Subgroup.pow_mem _ x.2 _) (by rwa [inv_inv])
      rw [inv_inv] at h
      have h3 : (⟨_, hm⟩ : (P : Subgroup G)) =
          ⟨u, hu⟩ * x ^ Function.minimalPeriod (((x : G)) • ·) q.out * (⟨u, hu⟩)⁻¹ :=
        Subtype.ext h
      rw [h3, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left, map_pow]
    rw [Finset.prod_congr rfl fun q _ => h2 q, Finset.prod_pow_eq_pow_sum,
      ← Subgroup.index_eq_sum_minimalPeriod] at h1
    obtain ⟨j, hj⟩ := P.isPGroup' x
    have hc : Nat.Coprime (P : Subgroup G).index (p ^ j) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr P.not_dvd_index).symm
    have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1)
      (orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hj, map_one]))
    rw [hc.gcd_eq_one] at h4
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
  have hcom : commutator (P : Subgroup G) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (QuotientGroup.eq_one_iff x).mp (hφ1 x)
  have hnt : Nontrivial (P : Subgroup G) := by
    have h1 : p ∣ Nat.card (P : Subgroup G) := P.dvd_card_of_dvd_card hd
    exact Finite.one_lt_card_iff_nontrivial.mp
      (hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos h1))
  have hnil : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
  have hsol : Group.IsSolvable (P : Subgroup G) := inferInstance
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (P : Subgroup G)).ne hcom

/-- Elementary abelian subgroups of order `q ^ 3` pass up from a subgroup. -/
theorem no_ea_sub {S : Type} [Group S] {q : ℕ}
    (hno : ¬ ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ q = 1) ∧
      Nat.card E = q ^ 3) (D : Subgroup S) :
    ∀ E : Subgroup D, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ q = 1) →
      Nat.card E ≠ q ^ 3 := by
  intro E h1 h2 h3
  refine hno ⟨E.map D.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (h1 a ha b hb)
  · rintro _ ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (h2 a ha)
  · rw [Subgroup.card_map_of_injective D.subtype_injective, h3]

/-- If `q` is odd and there is no elementary abelian subgroup of order `q ^ 3`, then each prime
divisor of `|N(D) : C(D)|`, `D` a `q`-subgroup, is at most `q`. -/
theorem small_primes {S : Type} [Group S] [Finite S] {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hno : ¬ ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ q = 1) ∧
      Nat.card E = q ^ 3) (D : Subgroup S) (hD : IsPGroup q D) (r : ℕ) (hr : r.Prime)
    (hrd : r ∣ (centralizer (D : Set S)).relIndex (normalizer (D : Set S))) : r ≤ q := by
  by_contra hlt
  push Not at hlt
  have : Fact r.Prime := ⟨hr⟩
  let f := D.normalizerMonoidHom
  have hcard : Nat.card f.range =
      (centralizer (D : Set S)).relIndex (normalizer (D : Set S)) := by
    rw [← Subgroup.index_ker, D.normalizerMonoidHom_ker]; rfl
  rw [← hcard] at hrd
  obtain ⟨φ, hφ⟩ := exists_prime_orderOf_dvd_card' (G := f.range) r hrd
  rw [← Subgroup.orderOf_coe] at hφ
  have h1 := aut_trivial hq hr hq2 hlt _ D rfl hD (no_ea_sub hno D) φ
    (hφ ▸ pow_orderOf_eq_one _)
  rw [h1, orderOf_one] at hφ
  exact hr.one_lt.ne hφ

/-- In a finite nonabelian simple group, for each prime `q` dividing the order some `q`-subgroup
`D` has a prime divisor `r ≠ q` of `|N(D) : C(D)|`. -/
theorem bad_prime {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {q : ℕ} (hq : q.Prime) (hd : q ∣ Nat.card S) :
    ∃ D : Subgroup S, IsPGroup q D ∧ ∃ r, r.Prime ∧ r ≠ q ∧
      r ∣ (centralizer (D : Set S)).relIndex (normalizer (D : Set S)) := by
  by_contra hno
  push Not at hno
  refine frob_transfer hnc hq hd fun D hD => ?_
  have hpos : (centralizer (D : Set S)).relIndex (normalizer (D : Set S)) ≠ 0 :=
    (Subgroup.index_ne_zero_of_finite :
      ((centralizer (D : Set S)).subgroupOf (normalizer (D : Set S))).index ≠ 0)
  exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hpos fun {r} hr hrd => by
    by_contra hrq
    exact hno D hD r hr hrq hrd⟩

/-- In a finite nonabelian simple group of odd order the smallest prime divisor `p` of the order
has an elementary abelian subgroup of order `p ^ 3`. -/
theorem rank_three {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hodd : Odd (Nat.card S)) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ Nat.card S) (hmin : ∀ q, q.Prime → q ∣ Nat.card S → p ≤ q) :
    ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ p = 1) ∧
      Nat.card E = p ^ 3 := by
  by_contra hno
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  obtain ⟨D, hD, r, hr, hrp, hrd⟩ := bad_prime hnc hp hd
  have h1 := small_primes hp hp2 hno D hD r hr hrd
  have hrS : r ∣ Nat.card S := hrd.trans ((Subgroup.index_dvd_card
    (H := (centralizer (D : Set S)).subgroupOf (normalizer (D : Set S)))).trans
      (Subgroup.card_subgroup_dvd_card _))
  have h2 := hmin r hr hrS
  omega

/-- **All primes have rank three.** A finite nonabelian simple group of odd order with solvable
proper subgroups, in which each prime divisor `p` of the order has an elementary abelian
subgroup of order `p ^ 3`, has nilpotent centralizers of elements of prime order. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∀ p, p.Prime → p ∣ Nat.card S → ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
    (∀ a ∈ E, a ^ p = 1) ∧ Nat.card E = p ^ 3) →
  ¬ ∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})

/-- **Some prime of rank at most two.** The same group with a prime divisor `q` of the order
without an elementary abelian subgroup of order `q ^ 3` does not exist. Proved here and given:
the smallest prime divisor `p` has such a subgroup of order `p ^ 3`, so `p < q`; for each
`q`-subgroup `D` all prime divisors of `|N(D) : C(D)|` are at most `q`; for some `q`-subgroup `D`
a prime `r < q` divides `|N(D) : C(D)|`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  ∀ p q : ℕ, p.Prime → p ∣ Nat.card S → (∀ r, r.Prime → r ∣ Nat.card S → p ≤ r) →
  (∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ p = 1) ∧
    Nat.card E = p ^ 3) →
  q.Prime → q ∣ Nat.card S → p < q →
  (¬ ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ q = 1) ∧
    Nat.card E = q ^ 3) →
  (∀ D : Subgroup S, IsPGroup q D → ∀ r, r.Prime →
    r ∣ (centralizer (D : Set S)).relIndex (normalizer (D : Set S)) → r ≤ q) →
  (∃ D : Subgroup S, IsPGroup q D ∧ ∃ r, r.Prime ∧ r < q ∧
    r ∣ (centralizer (D : Set S)).relIndex (normalizer (D : Set S))) →
  ¬ ∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 S _ _ _ hodd hsol hloc
  by_cases hnc : IsMulCommutative S
  · rintro ⟨x, -, hn⟩
    letI : CommGroup S := { (inferInstance : Group S) with mul_comm := hnc.is_comm.comm }
    exact hn inferInstance
  have h1S : Nat.card S ≠ 1 := fun h => hnc (by
    have := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩)
  set p := (Nat.card S).minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime h1S
  have hpd : p ∣ Nat.card S := Nat.minFac_dvd _
  have hmin : ∀ r, r.Prime → r ∣ Nat.card S → p ≤ r := fun r hr hrd => Nat.minFac_le_of_dvd
    hr.two_le hrd
  have hE := rank_three hnc hodd hp hpd hmin
  by_cases hall : ∀ q, q.Prime → q ∣ Nat.card S → ∃ E : Subgroup S,
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ q = 1) ∧ Nat.card E = q ^ 3
  · exact h1 S hodd hsol hloc hall
  push Not at hall
  obtain ⟨q, hq, hqd, hno⟩ := hall
  have hno' : ¬ ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ q = 1) ∧
      Nat.card E = q ^ 3 := fun ⟨E, h1, h2, h3⟩ => hno E h1 h2 h3
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqd)
  have hpq : p < q := lt_of_le_of_ne (hmin q hq hqd) fun h => hno' (h ▸ hE)
  have hsmall := small_primes hq hq2 hno'
  obtain ⟨D, hD, r, hr, hrq, hrd⟩ := bad_prime hnc hq hqd
  exact h2 S hodd hsol hloc p q hp hpd hmin hE hq hqd hpq hno' hsmall
    ⟨D, hD, r, hr, lt_of_le_of_ne (hsmall D hD r hr hrd) hrq, hrd⟩

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
