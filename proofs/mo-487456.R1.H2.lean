import OMAReductions.R_mo_487456_R1
import Mathlib

/-!
Step `mo-487456.R1.H2`: a uniform size bound for the associative, noncommutative case.

An associative Moufang loop is a group, and three loop generators are three group generators.
So the step is a statement on groups `G` with three generators in which every element has
order 1, 2 or 3. The proof gives an explicit bound and does not use commutativity.

* `card_le_of_abelian_normal`: if `N` is an abelian normal subgroup of index at most `m` and `G`
  has `r` generators and exponent dividing `e`, then `|G| ≤ m * e ^ (m * r)` (Schreier's bound on
  the rank of `N`).
* No involution: `x ^ 3 = 1` for all `x`, each element commutes with its conjugates, the normal
  closure of one generator is abelian, and the quotient has one generator less (`exp3_bound`).
* Two involutions that do not commute: then no two distinct involutions commute
  (`involutions_distinct`), each involution inverts each element of order three, and the elements
  with `x ^ 3 = 1` form an abelian normal subgroup of index at most two.
* All involutions commute: they form an abelian normal subgroup `V`. An element outside `V` acts
  on `V` with `1 + g + g ^ 2 = 0`, and a computation in the ring of endomorphisms of `V`
  (`ring_key`) shows that `V` has index at most three.
-/

namespace OMA.P_mo_487456_R1_H2

open scoped IsMulCommutative

/-- An abelian normal subgroup of index at most `m` in a group with `r` generators and
exponent dividing `e` bounds the order of the group. -/
theorem card_le_of_abelian_normal {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (e : ℕ) (he : 0 < e) (h6 : ∀ x : G, x ^ e = 1)
    (r m : ℕ) (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (hr : S.card ≤ r)
    (hfin : Finite (G ⧸ N)) (hm : Nat.card (G ⧸ N) ≤ m) :
    Finite G ∧ Nat.card G ≤ m * e ^ (m * r) := by
  have : Group.FG G := ⟨⟨S, hS⟩⟩
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : IsMulCommutative N := IsMulCommutative.of_setLike_mul_comm hN
  have hidx : N.index ≤ m := by rw [Subgroup.index_eq_card]; exact hm
  have hrankG : Group.rank G ≤ r := (Group.rank_le hS).trans hr
  have hrank : Group.rank N ≤ N.index * Group.rank G := Subgroup.rank_le_index_mul_rank N
  have hdvd : Nat.card N ∣ e ^ Group.rank N :=
    card_dvd_exponent_pow_rank' N (fun g => Subtype.ext (by simpa using h6 g))
  have hpos : 0 < e ^ Group.rank N := Nat.pow_pos he
  have hNle : Nat.card N ≤ e ^ (m * r) :=
    (Nat.le_of_dvd hpos hdvd).trans (Nat.pow_le_pow_right he
      (hrank.trans (Nat.mul_le_mul hidx hrankG)))
  have hNpos : Nat.card N ≠ 0 := fun h0 => by
    rw [h0] at hdvd
    exact hpos.ne' (Nat.eq_zero_of_zero_dvd hdvd)
  have hmul : Nat.card N * N.index = Nat.card G := Subgroup.card_mul_index N
  have hG0 : Nat.card G ≠ 0 := by
    rw [← hmul]
    exact Nat.mul_ne_zero hNpos Subgroup.FiniteIndex.index_ne_zero
  refine ⟨Nat.finite_of_card_ne_zero hG0, ?_⟩
  rw [← hmul, Nat.mul_comm]
  exact Nat.mul_le_mul hidx hNle

/-- Coset representatives bound the order of a quotient. -/
theorem quotient_card_le {G : Type} [Group G] (N : Subgroup G) [N.Normal] (k : ℕ)
    (f : Fin k → G) (hf : ∀ g : G, ∃ i, (f i)⁻¹ * g ∈ N) :
    Finite (G ⧸ N) ∧ Nat.card (G ⧸ N) ≤ k := by
  have hsurj : Function.Surjective (fun i => (f i : G ⧸ N)) := by
    intro q
    refine QuotientGroup.induction_on q (fun g => ?_)
    obtain ⟨i, hi⟩ := hf g
    exact ⟨i, QuotientGroup.eq.mpr hi⟩
  have hfin : Finite (G ⧸ N) := Finite.of_surjective _ hsurj
  refine ⟨hfin, ?_⟩
  have h := Nat.card_le_card_of_surjective _ hsurj
  simpa using h

section Exponent3

variable {G : Type} [Group G]

theorem mul3_eq_one {z : G} (h : z ^ 3 = 1) : z * z * z = 1 := by
  rw [← pow_two, ← pow_succ]
  exact h

theorem mul_self_of_sq {s : G} (hs : s ^ 2 = 1) : s * s = 1 := by
  rw [← pow_two, hs]

/-- In a group of exponent three every element commutes with its conjugates. -/
theorem conj_comm_of_exp3 (h3 : ∀ x : G, x ^ 3 = 1) (x y : G) :
    x * (y * x * y⁻¹) = y * x * y⁻¹ * x := by
  have h1 : x * y * x = y⁻¹ * x⁻¹ * y⁻¹ := by
    have e : x * y * x = y⁻¹ * (y * x * (y * x) * (y * x)) * x⁻¹ * y⁻¹ := by group
    rw [e, mul3_eq_one (h3 (y * x))]
    group
  have h2 : x * y⁻¹ * x = y * x⁻¹ * y := by
    have e : x * y⁻¹ * x = y * (y⁻¹ * x * (y⁻¹ * x) * (y⁻¹ * x)) * x⁻¹ * y := by group
    rw [e, mul3_eq_one (h3 (y⁻¹ * x))]
    group
  have hy : y⁻¹ * x⁻¹ * (y⁻¹ * y⁻¹) = y * (y * x⁻¹ * y) := by
    have e : y⁻¹ * x⁻¹ * (y⁻¹ * y⁻¹) =
        (y * y * y)⁻¹ * (y * (y * x⁻¹ * y)) * (y * y * y)⁻¹ := by group
    rw [e, mul3_eq_one (h3 y)]
    group
  calc x * (y * x * y⁻¹) = (x * y * x) * y⁻¹ := by group
    _ = y⁻¹ * x⁻¹ * (y⁻¹ * y⁻¹) := by rw [h1]; group
    _ = y * (y * x⁻¹ * y) := hy
    _ = y * (x * y⁻¹ * x) := by rw [h2]
    _ = y * x * y⁻¹ * x := by group

end Exponent3

/-- The bound for exponent three and `n` generators. -/
def bnd : ℕ → ℕ
  | 0 => 1
  | n + 1 => bnd n * 3 ^ (bnd n * (n + 1))

theorem exp3_bound : ∀ (n : ℕ) (G : Type) [Group G], (∀ x : G, x ^ 3 = 1) →
    ∀ S : Finset G, S.card ≤ n → Subgroup.closure (S : Set G) = ⊤ →
    Finite G ∧ Nat.card G ≤ bnd n := by
  intro n
  induction n with
  | zero =>
    intro G _ _ S hS hcl
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    have hsub : Subsingleton G := by
      have h (g : G) : g = 1 := by
        have hg : g ∈ Subgroup.closure (S : Set G) := hcl ▸ Subgroup.mem_top g
        rw [hS0, Finset.coe_empty, Subgroup.closure_empty] at hg
        exact Subgroup.mem_bot.mp hg
      exact ⟨fun a b => by rw [h a, h b]⟩
    exact ⟨inferInstance, Finite.card_le_one_iff_subsingleton.mpr hsub⟩
  | succ n ih =>
    intro G _ h3 S hS hcl
    classical
    rcases S.eq_empty_or_nonempty with hS0 | ⟨a, ha⟩
    · obtain ⟨hf, hc⟩ := ih G h3 S (by simp [hS0]) hcl
      exact ⟨hf, hc.trans (Nat.le_mul_of_pos_right _ (by positivity))⟩
    · have hNcomm : ∀ x ∈ Subgroup.normalClosure ({a} : Set G),
          ∀ y ∈ Subgroup.normalClosure ({a} : Set G), x * y = y * x := by
        have hk : ∀ x ∈ Group.conjugatesOfSet ({a} : Set G),
            ∀ y ∈ Group.conjugatesOfSet ({a} : Set G), x * y = y * x := by
          intro x hx y hy
          rw [Group.mem_conjugatesOfSet_iff] at hx hy
          obtain ⟨a1, ha1, hx⟩ := hx
          obtain ⟨a2, ha2, hy⟩ := hy
          rw [Set.mem_singleton_iff] at ha1 ha2
          rw [ha1] at hx
          rw [ha2] at hy
          obtain ⟨c, rfl⟩ := isConj_iff.mp hx
          obtain ⟨d, rfl⟩ := isConj_iff.mp hy
          have key := conj_comm_of_exp3 h3 a (c⁻¹ * d)
          have e1 : c * a * c⁻¹ * (d * a * d⁻¹) =
              c * (a * (c⁻¹ * d * a * (c⁻¹ * d)⁻¹)) * c⁻¹ := by group
          have e2 : d * a * d⁻¹ * (c * a * c⁻¹) =
              c * (c⁻¹ * d * a * (c⁻¹ * d)⁻¹ * a) * c⁻¹ := by group
          rw [e1, e2, key]
        have hcomm := Subgroup.isMulCommutative_closure hk
        intro x hx y hy
        exact setLike_mul_comm (s := Subgroup.closure (Group.conjugatesOfSet ({a} : Set G))) hx hy
      have hnorm : (Subgroup.normalClosure ({a} : Set G)).Normal := Subgroup.normalClosure_normal
      have haN : a ∈ Subgroup.normalClosure ({a} : Set G) :=
        Subgroup.subset_normalClosure (Set.mem_singleton a)
      generalize Subgroup.normalClosure ({a} : Set G) = N at hNcomm hnorm haN
      have := hnorm
      have h3Q : ∀ q : G ⧸ N, q ^ 3 = 1 := by
        intro q
        refine QuotientGroup.induction_on q (fun g => ?_)
        rw [← QuotientGroup.mk_pow, h3 g]
        rfl
      have hT : ((S.erase a).image (QuotientGroup.mk' N)).card ≤ n := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem ha]
        omega
      have hTcl : Subgroup.closure
          (((S.erase a).image (QuotientGroup.mk' N) : Finset (G ⧸ N)) : Set (G ⧸ N)) = ⊤ := by
        apply top_unique
        have hmap : Subgroup.map (QuotientGroup.mk' N) (Subgroup.closure (S : Set G)) = ⊤ := by
          rw [hcl]
          exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
        rw [← hmap, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨s, hs, rfl⟩
        by_cases hsa : s = a
        · have h1 : (QuotientGroup.mk' N) s = 1 := by
            rw [hsa]
            exact (QuotientGroup.eq_one_iff a).mpr haN
          rw [h1]
          exact Subgroup.one_mem _
        · exact Subgroup.subset_closure (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hsa, hs⟩)))
      obtain ⟨hQf, hQc⟩ := ih (G ⧸ N) h3Q _ hT hTcl
      exact card_le_of_abelian_normal N hNcomm 3 (by norm_num) h3 (n + 1) (bnd n) S hcl hS hQf hQc

section Involutions

variable {G : Type} [Group G]

theorem inv_of_sq {s : G} (hs : s ^ 2 = 1) : s⁻¹ = s := by
  have e : s⁻¹ = s * (s * s)⁻¹ := by group
  rw [e, mul_self_of_sq hs, inv_one, mul_one]

theorem comm_of_sq {s t : G} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (h : (s * t) ^ 2 = 1) :
    s * t = t * s := by
  have e : s * t = (s * t * (s * t)) * (t * (t * t)⁻¹ * (s * (s * s)⁻¹)) := by group
  rw [e, mul_self_of_sq h, mul_self_of_sq ht, mul_self_of_sq hs]
  simp

/-- If `s` and `t` are involutions that do not commute, then `s` is the only nontrivial
involution that commutes with `s`. -/
theorem third_involution (hG : ∀ x : G, x ^ 2 = 1 ∨ x ^ 3 = 1) {s t u : G}
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hu : u ^ 2 = 1) (hu1 : u ≠ 1)
    (hst : s * t ≠ t * s) (hsu : s * u = u * s) : u = s := by
  have si := inv_of_sq hs
  have ti := inv_of_sq ht
  have ui := inv_of_sq hu
  have hss := mul_self_of_sq hs
  have htt := mul_self_of_sq ht
  have huu := mul_self_of_sq hu
  have hst3 : (s * t) ^ 3 = 1 := (hG (s * t)).resolve_left (fun h => hst (comm_of_sq hs ht h))
  have braid : s * t * s = t * s * t := by
    have e : s * t * s = (s * t * (s * t) * (s * t)) * (t⁻¹ * s⁻¹ * t⁻¹) := by group
    rw [e, mul3_eq_one hst3, ti, si, one_mul]
  rcases hG (t * u) with htu | htu
  · exfalso
    have htuc : Commute t u := comm_of_sq ht hu htu
    have hc : Commute (s * t) u := Commute.mul_left hsu htuc
    rcases hG (s * t * u) with hg | hg
    · rw [hc.mul_pow, hu, mul_one] at hg
      exact hst (comm_of_sq hs ht hg)
    · rw [hc.mul_pow, hst3, one_mul, pow_succ, hu, one_mul] at hg
      exact hu1 hg
  · have braid2 : u * t * u = t * u * t := by
      have e : u * t * u = t⁻¹ * (t * u * (t * u) * (t * u)) * (u⁻¹ * t⁻¹) := by group
      rw [e, mul3_eq_one htu, ui, ti, mul_one, mul_assoc]
    have hsq : (s * t * u) ^ 2 = t * (s * u) * t := by
      calc (s * t * u) ^ 2 = s * t * (u * s) * t * u := by
            rw [pow_two]
            simp only [mul_assoc]
        _ = s * t * (s * u) * t * u := by rw [hsu]
        _ = (s * t * s) * (u * t * u) := by simp only [mul_assoc]
        _ = (t * s * t) * (t * u * t) := by rw [braid, braid2]
        _ = t * s * (t * t) * u * t := by simp only [mul_assoc]
        _ = t * (s * u) * t := by
            rw [htt]
            simp only [mul_one, mul_assoc]
    rcases hG (s * t * u) with hg | hg
    · rw [hsq] at hg
      have e : s * u = t⁻¹ * (t * (s * u) * t) * t⁻¹ := by group
      have hsu1 : s * u = 1 := by
        rw [e, hg, ti, mul_one, htt]
      rw [← si]
      exact eq_inv_of_mul_eq_one_right hsu1
    · exfalso
      have hsus : s * u * s = u := by rw [hsu, mul_assoc, hss, mul_one]
      have hcube : (s * t * u) ^ 3 = u * t * s := by
        calc (s * t * u) ^ 3 = (s * t * u) ^ 2 * (s * t * u) := pow_succ _ 2
          _ = t * (s * u) * t * (s * t * u) := by rw [hsq]
          _ = t * s * u * (t * s * t) * u := by simp only [mul_assoc]
          _ = t * s * u * (s * t * s) * u := by rw [braid]
          _ = t * (s * u * s) * t * (s * u) := by simp only [mul_assoc]
          _ = t * u * t * (s * u) := by rw [hsus]
          _ = u * t * u * (u * s) := by rw [← braid2, hsu]
          _ = u * t * (u * u) * s := by simp only [mul_assoc]
          _ = u * t * s := by rw [huu, mul_one]
      rw [hcube] at hg
      have hu' : u = s * t := by
        have e : u = u * t * s * (s⁻¹ * t⁻¹) := by group
        rw [e, hg, si, ti, one_mul]
      rw [hu'] at hu
      exact hst (comm_of_sq hs ht hu)

/-- As soon as two involutions do not commute, no two distinct involutions commute. -/
theorem involutions_distinct (hG : ∀ x : G, x ^ 2 = 1 ∨ x ^ 3 = 1) {s t : G}
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (hst : s * t ≠ t * s) {u w : G}
    (hu : u ^ 2 = 1) (hu1 : u ≠ 1) (hw : w ^ 2 = 1) (hw1 : w ≠ 1)
    (hc : u * w = w * u) : u = w := by
  by_cases h : s * u = u * s
  · have e1 : u = s := third_involution hG hs ht hu hu1 hst h
    have e2 : w = s := third_involution hG hs ht hw hw1 hst (by rw [← e1]; exact hc)
    rw [e1, e2]
  · exact (third_involution hG hu hs hw hw1 (fun h' => h h'.symm) hc).symm

theorem sq_of_cube {x : G} (hx : x ^ 3 = 1) : x * x = x⁻¹ := by
  have e : x * x = (x * x * x) * x⁻¹ := by group
  rw [e, mul3_eq_one hx, one_mul]

/-- If distinct involutions never commute, each involution inverts each element of order
three. -/
theorem inverts (hG : ∀ x : G, x ^ 2 = 1 ∨ x ^ 3 = 1)
    (NC : ∀ a b : G, a ^ 2 = 1 → a ≠ 1 → b ^ 2 = 1 → b ≠ 1 → a * b = b * a → a = b)
    {t x : G} (ht : t ^ 2 = 1) (ht1 : t ≠ 1) (hx : x ^ 3 = 1) : t * x * t = x⁻¹ := by
  rcases hG (t * x) with h | h
  · have e : t * x * t = (t * x * (t * x)) * x⁻¹ := by group
    rw [e, mul_self_of_sq h, one_mul]
  · exfalso
    have ti := inv_of_sq ht
    have h1 : t * x * t = x⁻¹ * t * x⁻¹ := by
      have e : t * x * t = (t * x * (t * x) * (t * x)) * (x⁻¹ * t⁻¹ * x⁻¹) := by group
      rw [e, mul3_eq_one h, ti, one_mul]
    have h2 : t * x⁻¹ * t = x * t * x := by
      have e : t⁻¹ * x⁻¹ * t⁻¹ = x * (t * x * (t * x) * (t * x))⁻¹ * t * x := by group
      rw [mul3_eq_one h, ti, inv_one, mul_one] at e
      exact e
    have hx2 : x⁻¹ * x⁻¹ = x := by
      have e : x⁻¹ * x⁻¹ = x * (x * x * x)⁻¹ := by group
      rw [e, mul3_eq_one hx, inv_one, mul_one]
    have hx3 := sq_of_cube hx
    have hc : t * (x * t * x⁻¹) = x * t * x⁻¹ * t := by
      calc t * (x * t * x⁻¹) = (t * x * t) * x⁻¹ := by simp only [mul_assoc]
        _ = x⁻¹ * t * (x⁻¹ * x⁻¹) := by
            rw [h1]
            simp only [mul_assoc]
        _ = x⁻¹ * t * x := by rw [hx2]
        _ = (x * x) * t * x := by rw [hx3]
        _ = x * (x * t * x) := by simp only [mul_assoc]
        _ = x * (t * x⁻¹ * t) := by rw [h2]
        _ = x * t * x⁻¹ * t := by simp only [mul_assoc]
    have hc2 : (x * t * x⁻¹) ^ 2 = 1 := by rw [conj_pow, ht, mul_one, mul_inv_cancel]
    have hc1 : x * t * x⁻¹ ≠ 1 := by
      intro h0
      apply ht1
      have e : t = x⁻¹ * (x * t * x⁻¹) * x := by group
      rw [e, h0]
      group
    have heq : t = x * t * x⁻¹ := NC _ _ ht ht1 hc2 hc1 hc
    have hcomm : Commute t x := by
      have e : t * x = x * t * x⁻¹ * x := by rw [← heq]
      have e' : x * t * x⁻¹ * x = x * t := by group
      exact e.trans e'
    have ht3 : (t * x) ^ 3 = t := by
      rw [hcomm.mul_pow, hx, mul_one, pow_succ, ht, one_mul]
    exact ht1 (ht3.symm.trans h)

/-- If every involution inverts every element of order three, the elements with trivial cube
are closed under products. -/
theorem cube_mul (hG : ∀ x : G, x ^ 2 = 1 ∨ x ^ 3 = 1)
    (INV : ∀ t x : G, t ^ 2 = 1 → t ≠ 1 → x ^ 3 = 1 → t * x * t = x⁻¹)
    {x y : G} (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) : (x * y) ^ 3 = 1 := by
  rcases hG (x * y) with h | h
  · by_cases h1 : x * y = 1
    · rw [h1, one_pow]
    · exfalso
      have hx' := INV (x * y) x h h1 hx
      have hy' := INV (x * y) y h h1 hy
      have e0 : x * y * (x * y) * (x * y) =
          (x * y * x * (x * y)) * (x * y * (x * y))⁻¹ * (x * y * y * (x * y)) := by group
      rw [hx', hy', mul_self_of_sq h, inv_one, mul_one, one_mul] at e0
      have hxx := sq_of_cube hx
      have hyy := sq_of_cube hy
      have e2 : x⁻¹ * y⁻¹ = 1 := by
        have e3 : x * x * (y * y) = x * (x * y) * y := by simp only [mul_assoc]
        rw [← hxx, ← hyy, e3, e0]
        group
      exact h1 (e0.trans e2)
  · exact h

theorem cube_comm (hG : ∀ x : G, x ^ 2 = 1 ∨ x ^ 3 = 1)
    (INV : ∀ t x : G, t ^ 2 = 1 → t ≠ 1 → x ^ 3 = 1 → t * x * t = x⁻¹)
    {t : G} (ht : t ^ 2 = 1) (ht1 : t ≠ 1)
    {x y : G} (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) : x * y = y * x := by
  have hxy := cube_mul hG INV hx hy
  have a := INV t x ht ht1 hx
  have b := INV t y ht ht1 hy
  have c := INV t (x * y) ht ht1 hxy
  have e : t * (x * y) * t = (t * x * t) * (t * t)⁻¹ * (t * y * t) := by group
  rw [c, a, b, mul_self_of_sq ht, inv_one, mul_one] at e
  have e' : (x * y)⁻¹ = (y * x)⁻¹ := by rw [e, mul_inv_rev]
  exact inv_injective e'

end Involutions

section FixedPointFree

/-- The computation in a ring of characteristic two that excludes a second class of
elements of order three. -/
theorem ring_key {R : Type} [Ring R] (γ δ : R) (h2 : ∀ r : R, r + r = 0)
    (hγ : 1 + γ + γ * γ = 0) (hδ : 1 + δ + δ * δ = 0)
    (hA : 1 + γ * δ + γ * δ * (γ * δ) = 0)
    (h4 : 1 + γ * (δ * δ) + γ * (δ * δ) * (γ * (δ * δ)) = 0) : γ = 0 := by
  have hδ2 : δ * δ = -1 - δ := by
    calc δ * δ = (1 + δ + δ * δ) - 1 - δ := by abel
      _ = -1 - δ := by rw [hδ]; abel
  rw [hδ2] at h4
  have key : γ = 2 * (γ * δ) + 2 * (γ * δ * δ)
      + ((1 + γ * (-1 - δ) + γ * (-1 - δ) * (γ * (-1 - δ))) - (1 + γ + γ * γ)
          - (1 + γ * δ + γ * δ * (γ * δ)) - (1 + γ + γ * γ) * δ) * δ
      + (1 + δ + δ * δ) + γ * (1 + δ + δ * δ) - (1 + γ * δ + γ * δ * (γ * δ)) := by
    noncomm_ring
  rw [key, h4, hγ, hδ, hA]
  simp [two_mul, h2]

/-- Two maps of an elementary abelian 2-group that satisfy `1 + g + g ^ 2 = 0` together with
their product and the product with the square cannot both exist unless the group is trivial. -/
theorem fpf_contra {V : Type} [CommGroup V] (hV2 : ∀ v : V, v * v = 1) (γ δ : V → V)
    (hγm : ∀ a b, γ (a * b) = γ a * γ b) (hδm : ∀ a b, δ (a * b) = δ a * δ b)
    (hγ : ∀ v, v * γ v * γ (γ v) = 1) (hδ : ∀ v, v * δ v * δ (δ v) = 1)
    (hγδ : ∀ v, v * γ (δ v) * γ (δ (γ (δ v))) = 1)
    (h4 : ∀ v, v * γ (δ (δ v)) * γ (δ (δ (γ (δ (δ v))))) = 1) : ∀ v : V, γ v = 1 := by
  have h2 : ∀ r : AddMonoid.End (Additive V), r + r = 0 := by
    intro r
    refine AddMonoidHom.ext (fun v => ?_)
    have hv : v + v = 0 := hV2 v.toMul
    change r v + r v = 0
    rw [← map_add, hv, map_zero]
  have hg := ring_key (R := AddMonoid.End (Additive V))
    (MonoidHom.toAdditive (MonoidHom.mk' γ hγm)) (MonoidHom.toAdditive (MonoidHom.mk' δ hδm)) h2
    (AddMonoidHom.ext (fun v => hγ v.toMul)) (AddMonoidHom.ext (fun v => hδ v.toMul))
    (AddMonoidHom.ext (fun v => hγδ v.toMul)) (AddMonoidHom.ext (fun v => h4 v.toMul))
  intro v
  exact DFunLike.congr_fun hg (Additive.ofMul v)

variable {G : Type} [Group G]

/-- If all involutions commute and `V` is the subgroup they form, any two elements outside `V`
lie in the same coset or in inverse cosets. -/
theorem key_fpf (hG : ∀ x : G, x ^ 2 = 1 ∨ x ^ 3 = 1) (V : Subgroup G) [hn : V.Normal]
    (hV : ∀ x, x ∈ V ↔ x ^ 2 = 1) (hVc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    {t : G} (ht : t ∈ V) (ht1 : t ≠ 1) {x y : G} (hx : x ∉ V) (hy : y ∉ V) :
    x * y ∈ V ∨ x * y⁻¹ ∈ V := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hxy, hxy'⟩ := hcon
  have : IsMulCommutative V := IsMulCommutative.of_setLike_mul_comm hVc
  have cube : ∀ g : G, g ∉ V → g ^ 3 = 1 := fun g hg =>
    (hG g).resolve_left (fun h => hg ((hV g).mpr h))
  have hyy : y * y = y⁻¹ := sq_of_cube (cube y hy)
  have hxyy : x * (y * y) ∉ V := by rw [hyy]; exact hxy'
  have fpf : ∀ g : G, g ∉ V → ∀ v ∈ V, v * (g * v * g⁻¹) * (g * (g * v * g⁻¹) * g⁻¹) = 1 := by
    intro g hg v hv
    have hvg : v * g ∉ V := by
      intro h
      apply hg
      have e : g = v⁻¹ * (v * g) := by group
      rw [e]
      exact V.mul_mem (V.inv_mem hv) h
    have e : v * (g * v * g⁻¹) * (g * (g * v * g⁻¹) * g⁻¹) =
        (v * g * (v * g) * (v * g)) * (g * g * g)⁻¹ := by group
    rw [e, mul3_eq_one (cube _ hvg), mul3_eq_one (cube g hg), inv_one, mul_one]
  have hV2 : ∀ v : V, v * v = 1 := fun v =>
    Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_one, ← pow_two]; exact (hV v).mp v.2)
  have hconj := fpf_contra hV2
    (fun v : V => (⟨x * v * x⁻¹, hn.conj_mem v v.2 x⟩ : V))
    (fun v : V => (⟨y * v * y⁻¹, hn.conj_mem v v.2 y⟩ : V))
    (fun a b => Subtype.ext (by
      change x * (a * b) * x⁻¹ = x * a * x⁻¹ * (x * b * x⁻¹)
      group))
    (fun a b => Subtype.ext (by
      change y * (a * b) * y⁻¹ = y * a * y⁻¹ * (y * b * y⁻¹)
      group))
    (fun v => Subtype.ext (fpf x hx v v.2))
    (fun v => Subtype.ext (fpf y hy v v.2))
    (fun v => Subtype.ext (by
      have h := fpf (x * y) hxy v v.2
      have e : (v : G) * (x * (y * v * y⁻¹) * x⁻¹) *
          (x * (y * (x * (y * v * y⁻¹) * x⁻¹) * y⁻¹) * x⁻¹) =
          v * (x * y * v * (x * y)⁻¹) * (x * y * (x * y * v * (x * y)⁻¹) * (x * y)⁻¹) := by
        group
      exact e.trans h))
    (fun v => Subtype.ext (by
      have h := fpf (x * (y * y)) hxyy v v.2
      have e : (v : G) * (x * (y * (y * v * y⁻¹) * y⁻¹) * x⁻¹) *
          (x * (y * (y * (x * (y * (y * v * y⁻¹) * y⁻¹) * x⁻¹) * y⁻¹) * y⁻¹) * x⁻¹) =
          v * (x * (y * y) * v * (x * (y * y))⁻¹) *
            (x * (y * y) * (x * (y * y) * v * (x * (y * y))⁻¹) * (x * (y * y))⁻¹) := by
        group
      exact e.trans h))
  have h1 := congrArg Subtype.val (hconj ⟨t, ht⟩)
  change x * t * x⁻¹ = 1 at h1
  apply ht1
  have e : t = x⁻¹ * (x * t * x⁻¹) * x := by group
  rw [e, h1]
  group

end FixedPointFree

/-- The uniform bound. -/
def B : ℕ := bnd 3 + 2 * 6 ^ (2 * 3) + 3 * 6 ^ (3 * 3)

/-- A group with three generators in which every element has order at most three has at most
`B` elements. -/
theorem group_bound {G : Type} [Group G] (hG : ∀ x : G, x ^ 2 = 1 ∨ x ^ 3 = 1)
    (S : Finset G) (hS : S.card ≤ 3) (hcl : Subgroup.closure (S : Set G) = ⊤) :
    Finite G ∧ Nat.card G ≤ B := by
  have h6 : ∀ x : G, x ^ 6 = 1 := by
    intro x
    rcases hG x with h | h
    · rw [show 6 = 2 * 3 from rfl, pow_mul, h, one_pow]
    · rw [show 6 = 3 * 2 from rfl, pow_mul, h, one_pow]
  by_cases hinv : ∃ t : G, t ^ 2 = 1 ∧ t ≠ 1
  · obtain ⟨t, ht, ht1⟩ := hinv
    have ti := inv_of_sq ht
    by_cases hnc : ∃ s u : G, s ^ 2 = 1 ∧ u ^ 2 = 1 ∧ s * u ≠ u * s
    · obtain ⟨s, u, hs, hu, hsu⟩ := hnc
      have NC : ∀ a b : G, a ^ 2 = 1 → a ≠ 1 → b ^ 2 = 1 → b ≠ 1 → a * b = b * a → a = b :=
        fun a b ha ha1 hb hb1 hc => involutions_distinct hG hs hu hsu ha ha1 hb hb1 hc
      have INV : ∀ r x : G, r ^ 2 = 1 → r ≠ 1 → x ^ 3 = 1 → r * x * r = x⁻¹ :=
        fun r x hr hr1 hx => inverts hG NC hr hr1 hx
      obtain ⟨A, hA⟩ : ∃ A : Subgroup G, ∀ x, x ∈ A ↔ x ^ 3 = 1 :=
        ⟨{ carrier := {x | x ^ 3 = 1}
           mul_mem' := fun {a b} ha hb => cube_mul hG INV ha hb
           one_mem' := one_pow 3
           inv_mem' := fun {a} ha => by
             change (a⁻¹) ^ 3 = 1
             rw [inv_pow, ha, inv_one] }, fun x => Iff.rfl⟩
      have : A.Normal := ⟨fun n hn g => by
        rw [hA] at hn ⊢
        rw [conj_pow, hn, mul_one, mul_inv_cancel]⟩
      have hAc : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy =>
        cube_comm hG INV ht ht1 ((hA x).mp hx) ((hA y).mp hy)
      have hq := quotient_card_le A 2 ![1, t] (by
        intro g
        by_cases hg : g ∈ A
        · exact ⟨0, by simpa using hg⟩
        · refine ⟨1, ?_⟩
          have hg2 : g ^ 2 = 1 := (hG g).resolve_right (fun h => hg ((hA g).mpr h))
          have hg1 : g ≠ 1 := fun h => hg (by rw [h]; exact A.one_mem)
          change t⁻¹ * g ∈ A
          rw [ti, hA]
          rcases hG (t * g) with h | h
          · have e : t = g := NC t g ht ht1 hg2 hg1 (comm_of_sq ht hg2 h)
            rw [e, mul_self_of_sq hg2, one_pow]
          · exact h)
      obtain ⟨hf, hc⟩ := card_le_of_abelian_normal A hAc 6 (by norm_num) h6 3 2 S hcl hS hq.1 hq.2
      exact ⟨hf, hc.trans (Nat.le_add_right_of_le (Nat.le_add_left _ _))⟩
    · have hall : ∀ s u : G, s ^ 2 = 1 → u ^ 2 = 1 → s * u = u * s := by
        intro s u hs hu
        by_contra h
        exact hnc ⟨s, u, hs, hu, h⟩
      obtain ⟨V, hV⟩ : ∃ V : Subgroup G, ∀ x, x ∈ V ↔ x ^ 2 = 1 :=
        ⟨{ carrier := {x | x ^ 2 = 1}
           mul_mem' := fun {a b} ha hb => by
             change (a * b) ^ 2 = 1
             have hab : Commute a b := hall a b ha hb
             rw [hab.mul_pow, ha, hb, one_mul]
           one_mem' := one_pow 2
           inv_mem' := fun {a} ha => by
             change (a⁻¹) ^ 2 = 1
             rw [inv_pow, ha, inv_one] }, fun x => Iff.rfl⟩
      have hn : V.Normal := ⟨fun n hn g => by
        rw [hV] at hn ⊢
        rw [conj_pow, hn, mul_one, mul_inv_cancel]⟩
      have hVc : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := fun x hx y hy =>
        hall x y ((hV x).mp hx) ((hV y).mp hy)
      have htV : t ∈ V := (hV t).mpr ht
      have hq : Finite (G ⧸ V) ∧ Nat.card (G ⧸ V) ≤ 3 := by
        by_cases hx : ∃ x, x ∉ V
        · obtain ⟨x, hx⟩ := hx
          refine quotient_card_le V 3 ![1, x, x⁻¹] ?_
          intro g
          by_cases hg : g ∈ V
          · exact ⟨0, by simpa using hg⟩
          · rcases key_fpf hG V hV hVc htV ht1 hx hg with h | h
            · exact ⟨2, by simpa using h⟩
            · refine ⟨1, ?_⟩
              change x⁻¹ * g ∈ V
              have h' : (x * g⁻¹)⁻¹ ∈ V := V.inv_mem h
              rw [mul_inv_rev, inv_inv] at h'
              exact hn.mem_comm h'
        · refine quotient_card_le V 3 (fun _ => 1) (fun g => ⟨0, ?_⟩)
          rw [inv_one, one_mul]
          by_contra hg
          exact hx ⟨g, hg⟩
      obtain ⟨hf, hc⟩ := card_le_of_abelian_normal V hVc 6 (by norm_num) h6 3 3 S hcl hS hq.1 hq.2
      exact ⟨hf, hc.trans (Nat.le_add_left _ _)⟩
  · have h3 : ∀ x : G, x ^ 3 = 1 := by
      intro x
      rcases hG x with h | h
      · have hx : x = 1 := by
          by_contra hx
          exact hinv ⟨x, h, hx⟩
        rw [hx, one_pow]
      · exact h
    obtain ⟨hf, hc⟩ := exp3_bound 3 G h3 S hS hcl
    exact ⟨hf, hc.trans (Nat.le_add_right_of_le (Nat.le_add_right _ _))⟩

end OMA.P_mo_487456_R1_H2

theorem OMA.solution : OMA.R_mo_487456_R1.H2 := by
  classical
  refine ⟨OMA.P_mo_487456_R1_H2.B, ?_⟩
  intro L ml hL ha _
  obtain ⟨⟨a, b, c, hgen⟩, hord⟩ := hL
  have hinv : ∀ x : L, ∃ y : L, y * x = 1 := fun x => (ml.rightBijective x).2 1
  let _ : Group L :=
    { ml.toMulOneClass with
      mul_assoc := ha
      inv := fun x => Classical.choose (hinv x)
      inv_mul_cancel := fun x => Classical.choose_spec (hinv x) }
  have hG : ∀ x : L, x ^ 2 = 1 ∨ x ^ 3 = 1 := fun x =>
    (hord x).imp (fun h => by rw [pow_two]; exact h) (fun h => by rw [pow_succ, pow_two]; exact h)
  have hcl : Subgroup.closure ((({a, b, c} : Finset L)) : Set L) = ⊤ := by
    apply SetLike.coe_injective
    rw [Subgroup.coe_top]
    apply hgen
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · intro x y hx hy
      exact Subgroup.mul_mem _ hx hy
    · intro x y z hx hz h
      have e : y = x⁻¹ * z := by rw [← h, inv_mul_cancel_left]
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hz
    · intro x y z hy hz h
      have e : x = z * y⁻¹ := by rw [← h, mul_inv_cancel_right]
      rw [e]
      exact Subgroup.mul_mem _ hz (Subgroup.inv_mem _ hy)
  obtain ⟨hf, hc⟩ := OMA.P_mo_487456_R1_H2.group_bound hG {a, b, c} Finset.card_le_three hcl
  have := hf
  exact ⟨(Finite.equivFin L).toEmbedding.trans (Fin.castLEEmb hc)⟩
