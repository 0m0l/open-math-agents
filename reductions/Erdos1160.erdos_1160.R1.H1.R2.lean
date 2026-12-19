import OMAReductions.R_Erdos1160_erdos_1160_R1
import Mathlib

/-!
# The odd dyadic window for Erdős 1160

This reduction proves the exact number of isomorphism classes of groups of
order p*q for all primes p and q. It follows Harper and Wu's classification,
using the semidirect product and cyclic automorphism results now in Mathlib.
For the official count this settles every prime and semiprime order, including
prime squares, as well as the four small comparisons in the parent team notes.

Two tasks remain. Below exponent 3619 only orders with at least three prime
factors counted with multiplicity matter. The large odd-order bound is the
result attributed to Pantelidakis (Oxford, 2003) in the pinned problem.

Classification reference: Scott Harper and Peiran Wu, arXiv:2501.09769.
Their Apache-2.0 Lean development is https://github.com/wupr/order-p-q .
Problem reference: https://www.erdosproblems.com/1160.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R2

private theorem card_cyc (n : ℕ) [NeZero n] : Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem sylow_cards {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = p*q) (hne : p ≠ q)
    (P : Sylow p G) : Nat.card P = p := by
  rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hp.out.ne_zero hq.out.ne_zero]
  simp [hp.out.factorization, hq.out.factorization, hne]

private theorem semidirect {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {G : Type*} [Group G] [Finite G] (hpq : p < q) (hG : Nat.card G = p*q) :
    ∃ φ : (Multiplicative (ZMod p)) →* MulAut (Multiplicative (ZMod q)), Nonempty (G ≃* (Multiplicative (ZMod q)) ⋊[φ] (Multiplicative (ZMod p))) := by
  let P : Sylow p G := Classical.arbitrary _
  let Q : Sylow q G := Classical.arbitrary _
  have hP := sylow_cards hG hpq.ne P
  have hQ := sylow_cards (hG.trans (mul_comm _ _)) hpq.ne' Q
  have hidx := (Q : Subgroup G).index_mul_card
  rw [hQ, hG] at hidx
  have hidx' : (Q : Subgroup G).index = p := Nat.eq_of_mul_eq_mul_right hq.out.pos hidx
  have hdiv := Q.card_dvd_index
  rw [hidx'] at hdiv
  have hnum := (hp.out.eq_one_or_self_of_dvd _ hdiv).resolve_right (fun e => by
    have hm := card_sylow_modEq_one q G
    rw [e] at hm
    change p % q = 1 % q at hm
    rw [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hq.out.one_lt] at hm
    exact hp.out.ne_one hm)
  have : (Q : Subgroup G).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, ← Subgroup.index_eq_one]
    exact Q.card_eq_index_normalizer.symm.trans hnum
  have hco : (Q : Subgroup G).IsComplement' P := Subgroup.isComplement'_of_coprime
    (by rw [hQ, hP, hG, mul_comm]) (by rw [hQ, hP]; exact (Nat.coprime_primes hq.out hp.out).mpr hpq.ne')
  let fQ : Q ≃* (Multiplicative (ZMod q)) := mulEquivOfPrimeCardEq hQ (card_cyc q)
  let fP : P ≃* (Multiplicative (ZMod p)) := mulEquivOfPrimeCardEq hP (card_cyc p)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hco).symm.trans (SemidirectProduct.congr' fQ fP)⟩⟩

private theorem action_injective {p : ℕ} [hp : Fact p.Prime] {A : Type*} [Group A]
    {f : (Multiplicative (ZMod p)) →* A} (h : f ≠ 1) : Function.Injective f := by
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨(card_cyc p).symm ▸ hp.out⟩
  exact (f.ker_eq_bot_iff).mp (f.ker.eq_bot_or_eq_top_of_prime_card.resolve_right
    (fun e => h (MonoidHom.ker_eq_top_iff.mp e)))

private theorem same_range {p : ℕ} [hp : Fact p.Prime] {A : Type*} [Group A] [Finite A]
    [IsCyclic A] {f g : (Multiplicative (ZMod p)) →* A} (hf : f ≠ 1) (hg : g ≠ 1) : f.range = g.range := by
  classical
  let := Fintype.ofFinite A
  let roots := Finset.univ.filter (fun a : A => a ^ p = 1)
  have eq (h : (Multiplicative (ZMod p)) →* A) (hh : h ≠ 1) : (h.range : Set A).toFinset = roots := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨x,rfl⟩ : a ∈ h.range := Set.mem_toFinset.mp ha
      have hx : x ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp (by
        simpa only [card_cyc] using orderOf_dvd_natCard x)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← map_pow, hx, map_one]⟩
    · have hcard := Nat.card_congr (MonoidHom.ofInjective (action_injective hh)).toEquiv
      rw [card_cyc] at hcard
      calc
        roots.card ≤ p := IsCyclic.card_pow_eq_one_le hp.out.pos
        _ = (h.range : Set A).toFinset.card := by
          rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
          exact hcard
  exact SetLike.coe_injective (Set.toFinset_inj.mp ((eq f hf).trans (eq g hg).symm))

private theorem aut_cyclic (q : ℕ) [hq : Fact q.Prime] : IsCyclic (MulAut (Multiplicative (ZMod q))) := by
  have iso := IsCyclic.mulAutMulEquiv (G := (Multiplicative (ZMod q)))
  have : Fact (Nat.card (Multiplicative (ZMod q))).Prime := ⟨(card_cyc q).symm ▸ hq.out⟩
  exact isCyclic_of_surjective iso.symm iso.symm.surjective

private theorem action_equiv {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {f g : (Multiplicative (ZMod p)) →* MulAut (Multiplicative (ZMod q))} (hf : f ≠ 1) (hg : g ≠ 1) :
    Nonempty ((Multiplicative (ZMod q)) ⋊[f] (Multiplicative (ZMod p)) ≃* (Multiplicative (ZMod q)) ⋊[g] (Multiplicative (ZMod p))) := by
  have := aut_cyclic q
  let e := (MonoidHom.ofInjective (action_injective hf)).trans
    ((MulEquiv.subgroupCongr (same_range hf hg)).trans (MonoidHom.ofInjective (action_injective hg)).symm)
  have he (x : (Multiplicative (ZMod p))) : g (e x) = f x := by
    simp [e, MonoidHom.apply_ofInjective_symm, MonoidHom.ofInjective_apply]
  exact ⟨SemidirectProduct.congr (MulEquiv.refl _) e (by intro x; rw [he]; rfl)⟩

private theorem action_nontrivial {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {G : Type*} [Group G] [Finite G] (hpq : p < q)
    {f : (Multiplicative (ZMod p)) →* MulAut (Multiplicative (ZMod q))} (e : G ≃* (Multiplicative (ZMod q)) ⋊[f] (Multiplicative (ZMod p))) (hc : ¬ IsCyclic G) : f ≠ 1 := by
  intro h
  subst f
  have cop : (Nat.card (Multiplicative (ZMod q))).Coprime (Nat.card (Multiplicative (ZMod p))) := by
    rw [card_cyc, card_cyc]
    exact (Nat.coprime_primes hq.out hp.out).mpr hpq.ne'
  have : IsCyclic ((Multiplicative (ZMod q)) × (Multiplicative (ZMod p))) := Group.isCyclic_prod_iff.mpr ⟨inferInstance,inferInstance,cop⟩
  let u := e.trans SemidirectProduct.mulEquivProd
  exact hc (isCyclic_of_surjective u.symm u.symm.surjective)

theorem noncyclic_equiv_of_lt {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p < q)
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : Nat.card G = p*q) (hH : Nat.card H = p*q) (ncG : ¬IsCyclic G) (ncH : ¬IsCyclic H) :
    Nonempty (G ≃* H) := by
  obtain ⟨f,⟨ef⟩⟩ := semidirect hpq hG
  obtain ⟨g,⟨eg⟩⟩ := semidirect hpq hH
  obtain ⟨u⟩ := action_equiv (action_nontrivial hpq ef ncG) (action_nontrivial hpq eg ncH)
  exact ⟨ef.trans (u.trans eg.symm)⟩

private theorem prime_square_model {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = p^2) (hn : ¬IsCyclic G) :
    Nonempty (G ≃* (Multiplicative (ZMod p)) × (Multiplicative (ZMod p))) := by
  have : Nontrivial G := (Finite.one_lt_card_iff_nontrivial).mp (by rw [hG]; exact one_lt_pow₀ hp.out.one_lt (by decide))
  have ord (x : G) (hx : x ≠ 1) : orderOf x = p := by
    have hd := orderOf_dvd_natCard x
    rw [hG] at hd
    obtain ⟨e,he,h⟩ := (Nat.dvd_prime_pow hp.out).mp hd
    interval_cases e
    · exact (hx (orderOf_eq_one_iff.mp (by simpa using h))).elim
    · simpa using h
    · exact (hn (isCyclic_of_orderOf_eq_card x (h.trans hG.symm))).elim
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  let P := Subgroup.zpowers x
  have hP : Nat.card P = p := (Nat.card_zpowers x).trans (ord x hx)
  obtain ⟨y,hy⟩ : ∃ y : G, y ∉ P := by
    by_contra! h
    exact hn ⟨x,h⟩
  let Q := Subgroup.zpowers y
  have hy1 : y ≠ 1 := fun e => hy (e ▸ P.one_mem)
  have hQ : Nat.card Q = p := (Nat.card_zpowers y).trans (ord y hy1)
  have inf_eq : P ⊓ Q = (⊥ : Subgroup G) := by
    rw [Subgroup.eq_bot_iff_card]
    have hd : Nat.card (P ⊓ Q : Subgroup G) ∣ p := hP ▸ Subgroup.card_dvd_of_le inf_le_left
    apply (hp.out.eq_one_or_self_of_dvd _ hd).resolve_right
    intro eq
    have hPQ : P ⊓ Q = Q := Subgroup.eq_of_le_of_card_ge inf_le_right (le_of_eq (hQ.trans eq.symm))
    exact hy ((inf_eq_right.mp hPQ) (Subgroup.mem_zpowers y))
  have hc : P.IsComplement' Q := Subgroup.isComplement'_of_card_mul_and_disjoint
    (by rw [hP,hQ,hG,pow_two]) (disjoint_iff.mpr inf_eq)
  let _ := IsPGroup.commGroupOfCardEqPrimeSq hG
  let f : P × Q →* G := P.subtype.noncommCoprod Q.subtype (fun a b => Commute.all _ _)
  have hf : Function.Bijective f := (Subgroup.isComplement_iff_bijective P Q).mp hc
  exact ⟨(MulEquiv.ofBijective f hf).symm.trans ((mulEquivOfPrimeCardEq hP (card_cyc p)).prodCongr
    (mulEquivOfPrimeCardEq hQ (card_cyc p)))⟩

theorem noncyclic_equiv {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : Nat.card G = p*q) (hH : Nat.card H = p*q) (ncG : ¬IsCyclic G) (ncH : ¬IsCyclic H) :
    Nonempty (G ≃* H) := by
  rcases lt_trichotomy p q with h | h | h
  · exact noncyclic_equiv_of_lt h hG hH ncG ncH
  · subst q
    rw [← pow_two] at hG hH
    obtain ⟨u⟩ := prime_square_model hG ncG
    obtain ⟨v⟩ := prime_square_model hH ncH
    exact ⟨u.trans v.symm⟩
  · exact noncyclic_equiv_of_lt h (hG.trans (mul_comm _ _)) (hH.trans (mul_comm _ _)) ncG ncH

/-- If the smaller prime does not divide the larger prime minus one, every
group of that order is cyclic. -/
theorem cyclic_of_not_dvd {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p < q) (hd : ¬p ∣ q-1) {G : Type*} [Group G] [Finite G] (hG : Nat.card G = p*q) :
    IsCyclic G := by
  by_contra h
  obtain ⟨f,⟨ef⟩⟩ := semidirect hpq hG
  have hi := action_injective (action_nontrivial hpq ef h)
  have e := Nat.card_congr (MonoidHom.ofInjective hi).toEquiv
  rw [card_cyc] at e
  have dvd := f.range.card_subgroup_dvd_card
  rw [← e, IsCyclic.card_mulAut, card_cyc, Nat.totient_prime hq.out] at dvd
  exact hd dvd

private theorem count_classes {n : ℕ} [NeZero n]
    (unique : ∀ G H : FiniteGrp.{0}, Nat.card G = n → Nat.card H = n →
      ¬IsCyclic G → ¬IsCyclic H → Nonempty (G ≃* H)) :
    ((∃ G : FiniteGrp.{0}, Nat.card G = n ∧ ¬IsCyclic G) → Erdos1160.g n = 2) ∧ (¬(∃ G : FiniteGrp.{0}, Nat.card G = n ∧ ¬IsCyclic G) → Erdos1160.g n = 1) := by
  classical
  let isoClass := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
  let classes (k : ℕ) := isoClass '' {G : FiniteGrp.{0} | Nat.card G = k}
  have class_eq {G H : FiniteGrp.{0}} (e : G ≃* H) : isoClass G = isoClass H :=
    Quotient.sound (OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e)
  have class_ne {G H : FiniteGrp.{0}} (hg : IsCyclic G) (hh : ¬IsCyclic H) :
      isoClass G ≠ isoClass H := by
    intro e
    obtain ⟨u⟩ := Quotient.exact e
    obtain ⟨f⟩ := OMA.R_Erdos1160_erdos_1160_R1.mulEquiv_of_finiteGrp_iso u
    exact hh (isCyclic_of_surjective f f.surjective)
  let C := FiniteGrp.of (Multiplicative (ZMod n))
  have ccard : Nat.card C = n := card_cyc n
  have cc : IsCyclic C := inferInstanceAs (IsCyclic (Multiplicative (ZMod n)))
  have cm : isoClass C ∈ classes n := ⟨C, ccard, rfl⟩
  have ec {G : FiniteGrp.{0}} (hc : Nat.card G = n) (cy : IsCyclic G) : isoClass G = isoClass C :=
    class_eq (mulEquivOfCyclicCardEq (hc.trans ccard.symm))
  constructor
  · rintro ⟨N,hN,hn⟩
    have ne := class_ne cc hn
    have eq : classes n = {isoClass C, isoClass N} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨G,hG,rfl⟩
        by_cases cyc : IsCyclic G
        · exact Or.inl (ec hG cyc)
        · obtain ⟨e⟩ := unique G N hG hN cyc hn
          exact Or.inr (class_eq e)
      · intro x hx
        rcases hx with h | h
        · exact h ▸ cm
        · exact (show x = isoClass N from h) ▸ (show isoClass N ∈ classes n from ⟨N,hN,rfl⟩)
    change (classes n).ncard = 2
    rw [eq, Set.ncard_pair ne]
  · intro hn
    have eq : classes n = {isoClass C} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨G,hG,rfl⟩
        exact ec hG (by by_contra nc; exact hn ⟨G,hG,nc⟩)
      · exact Set.singleton_subset_iff.mpr cm
    change (classes n).ncard = 1
    rw [eq, Set.ncard_singleton]

private theorem classify (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    ((∃ G : FiniteGrp.{0}, Nat.card G = (p*q) ∧ ¬IsCyclic G) → Erdos1160.g (p*q) = 2) ∧ (¬(∃ G : FiniteGrp.{0}, Nat.card G = (p*q) ∧ ¬IsCyclic G) → Erdos1160.g (p*q) = 1) :=
  count_classes (fun _ _ h1 h2 nc1 nc2 => noncyclic_equiv h1 h2 nc1 nc2)

/-- The count in the original Erdős problem is at most two for every product
of two primes, including prime squares. -/
theorem g_semiprime_le_two (p q : ℕ) (hp : p.Prime) (hq : q.Prime) : Erdos1160.g (p*q) ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases h : (∃ G : FiniteGrp.{0}, Nat.card G = (p*q) ∧ ¬IsCyclic G)
  · exact ((classify p q).1 h).le
  · rw [(classify p q).2 h]
    decide

theorem g_semiprime_eq_one (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hd : ¬p ∣ q-1) : Erdos1160.g (p*q) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  apply (classify p q).2
  rintro ⟨G,hG,hn⟩
  exact hn (cyclic_of_not_dvd hpq hd hG)

private theorem noncyclic_square (p : ℕ) [hp : Fact p.Prime] : (∃ G : FiniteGrp.{0}, Nat.card G = (p*p) ∧ ¬IsCyclic G) := by
  refine ⟨FiniteGrp.of ((Multiplicative (ZMod p)) × (Multiplicative (ZMod p))), ?_, ?_⟩
  · change Nat.card ((Multiplicative (ZMod p)) × (Multiplicative (ZMod p))) = p*p
    rw [Nat.card_prod, card_cyc]
  · intro hc
    change IsCyclic ((Multiplicative (ZMod p)) × (Multiplicative (ZMod p))) at hc
    have cop := (Group.isCyclic_prod_iff.mp hc).2.2
    rw [card_cyc, Nat.coprime_self] at cop
    exact hp.out.ne_one cop

private theorem noncyclic_of_dvd (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hd : p ∣ q-1) : (∃ G : FiniteGrp.{0}, Nat.card G = (p*q) ∧ ¬IsCyclic G) := by
  have hcard : Nat.card (MulAut (Multiplicative (ZMod q))) = q-1 := by
    rw [IsCyclic.card_mulAut, card_cyc, Nat.totient_prime hq.out]
  have hd' : p ∣ Fintype.card (MulAut (Multiplicative (ZMod q))) := by
    rwa [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := MulAut (Multiplicative (ZMod q))) p hd'
  let U := Subgroup.zpowers u
  have hU : Nat.card U = p := (Nat.card_zpowers u).trans hu
  let e : (Multiplicative (ZMod p)) ≃* U := mulEquivOfPrimeCardEq (card_cyc p) hU
  let f := U.subtype.comp e.toMonoidHom
  have hi : Function.Injective f := U.subtype_injective.comp e.injective
  have hn : f ≠ 1 := by
    intro hf
    obtain ⟨x,hx⟩ := exists_ne (1 : (Multiplicative (ZMod p)))
    exact hx (hi (by simp [hf]))
  have : Finite ((Multiplicative (ZMod q)) ⋊[f] (Multiplicative (ZMod p))) := Finite.of_equiv ((Multiplicative (ZMod q)) × (Multiplicative (ZMod p))) SemidirectProduct.equivProd.symm
  refine ⟨FiniteGrp.of ((Multiplicative (ZMod q)) ⋊[f] (Multiplicative (ZMod p))), ?_, ?_⟩
  · change Nat.card ((Multiplicative (ZMod q)) ⋊[f] (Multiplicative (ZMod p))) = p*q
    rw [SemidirectProduct.card, card_cyc, card_cyc, mul_comm]
  · intro hc
    change IsCyclic ((Multiplicative (ZMod q)) ⋊[f] (Multiplicative (ZMod p))) at hc
    apply hn
    apply DFunLike.ext
    intro a
    apply DFunLike.ext
    intro b
    change f a b = b
    have eq := hc.isMulCommutative.is_comm.comm
      (SemidirectProduct.inr a : (Multiplicative (ZMod q)) ⋊[f] (Multiplicative (ZMod p))) (SemidirectProduct.inl b)
    have left := congrArg SemidirectProduct.left eq
    change 1 * f a b = b * f 1 1 at left
    simpa using left

/-- For distinct primes only the divisibility of the larger prime minus one
by the smaller prime allows a second isomorphism class. -/
theorem g_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    Erdos1160.g (p*q) = if p = q ∨ p ∣ q-1 ∨ q ∣ p-1 then 2 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  split_ifs with h
  · apply (classify p q).1
    rcases h with rfl | hd | hd
    · exact noncyclic_square p
    · exact noncyclic_of_dvd p q hd
    · rw [mul_comm]
      exact noncyclic_of_dvd q p hd
  · rcases lt_trichotomy p q with lt | eq | gt
    · exact g_semiprime_eq_one p q hp hq lt (fun e => h (Or.inr (Or.inl e)))
    · exact (h (Or.inl eq)).elim
    · rw [mul_comm]
      exact g_semiprime_eq_one q p hq hp gt (fun e => h (Or.inr (Or.inr e)))

theorem two_le_g_pow_two {m : ℕ} (hm : 2 ≤ m) : 2 ≤ Erdos1160.g (2^m) := by
  have mon : Monotone (fun k : ℕ => Erdos1160.g (2^k)) := monotone_nat_of_le_succ (fun k => by
    simpa [pow_succ'] using OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2^k))
  calc
    2 = Erdos1160.g (2^2) := by simpa using (g_semiprime 2 2 (by decide) (by decide)).symm
    _ ≤ Erdos1160.g (2^m) := mon hm

theorem g_prime_eq_one (p : ℕ) (hp : p.Prime) : Erdos1160.g p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : ¬(∃ G : FiniteGrp.{0}, Nat.card G = p ∧ ¬IsCyclic G) := by
    rintro ⟨G,hG,hn⟩
    exact hn (isCyclic_of_prime_card hG)
  exact (count_classes (n := p) (fun G _ hG _ hn _ => (h ⟨G,hG,hn⟩).elim)).2 h

theorem semiprime_le_dyadic (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (hm : 2 ≤ m) :
    Erdos1160.g (p*q) ≤ Erdos1160.g (2^m) :=
  (g_semiprime_le_two p q hp hq).trans (two_le_g_pow_two hm)

theorem small_order_comparisons :
    Erdos1160.g 6 ≤ Erdos1160.g 8 ∧ Erdos1160.g 10 ≤ Erdos1160.g 16 ∧
      Erdos1160.g 14 ≤ Erdos1160.g 16 ∧ Erdos1160.g 15 ≤ Erdos1160.g 16 :=
  ⟨semiprime_le_dyadic 2 3 3 (by decide) (by decide) (by decide),
   semiprime_le_dyadic 2 5 4 (by decide) (by decide) (by decide),
   semiprime_le_dyadic 2 7 4 (by decide) (by decide) (by decide),
   semiprime_le_dyadic 3 5 4 (by decide) (by decide) (by decide)⟩

theorem prime_factors_cases {n : ℕ} (hn : 1 < n) : n.Prime ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q) ∨ 3 ≤ n.primeFactorsList.length := by
  have prod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
  have prime : ∀ p ∈ n.primeFactorsList, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  generalize h : n.primeFactorsList = L at *
  cases L with
  | nil => simp at prod; omega
  | cons p L =>
    cases L with
    | nil =>
      left
      have ep : p = n := by simpa using prod
      exact ep ▸ prime p (by simp)
    | cons q L =>
      cases L with
      | nil =>
        right; left
        exact ⟨p,q,prime p (by simp),prime q (by simp),by simpa using prod.symm⟩
      | cons r L =>
        right; right
        simp

/-- The finite range left after prime and semiprime orders are removed. -/
def H1 : Prop := ∀ n m : ℕ, 2 ≤ m → m < 3619 → Odd n →
  2 ^ (m-1) < n → n < 2^m → 3 ≤ n.primeFactorsList.length →
  Erdos1160.g n ≤ Erdos1160.g (2^m)

/-- The large odd-order theorem of Pantelidakis as recorded in the pinned problem. -/
def H2 : Prop := ∀ n m : ℕ, 3619 ≤ m → Odd n → 0 < n → n ≤ 2^m →
  Erdos1160.g n ≤ Erdos1160.g (2^m)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1.H1 := by
  intro finiteRange largeRange n m hm odd hlo hhi
  have hn : 1 < n := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hlo
  by_cases large : 3619 ≤ m
  · exact largeRange n m large odd (by omega) hhi.le
  rcases prime_factors_cases hn with prime | ⟨p,q,hp,hq,rfl⟩ | many
  · rw [g_prime_eq_one n prime]
    exact (by decide : 1 ≤ 2).trans (two_le_g_pow_two hm)
  · exact semiprime_le_dyadic p q m hp hq hm
  · exact finiteRange n m hm (by omega) odd hlo hhi many

end OMA.R_Erdos1160_erdos_1160_R1_H1_R2
