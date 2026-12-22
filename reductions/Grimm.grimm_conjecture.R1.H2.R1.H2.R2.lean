import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1

/-!
# Strong Grimm beyond length thirteen

H1 isolates runs of length 14 through 29 for finite certificate verification.
H2 handles longer runs starting above 10,000 and only asks for Hall's
inequality on minimal deficient families. Such a family has at least three
members and deficiency one. Each prime in its union occurs in at least two
members, and some member's exact prime powers divide offsets to distinct
other members. H3 isolates long runs starting at or below 10,000.

The smooth-member and small-power arguments are from @rickmanelius (#19469).
The finite-range split extends the strategy used by @linche89 (#26301).
-/

namespace OMA.GrimmCouncil

/-- Among admissible injective assignments, maximize the sum of edge weights.
An unused target cannot improve any individual assignment. -/
theorem exists_injective_assignment_with_swap_bound
    {P V : Type*} [Fintype P] [Fintype V]
    (adj : P → V → Prop) (weight : P → V → ℕ)
    (hex : ∃ f : P → V, Function.Injective f ∧ ∀ p, adj p (f p)) :
    ∃ f : P → V, Function.Injective f ∧ (∀ p, adj p (f p)) ∧
      ∀ p u, (∀ q, f q ≠ u) → adj p u → weight p u ≤ weight p (f p) := by
  classical
  let valid := (Finset.univ : Finset (P → V)).filter
    (fun f => Function.Injective f ∧ ∀ p, adj p (f p))
  let score (f : P → V) : ℕ := ∑ p, weight p (f p)
  have hne : valid.Nonempty := by
    obtain ⟨f, hfinj, hfadj⟩ := hex
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinj, hfadj⟩⟩
  obtain ⟨f, hfv, hmax⟩ := Finset.exists_max_image valid score hne
  obtain ⟨_, hfinj, hfadj⟩ := Finset.mem_filter.mp hfv
  refine ⟨f, hfinj, hfadj, ?_⟩
  intro p u hfree hpu
  let g : P → V := Function.update f p u
  have hgp : g p = u := Function.update_self p u f
  have hgother (q : P) (hq : q ≠ p) : g q = f q := Function.update_of_ne hq u f
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a = p
    · subst a
      by_cases hb : b = p
      · exact hb.symm
      · rw [hgp, hgother b hb] at hab
        exact (hfree b hab.symm).elim
    · by_cases hb : b = p
      · subst b
        rw [hgother a ha, hgp] at hab
        exact (hfree a hab).elim
      · rw [hgother a ha, hgother b hb] at hab
        exact hfinj hab
  have hgadj (q : P) : adj q (g q) := by
    by_cases hq : q = p
    · subst q
      rw [hgp]
      exact hpu
    · rw [hgother q hq]
      exact hfadj q
  have hgv : g ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hginj, hgadj⟩
  have hscore := hmax g hgv
  let rest := (Finset.univ : Finset P).erase p
  have hsame : (∑ q ∈ rest, weight q (g q)) = ∑ q ∈ rest, weight q (f q) := by
    refine Finset.sum_congr rfl ?_
    intro q hq
    rw [hgother q (Finset.ne_of_mem_erase hq)]
  have hsplit (e : P → V) : score e = (∑ q ∈ rest, weight q (e q)) + weight p (e p) :=
    (Finset.sum_erase_add Finset.univ (fun q => weight q (e q)) (Finset.mem_univ p)).symm
  rw [hsplit g, hsplit f, hsame, hgp] at hscore
  omega

end OMA.GrimmCouncil

namespace OMA.GrimmCouncil

/-- In a minimal deficient family, a matching of all but one index has exactly
as many values as the whole support. Invert it to match every support value. -/
theorem exists_reverse_hall_matching {A B : Type*} [DecidableEq B]
    (T : Finset A) (neighbors : A → Finset B)
    (hdef : (T.biUnion neighbors).card + 1 = T.card)
    (hproper : ∀ S ⊂ T, S.card ≤ (S.biUnion neighbors).card) :
    ∃ f : ↥(T.biUnion neighbors) → ↥T,
      Function.Injective f ∧ ∀ p, (p : B) ∈ neighbors (f p : A) := by
  classical
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hT
  let S := T.erase u
  let P := T.biUnion neighbors
  let t (i : ↥S) := neighbors (i : A)
  have hHall (I : Finset ↥S) : I.card ≤ (I.biUnion t).card := by
    let V := I.image (fun i : ↥S => i.val)
    have hVS : V ⊆ S := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hVT : V ⊂ T :=
      Finset.ssubset_of_subset_of_ssubset hVS (Finset.erase_ssubset hu)
    have hc : V.card = I.card := Finset.card_image_of_injective I Subtype.val_injective
    have hb : V.biUnion neighbors = I.biUnion t := by
      change (I.image (fun i : ↥S => i.val)).biUnion neighbors = I.biUnion t
      rw [Finset.image_biUnion]
    have h := hproper V hVT
    rwa [hc, hb] at h
  obtain ⟨forward, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let g (i : ↥S) : ↥P :=
    ⟨forward i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_of_mem_erase i.property, hfmem i⟩⟩
  have hginj : Function.Injective g := by
    intro i j hij
    exact hfinj (congrArg Subtype.val hij)
  have hcard : Fintype.card ↥S = Fintype.card ↥P := by
    simp only [Fintype.card_coe]
    have hS : S.card + 1 = T.card := Finset.card_erase_add_one hu
    exact Nat.add_right_cancel (hS.trans hdef.symm)
  let e := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard⟩)
  let f (p : ↥P) : ↥T := ⟨e.symm p, Finset.mem_of_mem_erase (e.symm p).property⟩
  refine ⟨f, ?_, ?_⟩
  · intro p q hpq
    apply e.symm.injective
    apply Subtype.ext
    exact congrArg (fun i : ↥T => i.val) hpq
  · intro p
    change (p : B) ∈ neighbors ((e.symm p : ↥S) : A)
    have hp : forward (e.symm p) = (p : B) :=
      congrArg Subtype.val (e.apply_symm_apply p)
    rw [← hp]
    exact hfmem (e.symm p)

/-- A minimal deficient family has an unused member whose exact prime
valuations can all be witnessed at distinct matched indices. -/
theorem exists_distinct_factorization_witnesses {n k : ℕ}
    (T : Finset (Fin k))
    (hdef : (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card + 1 = T.card)
    (hproper : ∀ S ⊂ T, S.card ≤ (S.biUnion fun i => (n + (i : ℕ)).primeFactors).card) :
    ∃ m : ↥T, ∃ f : ↥(T.biUnion fun i => (n + (i : ℕ)).primeFactors) → ↥T,
      Function.Injective f ∧ (∀ p, f p ≠ m) ∧
        ∀ p : ↥(T.biUnion fun i => (n + (i : ℕ)).primeFactors),
          p.val ∈ (n + (m.val : ℕ)).primeFactors →
            (n + (m.val : ℕ)).factorization p.val ≤
              (n + ((f p).val : ℕ)).factorization p.val := by
  classical
  let factors (i : Fin k) := (n + (i : ℕ)).primeFactors
  let P := T.biUnion factors
  let adj (p : ↥P) (i : ↥T) := (p : ℕ) ∈ factors i
  let weight (p : ↥P) (i : ↥T) := (n + (i.val : ℕ)).factorization p
  obtain ⟨f, hfinj, _, hswap⟩ :=
    exists_injective_assignment_with_swap_bound adj weight
      (exists_reverse_hall_matching T factors hdef hproper)
  have hnot : ¬ Function.Surjective f := by
    intro hs
    have hc := Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_coe] at hc
    have hp : P.card + 1 = T.card := hdef
    omega
  obtain ⟨m, hm⟩ : ∃ m : ↥T, ∀ p, f p ≠ m := by
    simpa only [Function.Surjective, not_forall, not_exists] using hnot
  exact ⟨m, f, hfinj, hm, fun p hp => hswap p m hm hp⟩

end OMA.GrimmCouncil

/- Comparison of exact prime exponents gives divisibility of the offset
distance. The distance is unchanged by translating both offsets by the run start. -/

namespace OMA.GrimmOffsetSieve

/-- If a second term has at least the prime exponent of the first term, the
first term's exact prime power divides the distance between their offsets. -/
theorem primePower_dvd_dist_of_factorization_le {n i j p : ℕ}
    (hp : p.Prime) (hle : (n + i).factorization p ≤ (n + j).factorization p) :
    p ^ (n + i).factorization p ∣ Nat.dist i j := by
  have hleft : p ^ (n + i).factorization p ∣ n + i := Nat.ordProj_dvd _ _
  have hright : p ^ (n + i).factorization p ∣ n + j := by
    by_cases hzero : n + j = 0
    · rw [hzero]
      exact dvd_zero _
    · exact (hp.pow_dvd_iff_le_factorization hzero).mpr hle
  rw [← Nat.dist_add_add_left n i j, Nat.dist]
  exact dvd_add (Nat.dvd_sub hleft hright) (Nat.dvd_sub hright hleft)

end OMA.GrimmOffsetSieve

namespace OMA.GrimmCouncil

/-- The exact prime powers of some member of a minimal Hall obstruction
divide offsets to distinct other members of that obstruction. -/
theorem exists_distinct_offset_witnesses {n k : ℕ}
    (T : Finset (Fin k))
    (hdef : (T.biUnion fun i => (n + (i : ℕ)).primeFactors).card + 1 = T.card)
    (hproper : ∀ S ⊂ T, S.card ≤ (S.biUnion fun i => (n + (i : ℕ)).primeFactors).card) :
    ∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
      Function.Injective f ∧ (∀ p, f p ≠ m) ∧
        ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
          p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
          Nat.dist (m.val : ℕ) ((f p).val : ℕ) := by
  classical
  obtain ⟨m, g, hginj, hgfree, hgval⟩ :=
    exists_distinct_factorization_witnesses (n := n) T hdef hproper
  let factors (i : Fin k) := (n + (i : ℕ)).primeFactors
  let intoSupport (p : ↥(factors m.val)) : ↥(T.biUnion factors) :=
    ⟨p, Finset.mem_biUnion.mpr ⟨m.val, m.property, p.property⟩⟩
  have hinj : Function.Injective intoSupport := by
    intro p q heq
    apply Subtype.ext
    exact congrArg (fun q : ↥(T.biUnion factors) => q.val) heq
  refine ⟨m, g ∘ intoSupport, hginj.comp hinj, fun p => hgfree (intoSupport p), ?_⟩
  intro p
  exact OMA.GrimmOffsetSieve.primePower_dvd_dist_of_factorization_le
    (Nat.prime_of_mem_primeFactors p.property) (hgval (intoSupport p) p.property)

end OMA.GrimmCouncil

namespace OMA.GrimmHallCore

/-- A prime-free run starting at an integer at least two is shorter than its start minus one. -/
theorem length_add_two_le_start {n k : ℕ} (hn : 2 ≤ n)
    (hno : ∀ i : Fin k, ¬ (n + (i : ℕ)).Prime) : k + 2 ≤ n := by
  by_contra! hlong
  obtain ⟨p, hp, hnp, hp2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (n - 1) (by omega)
  let i : Fin k := ⟨p - n, by omega⟩
  have heq : n + (i : ℕ) = p := by
    change n + (p - n) = p
    omega
  exact hno i (heq.symm ▸ hp)

/-- If the small-prime-power bound holds for a prime-free run, the number
of chosen members is at least three. -/
theorem three_le_card_of_small_power_bound {n k m : ℕ} (hn : 2 ≤ n)
    (hno : ∀ i : Fin k, ¬ (n + (i : ℕ)).Prime)
    (hbound : n ≤ (k - 1) ^ (m - 1)) : 3 ≤ m := by
  have hlen := length_add_two_le_start hn hno
  by_contra! hm
  have hexp : m - 1 = 0 ∨ m - 1 = 1 := by omega
  rcases hexp with hzero | hone
  · rw [hzero, pow_zero] at hbound
    omega
  · rw [hone, pow_one] at hbound
    omega

end OMA.GrimmHallCore

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

open OMA.R_Grimm_grimm_conjecture_R1_H2_R1

private theorem choose_minimal_deficient {α β : Type*} [DecidableEq β]
    (T : Finset α) (neighbors : α → Finset β) :
    (T.biUnion neighbors).card < T.card →
      ∃ U ⊆ T, (U.biUnion neighbors).card < U.card ∧
        ∀ V ⊂ U, V.card ≤ (V.biUnion neighbors).card := by
  classical
  refine Finset.strongInductionOn T ?_
  intro S ih hS
  by_cases hex : ∃ V ⊂ S, (V.biUnion neighbors).card < V.card
  · obtain ⟨V, hVS, hV⟩ := hex
    obtain ⟨U, hUV, hU, hminimal⟩ := ih V hVS hV
    exact ⟨U, hUV.trans (Finset.ssubset_iff_subset_ne.mp hVS).1, hU, hminimal⟩
  · refine ⟨S, (fun _ hx => hx), hS, fun V hVS => le_of_not_gt ?_⟩
    exact fun hV => hex ⟨V, hVS, hV⟩

private theorem exists_deficient_core {α β : Type*} [DecidableEq β]
    (T : Finset α) (neighbors : α → Finset β)
    (hdef : (T.biUnion neighbors).card < T.card) :
    ∃ U ⊆ T, (U.biUnion neighbors).card + 1 = U.card ∧
      (∀ V ⊂ U, V.card ≤ (V.biUnion neighbors).card) ∧
      (∀ p ∈ U.biUnion neighbors, ∃ a ∈ U, ∃ b ∈ U,
        a ≠ b ∧ p ∈ neighbors a ∧ p ∈ neighbors b) := by
  classical
  obtain ⟨U, hUT, hU, hminimal⟩ := choose_minimal_deficient T neighbors hdef
  have hmono (a : α) : (U.erase a).biUnion neighbors ⊆ U.biUnion neighbors :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
  have hexact : (U.biUnion neighbors).card + 1 = U.card := by
    have hnonempty : U.Nonempty :=
      Finset.card_pos.mp ((Nat.zero_le (U.biUnion neighbors).card).trans_lt hU)
    obtain ⟨a, ha⟩ := hnonempty
    have hrest := hminimal (U.erase a) (Finset.erase_ssubset ha)
    have hcard := Finset.card_erase_add_one ha
    have hle := Finset.card_le_card (hmono a)
    omega
  refine ⟨U, hUT, hexact, hminimal, ?_⟩
  intro p hp
  obtain ⟨a, ha, hap⟩ := Finset.mem_biUnion.mp hp
  refine ⟨a, ha, ?_⟩
  by_contra hno
  have hpnot : p ∉ (U.erase a).biUnion neighbors := by
    intro hp'
    obtain ⟨b, hb, hbp⟩ := Finset.mem_biUnion.mp hp'
    obtain ⟨hne, hbU⟩ := Finset.mem_erase.mp hb
    exact hno ⟨b, hbU, hne.symm, hap, hbp⟩
  have hstrict : (U.erase a).biUnion neighbors ⊂ U.biUnion neighbors :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hmono a, fun heq => hpnot (heq.symm ▸ hp)⟩
  have hrest := hminimal (U.erase a) (Finset.erase_ssubset ha)
  have hcard := Finset.card_erase_add_one ha
  have hlt := Finset.card_lt_card hstrict
  omega

/-- The finite range that the certificate must cover. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 14 ≤ k → k ≤ 29 → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

/-- Long runs starting above 10,000, restricted to minimal deficient families. -/
def H2 : Prop :=
  ∀ n k : ℕ, 10000 < n → 30 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
    (∀ i : Fin k, (n + i).Composite) →
    ∀ T : Finset (Fin k), (∀ i ∈ T, ∀ p : ℕ, p.Prime → p ∣ n + i → p < k) →
      n ≤ (k - 1) ^ (T.card - 1) →
      (T.biUnion fun i => (n + i).primeFactors).card + 1 = T.card →
      (∀ U ⊂ T, U.card ≤ (U.biUnion fun i => (n + i).primeFactors).card) →
      (∀ p ∈ T.biUnion (fun i => (n + i).primeFactors),
        ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
          p ∈ (n + i).primeFactors ∧ p ∈ (n + j).primeFactors) →
      3 ≤ T.card →
      (∃ m : ↥T, ∃ f : ↥((n + (m.val : ℕ)).primeFactors) → ↥T,
        Function.Injective f ∧ (∀ p, f p ≠ m) ∧
          ∀ p : ↥((n + (m.val : ℕ)).primeFactors),
            p.val ^ (n + (m.val : ℕ)).factorization p.val ∣
              Nat.dist (m.val : ℕ) ((f p).val : ℕ)) →
      T.card ≤ (T.biUnion fun i => (n + i).primeFactors).card

/-- An injective assignment for long runs starting at or below 10,000. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → n ≤ 10000 → 30 ≤ k →
    (∀ i : Fin k, (n + i).Composite) →
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i

theorem main : H1 → H2 → H3 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1.H2 := by
  classical
  intro finiteRange largeCore boundedStart n k hn hk hL hcomp T hsmooth hpow
  by_cases hsmall : k ≤ 29
  · exact finiteRange n k hn hk hsmall hL hcomp T hsmooth hpow
  have hk30 : 30 ≤ k := by omega
  have hn0 (i : Fin k) : n + (i : ℕ) ≠ 0 := by
    have := (hcomp i).1
    omega
  by_cases hstart : n ≤ 10000
  · obtain ⟨ps, hps⟩ := boundedStart n k hn hstart hk30 hcomp
    rw [← Finset.card_map ps]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, hi,
      Nat.mem_primeFactors.mpr ⟨(hps i).1, (hps i).2, hn0 i⟩⟩
  · by_contra hfail
    have hTdef : (T.biUnion fun i => (n + i).primeFactors).card < T.card :=
      lt_of_not_ge hfail
    obtain ⟨U, hUT, hUdef, hUmin, hrepeat⟩ :=
      exists_deficient_core T (fun i => (n + i).primeFactors) hTdef
    have hUbad : (U.biUnion fun i => (n + i).primeFactors).card < U.card := by
      omega
    obtain ⟨m, hm, hsmallPowers⟩ := exists_member_small_powers hn0 U hUbad
    have hmemberBound := le_pow_of_small_powers (hn0 m) hsmallPowers
    have hmemberSubset :
        (n + (m : ℕ)).primeFactors ⊆ U.biUnion (fun i => (n + i).primeFactors) :=
      Finset.subset_biUnion_of_mem (fun i : Fin k => (n + i).primeFactors) hm
    have hcard := Finset.card_le_card hmemberSubset
    have hpowComparison :
        (k - 1) ^ (n + (m : ℕ)).primeFactors.card ≤ (k - 1) ^ (U.card - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hUbound : n ≤ (k - 1) ^ (U.card - 1) := by
      exact (Nat.le_add_right n (m : ℕ)).trans (hmemberBound.trans hpowComparison)
    have hn2 : 2 ≤ n := by
      have hfirst : 1 < n := by simpa using (hcomp ⟨0, by omega⟩).1
      omega
    have hUcard := OMA.GrimmHallCore.three_le_card_of_small_power_bound hn2
      (fun i => (hcomp i).2) hUbound
    have hoffset := OMA.GrimmCouncil.exists_distinct_offset_witnesses U hUdef hUmin
    have hHall := largeCore n k (lt_of_not_ge hstart) hk30 hL hcomp U
      (fun i hi => hsmooth i (hUT hi)) hUbound hUdef hUmin hrepeat hUcard hoffset
    exact (not_lt_of_ge hHall) hUbad

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2
