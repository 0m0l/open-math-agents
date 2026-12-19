import OMAStatements.S_arxiv_2511_19744

-- Credit: @perturbedmuffin
namespace OMA.R_arxiv_2511_19744_R3

open OMA.S_arxiv_2511_19744

/-- Positive lower density of multiples in a fixed Bernoulli denominator class.
This is the k = 4n instance of Lemma 1 of Pomerance and Wagstaff,
"The denominators of the Bernoulli numbers", DOI 10.4064/aa210601-16-11.
The von Staudt–Clausen formula identifies the denominator by its shifted primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ C X₀ : ℕ, ∀ X ≥ X₀,
    X ≤ C * ((Finset.Icc 1 X).filter fun m => 0 < m ∧ n ∣ m ∧ ∀ q ∈ Finset.range (4*m+2),
        q.Prime → q-1 ∣ 4*m → q-1 ∣ 4*n).card

/-- Zero lower density of exceptional multiples of the prime-chain product seeded by 3. -/
def H2 : Prop :=
  ∀ C X₀ : ℕ, ∃ X ≥ X₀, C * ((Finset.Icc 1 X).filter fun m =>
    727991791087211312789015422315817550099873243266027612335569076022700465396313397062968553441064420384550501786313799276749783642052155382564799589974762986727067048308401778077891667102171615651997294402329200758044312600305395169911642471746361873642717947 ∣ m ∧
    ((Finset.range (4 * m + 2)).filter fun p : ℕ =>
      p.Prime ∧ Odd p ∧ p - 1 ∣ 4 * m ∧ Nat.Coprime p (4 * m / (p - 1))).card ≤ 1).card < X

/-- Zero lower density of exceptional multiples of the disjoint product seeded by 5. -/
def H3 : Prop :=
  ∀ C X₀ : ℕ, ∃ X ≥ X₀, C * ((Finset.Icc 1 X).filter fun m =>
    406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165 ∣ m ∧
    ((Finset.range (4 * m + 2)).filter fun p : ℕ =>
      p.Prime ∧ Odd p ∧ p - 1 ∣ 4 * m ∧ Nat.Coprime p (4 * m / (p - 1))).card ≤ 1).card < X

lemma exists_toda_of_missing_product {A : Finset ℕ} {n : ℕ}
    (allPrime : ∀ p ∈ A, p.Prime ∧ Odd p ∧ p-1 ∣ 4 * (∏ q ∈ A.filter (· < p), q))
    (missing : ¬ (∏ p ∈ A, p) ∣ n) : ∃ p ∈ A, IsTodaPrime n p := by
  classical
  have hn : n ≠ 0 := fun h => missing (h ▸ dvd_zero _)
  have hprod (B : Finset ℕ) (hb : B ⊆ A) (hd : ∀ q ∈ B, q ∣ n) : (∏ q ∈ B, q) ∣ n := by
    have hs : B ⊆ n.primeFactors := fun q hq =>
      Nat.mem_primeFactors.mpr ⟨(allPrime _ (hb hq)).1, hd q hq, hn⟩
    exact (Finset.prod_dvd_prod_of_subset B n.primeFactors id hs).trans (Nat.prod_primeFactors_dvd n)
  have hex : ∃ p ∈ A, ¬p ∣ n := by
    by_contra! h
    exact missing (hprod A (by rfl) h)
  let p := Nat.find hex
  obtain ⟨hpA, hpn⟩ := Nat.find_spec hex
  obtain ⟨hp, ho, hprev⟩ := allPrime p hpA
  have hp2 : p ≠ 2 := fun h => (by decide : ¬Odd 2) (h ▸ ho)
  have hpre : (∏ q ∈ A.filter (· < p), q) ∣ n := by
    apply hprod _ (Finset.filter_subset _ _)
    intro q hq
    obtain ⟨hqA, hlt⟩ := Finset.mem_filter.mp hq
    by_contra hqn
    exact Nat.find_min hex hlt ⟨hqA, hqn⟩
  have hd := hprev.trans (Nat.mul_dvd_mul_left 4 hpre)
  refine ⟨p, hpA, hp, ho, hd, hp.coprime_iff_not_dvd.mpr ?_⟩
  intro hquot
  rcases hp.dvd_mul.mp (hquot.trans (Nat.div_dvd_of_dvd hd)) with h4 | h
  · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h4)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  · exact hpn h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma arithmetic_support {n : ℕ}
    (h : ¬ ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q) :
    727991791087211312789015422315817550099873243266027612335569076022700465396313397062968553441064420384550501786313799276749783642052155382564799589974762986727067048308401778077891667102171615651997294402329200758044312600305395169911642471746361873642717947 ∣ n ∨
      406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165 ∣ n := by
  let S : Finset ℕ := ⟨([3, 7, 13, 29, 43, 53, 59, 79, 107, 157,
    173, 317, 347, 349, 547, 643, 709, 743, 827, 1039,
    1093, 1487, 1499, 2083, 2213, 2237, 2423, 2437, 2837, 2999,
    3319, 3613, 4157, 4373, 4397, 4583, 4603, 4957, 5279, 6163,
    6637, 6709, 7717, 8243, 8269, 8747, 8923, 9203, 9323, 9749,
    10267, 10559, 10739, 11579, 12413, 14533, 14879, 16487, 16693, 17989,
    18149, 18413, 19319, 19853, 20533, 21503, 23159, 24943, 25253, 26557,
    27067, 27967, 29077, 29759, 30103] : List ℕ), by decide⟩
  let T : Finset ℕ := ⟨([5, 11, 23, 47, 461, 941, 1013, 2027, 2069, 2531,
    4139, 5171, 9221, 10343, 18443, 20261, 36887, 41381, 82763, 82781,
    86573, 89189, 103421, 103511, 106031, 111431, 165527, 216431, 222863, 232853,
    233267, 237821, 381077, 405221, 442271, 455093, 455291, 476111, 512579, 810443,
    811493, 910583, 951557, 952691, 972431] : List ℕ), by decide⟩
  have hS : ∀ p ∈ S, p.Prime ∧ Odd p ∧ p-1 ∣ 4 * (∏ q ∈ S.filter (· < p), q) := by
    intro p hp
    change p ∈ S.val at hp
    dsimp only [S] at hp
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' first | subst p | rcases hp with rfl | hp
    all_goals exact ⟨by norm_num, by decide, by decide⟩
  have hprodS : (∏ p ∈ S, p) = 727991791087211312789015422315817550099873243266027612335569076022700465396313397062968553441064420384550501786313799276749783642052155382564799589974762986727067048308401778077891667102171615651997294402329200758044312600305395169911642471746361873642717947 := by
    rfl
  have hT : ∀ p ∈ T, p.Prime ∧ Odd p ∧ p-1 ∣ 4 * (∏ q ∈ T.filter (· < p), q) := by
    intro p hp
    change p ∈ T.val at hp
    dsimp only [T] at hp
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' first | subst p | rcases hp with rfl | hp
    all_goals exact ⟨by norm_num, by decide, by decide⟩
  have hprodT : (∏ p ∈ T, p) = 406243367493841979793895954534636025425559608633637293738832341731362624742298325872806776451902486663286021491825599539182945271492445886715200395343320588797926081396575791865631764567287135655578755165 := by
    rfl
  have hd : Disjoint S T := by
    dsimp only [S, T]
    decide
  by_contra! hn
  have ⟨p, hpS, hp⟩ := exists_toda_of_missing_product hS (fun h => hn.1 (hprodS ▸ h))
  have ⟨q, hqT, hq⟩ := exists_toda_of_missing_product hT (fun h => hn.2 (hprodT ▸ h))
  exact h ⟨p, q, fun he => Finset.disjoint_left.mp hd hpS (he ▸ hqT), hp, hq⟩

theorem prime_lt_range_end {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p - 1 ∣ 4 * m) :
    p < 4 * m + 2 := by
  have hle := Nat.le_of_dvd (by omega : 0 < 4 * m) hd
  have := hp.two_le
  omega

theorem card_le_one_iff_no_pair {m : ℕ} (hm : 0 < m) :
    ((Finset.range (4*m + 2)).filter (fun p : ℕ =>
      p.Prime ∧ Odd p ∧ p - 1 ∣ 4*m ∧ Nat.Coprime p (4*m / (p-1)))).card ≤ 1 ↔
    ¬ ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime m p ∧ IsTodaPrime m q := by
  let S := (Finset.range (4*m+2)).filter (fun p : ℕ =>
    p.Prime ∧ Odd p ∧ p-1 ∣ 4*m ∧ Nat.Coprime p (4*m / (p-1)))
  change S.card ≤ 1 ↔ _
  have mem_iff (p : ℕ) : p ∈ S ↔ IsTodaPrime m p := by
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (prime_lt_range_end hm hp.1 hp.2.2.1), hp⟩
  rw [Finset.card_le_one]
  constructor
  · rintro h ⟨p,q,hpq,hp,hq⟩
    exact hpq (h p ((mem_iff p).mpr hp) q ((mem_iff q).mpr hq))
  · intro h p hp q hq
    by_contra hne
    exact h ⟨p,q,hne,(mem_iff p).mp hp,(mem_iff q).mp hq⟩

theorem toda_descends {n m p : ℕ} (hnm : n ∣ m)
    (hs : ∀ q : ℕ, q.Prime → q - 1 ∣ 4 * m → q - 1 ∣ 4 * n)
    (hp : IsTodaPrime m p) : IsTodaPrime n p := by
  obtain ⟨hprime, hodd, hpred, hcop⟩ := hp
  have hd := hs p hprime hpred
  refine ⟨hprime, hodd, hd, hcop.coprime_dvd_right ?_⟩
  obtain ⟨k, rfl⟩ := hnm
  refine ⟨k, ?_⟩
  rw [← Nat.mul_assoc, Nat.mul_comm (4 * n) k, Nat.mul_div_assoc k hd, Nat.mul_comm]

theorem two_toda_descend {n m : ℕ} (hnm : n ∣ m)
    (hs : ∀ q : ℕ, q.Prime → q - 1 ∣ 4 * m → q - 1 ∣ 4 * n)
    (h : ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime m p ∧ IsTodaPrime m q) :
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q := by
  obtain ⟨p, q, hpq, hp, hq⟩ := h
  exact ⟨p, q, hpq, toda_descends hnm hs hp, toda_descends hnm hs hq⟩

lemma contradiction_of_density_bounds (A Bad : ℕ → Prop) [DecidablePred A] [DecidablePred Bad]
    (hA : ∃ C X₀ : ℕ, ∀ X ≥ X₀, X ≤ C * ((Finset.Icc 1 X).filter A).card)
    (hBad : ∀ C X₀ : ℕ, ∃ X ≥ X₀, C * ((Finset.Icc 1 X).filter Bad).card < X)
    (hsub : ∀ m, A m → Bad m) : False := by
  obtain ⟨C, X₀, hlow⟩ := hA
  obtain ⟨X, hX, hhigh⟩ := hBad C X₀
  have hincl : (Finset.Icc 1 X).filter A ⊆ (Finset.Icc 1 X).filter Bad := by
    intro m hm
    obtain ⟨hmX, hmA⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hmX, hsub m hmA⟩
  exact hhigh.not_ge ((hlow X hX).trans (Nat.mul_le_mul_left C (Finset.card_le_card hincl)))


theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2511_19744.main := by
  intro hpos hzeroS hzeroT n hn
  by_contra hfail
  let fiber (m : ℕ) : Prop := 0 < m ∧ n ∣ m ∧ ∀ q ∈ Finset.range (4 * m + 2),
    q.Prime → q - 1 ∣ 4 * m → q - 1 ∣ 4 * n
  let bad (d m : ℕ) : Prop := d ∣ m ∧
    ((Finset.range (4 * m + 2)).filter fun p : ℕ =>
      p.Prime ∧ Odd p ∧ p - 1 ∣ 4 * m ∧ Nat.Coprime p (4 * m / (p - 1))).card ≤ 1
  have contradictionFor (d : ℕ) (hd : d ∣ n)
      (hzero : ∀ C X₀ : ℕ, ∃ X ≥ X₀, C * ((Finset.Icc 1 X).filter (bad d)).card < X) :
      False := by
    apply contradiction_of_density_bounds fiber (bad d) (hpos n hn) hzero
    intro m hm
    obtain ⟨hmpos, hnm, hprev⟩ := hm
    have hs (q : ℕ) (hq : q.Prime) (hqd : q - 1 ∣ 4 * m) : q - 1 ∣ 4 * n :=
      hprev q (Finset.mem_range.mpr (prime_lt_range_end hmpos hq hqd)) hq hqd
    exact ⟨hd.trans hnm, (card_le_one_iff_no_pair hmpos).2
      (fun h => hfail (two_toda_descend hnm hs h))⟩
  rcases arithmetic_support hfail with hS | hT
  · exact contradictionFor _ hS hzeroS
  · exact contradictionFor _ hT hzeroT

end OMA.R_arxiv_2511_19744_R3
