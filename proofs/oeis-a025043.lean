import OMAStatements.S_oeis_a025043

/-!
An even term has neither of the two odd terms that it reflects across prime
distances. If those distances differ by 2 modulo 4, the intervening odd
recurrence forces an even term to block one of the reflected positions.
The certificate covers all residue classes with prime pairs for which this
blocker is impossible when the only earlier even terms are 0, 10, 34, 100,
and 310. A bounded calculation initializes the strong induction.
-/

namespace OMA.S_oeis_a025043


private theorem even_prime_eq_two {n : ℕ} (hp : n.Prime) (he : Even n) : n = 2 := by
  rw [even_iff_two_dvd] at he
  exact (Nat.dvd_prime hp).mp he |>.resolve_left (by decide) |>.symm

/-- Within one parity, the only blocking distance is 2. -/
theorem sameParity_iff {T : Set ℕ} (hT : IsTermSet T) (m : ℕ) :
    m ∈ T ↔ (2 ≤ m → m - 2 ∉ T) ∧
      ∀ k ∈ T, k < m → k % 2 ≠ m % 2 → ¬ (m - k).Prime := by
  constructor
  · intro hm
    refine ⟨?_, fun k hk hkm _ => (hT m).mp hm k hk hkm⟩
    intro h₂ hk
    have h := (hT m).mp hm (m - 2) hk (by omega)
    have hdiff : m - (m - 2) = 2 := by omega
    exact h (by simpa only [hdiff] using Nat.prime_two)
  · rintro ⟨h₂, hcross⟩
    apply (hT m).mpr
    intro k hk hkm hp
    by_cases hs : k % 2 = m % 2
    · have he : Even (m - k) := by
        rw [Nat.even_iff]
        omega
      have hdiff := even_prime_eq_two hp he
      have hprev : m - 2 = k := by omega
      exact h₂ (by omega) (hprev.symm ▸ hk)
    · exact hcross k hk hkm hs hp

/-- An accepted even with two reflected prime neighbours forces a cross-parity
prime blocker for at least one of those neighbouring odd positions. -/
theorem twin_prime_blocker {T : Set ℕ} (hT : IsTermSet T) {m p : ℕ}
    (hm : m ∈ T) (hem : Even m) (hp : p.Prime) (hq : (p + 2).Prime)
    (hop : Odd p) (hlt : p + 2 < m) :
    ∃ e ∈ T, Even e ∧
      ((e < m - p ∧ (m - p - e).Prime) ∨
       (e < m - (p + 2) ∧ (m - (p + 2) - e).Prime)) := by
  have hnp : m - p ∉ T := by
    intro hk
    exact (hT m).mp hm (m - p) hk (by have := hp.two_le; omega)
      (by rwa [show m - (m - p) = p by omega])
  have hnq : m - (p + 2) ∉ T := by
    intro hk
    exact (hT m).mp hm (m - (p + 2)) hk (by omega)
      (by rwa [show m - (m - (p + 2)) = p + 2 by omega])
  rw [Nat.even_iff] at hem
  rw [Nat.odd_iff] at hop
  have hprev : m - p - 2 ∉ T := by
    rwa [show m - p - 2 = m - (p + 2) by omega]
  by_contra h
  apply hnp
  apply (sameParity_iff hT (m - p)).2
  refine ⟨fun _ => hprev, ?_⟩
  intro e he he_lt hpar hep
  have he_even : Even e := by
    rw [Nat.even_iff]
    omega
  exact h ⟨e, he, he_even, Or.inl ⟨he_lt, hep⟩⟩

/-- The concrete case of reflected primes 3 and 5. -/
theorem three_five_blocker {T : Set ℕ} (hT : IsTermSet T) {m : ℕ}
    (hm : m ∈ T) (he : Even m) (hlt : 5 < m) :
    ∃ e ∈ T, Even e ∧
      ((e < m - 3 ∧ (m - 3 - e).Prime) ∨
       (e < m - 5 ∧ (m - 5 - e).Prime)) :=
  twin_prime_blocker hT hm he (p := 3) (by decide) (by decide) (by decide) hlt

private theorem reflected_odd_of_clear {T : Set ℕ} (hT : IsTermSet T) {m s : ℕ}
    (hm : m % 2 = 0) (hs : s % 2 = 1) (hlt : s + 2 < m)
    (hprev : m - (s + 2) ∉ T)
    (hclear : ∀ e ∈ T, Even e → e < m - s → ¬ (m - s - e).Prime) :
    m - s ∈ T := by
  apply (sameParity_iff hT (m - s)).mpr
  constructor
  · intro _
    rwa [show m - s - 2 = m - (s + 2) by omega]
  · intro e he helt hpar
    apply hclear e he _ helt
    rw [Nat.even_iff]
    omega

private theorem reflect_clear_run {T : Set ℕ} (hT : IsTermSet T) {m : ℕ}
    (hm : m % 2 = 0) (n p : ℕ) (hp : p % 2 = 1) (hlt : p + 4*n + 2 < m)
    (hprev : m - (p + 4*n + 2) ∉ T)
    (hclear : ∀ j ≤ n, ∀ e ∈ T, Even e → e < m - (p + 4*j) →
      ¬ (m - (p + 4*j) - e).Prime) : m - p ∈ T := by
  induction n generalizing p with
  | zero =>
    apply reflected_odd_of_clear hT hm hp (by omega) (by simpa using hprev)
    simpa using hclear 0 (by omega)
  | succ n ih =>
    have htail : m - (p + 4) ∈ T := by
      apply ih (p + 4) (by omega) (by omega)
      · rwa [show p + 4 + 4*n + 2 = p + 4*(n + 1) + 2 by omega]
      · intro j hj e he hev hel
        have hpj : p + 4 + 4*j = p + 4*(j + 1) := by omega
        rw [hpj] at hel ⊢
        exact hclear (j+1) (by omega) e he hev hel
    have hprior : m - (p + 2) ∉ T := by
      intro hmem
      apply (hT (m - (p + 2))).mp hmem (m - (p + 4)) htail (by omega)
      simpa only [show m - (p + 2) - (m - (p + 4)) = 2 by omega] using Nat.prime_two
    apply reflected_odd_of_clear hT hm hp (by omega) hprior
    simpa using hclear 0 (by omega)

theorem exclude_by_gap {T : Set ℕ} (hT : IsTermSet T) {m p n : ℕ}
    (hm : m % 2 = 0) (hpodd : p % 2 = 1) (hp : p.Prime)
    (hq : (p + 4*n + 2).Prime) (hlt : p + 4*n + 2 < m)
    (hclear : ∀ j ≤ n, ∀ e ∈ T, Even e → e < m - (p + 4*j) →
      ¬ (m - (p + 4*j) - e).Prime) :
    m ∉ T := by
  intro hmem
  have hprev : m - (p + 4*n + 2) ∉ T := by
    intro h
    apply (hT m).mp hmem (m - (p + 4*n + 2)) h (by omega)
    rwa [show m - (m - (p + 4*n + 2)) = p + 4*n + 2 by omega]
  have hterm := reflect_clear_run hT hm n p hpodd hlt hprev hclear
  apply (hT m).mp hmem (m-p) hterm (by have := hp.two_le; omega)
  rwa [show m - (m-p) = p by omega]

private theorem not_prime_sub_of_mod {m d q : ℕ} (hq : q.Prime)
    (hd : d < m) (hlt : q < m - d) (hmod : m % q = d % q) :
    ¬ (m - d).Prime := by
  have hdvd : q ∣ m - d := by
    refine ⟨m / q - d / q, ?_⟩
    rw [Nat.mul_sub]
    have hm := Nat.mod_add_div m q
    have he := Nat.mod_add_div d q
    omega
  intro hp
  have h := (Nat.dvd_prime hp).mp hdvd
  rcases h with h | h <;> have := hq.two_le <;> omega

theorem finish_from_certificates
    (cutoff : ℕ)
    (hprefix : ∀ (T : Set ℕ), IsTermSet T → ∀ m ≤ cutoff, Even m → m ∈ T →
      m ∈ ([0, 10, 34, 100, 310] : List ℕ))
    (hcover : ∀ m : ℕ, m % 2 = 0 → cutoff < m → ∃ p n : ℕ, p.Prime ∧
      (p + 4*n + 2).Prime ∧ p % 2 = 1 ∧ p + 4*n + 2 + 491 < m ∧
      ∀ j ≤ n, ∀ e ∈ ([0, 10, 34, 100, 310] : List ℕ),
        ∃ q : ℕ, q.Prime ∧ q ≤ 181 ∧ m % q = (p + 4*j + e) % q) :
    ∀ T : Set ℕ, IsTermSet T → {m | m ∈ T ∧ Even m}.Finite := by
  intro T hT
  have hall : ∀ m, Even m → m ∈ T → m ∈ ([0, 10, 34, 100, 310] : List ℕ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hme hmem
      by_cases hmc : m ≤ cutoff
      · exact hprefix T hT m hmc hme hmem
      · exfalso
        obtain ⟨p, n, hp, hq, hpodd, hqbound, hres⟩ := hcover m (Nat.even_iff.mp hme) (by omega)
        apply exclude_by_gap hT (Nat.even_iff.mp hme) hpodd hp hq (by omega) _ hmem
        intro j hj e hmemE he he_lt
        have heE := ih e (by omega) he hmemE
        obtain ⟨q, hqp, hql, hmod⟩ := hres j hj e heE
        have heb : e ≤ 310 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heE
          rcases heE with h|h|h|h|h <;> omega
        rw [Nat.sub_sub]
        exact not_prime_sub_of_mod hqp (by omega) (by omega) hmod
  refine (Finset.finite_toSet ([0,10,34,100,310] : List ℕ).toFinset).subset ?_
  intro m hm
  exact List.mem_toFinset.mpr (hall m hm.2 hm.1)


end OMA.S_oeis_a025043

namespace OMA.S_oeis_a025043


def smallTerms : List ℕ :=
  [0, 1, 9, 10, 25, 34, 35, 49, 55, 85, 91, 100, 115, 121, 125, 133, 145,
    155, 169, 175, 187, 195, 205, 217, 235, 247, 253, 259, 265, 289, 295, 301,
    309, 310]

private def checkSmall (m : ℕ) : Bool :=
  smallTerms.contains m ==
    !(smallTerms.any fun k => decide (k < m) && decide ((m - k).Prime))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_checked : (List.range 313).all checkSmall = true := by decide +kernel

theorem small_mem_iff {T : Set ℕ} (hT : IsTermSet T) {m : ℕ} (hm : m ≤ 312) :
    m ∈ T ↔ m ∈ smallTerms := by
  revert hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hc := List.all_eq_true.mp small_checked m (List.mem_range.mpr (by omega))
    have hbool : smallTerms.contains m =
        !(smallTerms.any fun k => decide (k < m) && decide ((m-k).Prime)) := by
      exact beq_iff_eq.mp hc
    have hmodel : m ∈ smallTerms ↔ ∀ k ∈ smallTerms, k < m → ¬ (m - k).Prime := by
      have h0 : smallTerms.contains m = true ↔ m ∈ smallTerms := by simp
      rw [← h0, hbool]
      constructor
      · intro hb k hk hkm hp
        have ha : (smallTerms.any fun k => decide (k < m) && decide ((m-k).Prime)) = true := by
          exact List.any_eq_true.mpr ⟨k, hk, by simp [hkm, hp]⟩
        simp [ha] at hb
      · intro hh
        cases ha : smallTerms.any (fun k => decide (k < m) && decide ((m-k).Prime)) with
        | false => rfl
        | true =>
          obtain ⟨k, hk, hb⟩ := List.any_eq_true.mp ha
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          exact (hh k hk hb.1 hb.2).elim
    rw [hT m, hmodel]
    constructor
    · intro h k hk hkm
      exact h k ((ih k hkm (by omega)).mpr hk) hkm
    · intro h k hk hkm
      exact h k ((ih k hkm (by omega)).mp hk) hkm

theorem small_even {T : Set ℕ} (hT : IsTermSet T) {m : ℕ} (hm : m ≤ 312)
    (he : Even m) (ht : m ∈ T) : m ∈ ([0,10,34,100,310] : List ℕ) := by
  have h := (small_mem_iff hT hm).mp ht
  have hdata : smallTerms.filter (fun i => i % 2 == 0) = [0,10,34,100,310] := by decide
  rw [← hdata, List.mem_filter]
  exact ⟨h, by simpa using Nat.even_iff.mp he⟩

theorem small_known_evens {T : Set ℕ} (hT : IsTermSet T) :
    ∀ e ∈ ([0,10,34,100,310] : List ℕ), e ∈ T := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h|h|h|h|h <;> subst e <;>
    exact (small_mem_iff hT (by decide)).mpr (by decide)


end OMA.S_oeis_a025043

namespace OMA.S_oeis_a025043

private def prefixBound : ℕ := 2500

private def prefixLow (n : ℕ) : ℕ := (1 <<< n) - 1

private def prefixUnion (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => f a ||| prefixUnion f as

private def prefixPrimeBits : ℕ :=
  0x926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

private def prefixOddBits : ℕ :=
  0x2048221285201249285241284204a41148825249250051209405244208a40129049244240a4912942904524824820884084a254a422482210892480491094292a0a40841548229205250a4814822940120894a249421201251041008221045210a4a24924128825104200922100510824910844924420925110820904824884a149229241148848249421241208842048421045248a4a249201054a50a48149225249200049009241280209041129549048a408481484292892088428492512052492420092452442122401094290952102491082290412008492480a1085291241109249240250841248201208a4a84a1480292112010422082a5245248a41129429009210849048221001209048209441080248049108829045240240108229081208848449001248201042209021045200240009021011

private def prefixEvens : List ℕ := [0,5,17,50,155]

private def prefixClear (primeBits : ℕ) : ℕ :=
  let full := prefixLow (prefixBound+1)
  full ^^^ (prefixUnion (fun a => primeBits <<< a) prefixEvens &&& full)

private def prefixCoverOffsets : List ℕ := [8,7,0,1,14,19,2,28,94,68,52,229,73,139,43,47,119,299,544,130,929,4,25,29,74,209]

private def prefixCover : ℕ :=
  prefixUnion (fun a => prefixOddBits <<< (a+2)) prefixCoverOffsets

private def prefixFac : ℕ := 850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000000

private theorem prefixFac_eq : prefixFac = Nat.factorial 71 := by decide

private def prefixPrimeOK (n : ℕ) : Bool :=
  if n ≤ 71 then decide n.Prime else decide (n.gcd prefixFac = 1)

private theorem prefixPrimeOK_iff (n : ℕ) (hn : n ≤ 5119) :
    prefixPrimeOK n = true ↔ n.Prime := by
  by_cases h : n ≤ 71
  · simp [prefixPrimeOK, h]
  simp only [prefixPrimeOK, if_neg h, decide_eq_true_eq]
  constructor
  · intro hg
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hds hdvd
    have hsqrt : Nat.sqrt n < 72 := Nat.sqrt_lt.mpr (by omega)
    have hbound : d ≤ 71 := by omega
    have hdf : d ∣ prefixFac := prefixFac_eq.symm ▸ Nat.dvd_factorial (by omega) hbound
    have hdg := Nat.dvd_gcd hdvd hdf
    rw [hg] at hdg
    have := Nat.dvd_one.mp hdg
    omega
  · intro hp
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left n prefixFac) with hg | hg
    · exact hg
    · have hf := Nat.gcd_dvd_right n prefixFac
      rw [hg, prefixFac_eq] at hf
      exact (h (hp.dvd_factorial.mp hf)).elim

private def prefixPrimeBlock (b : ℕ) : Bool :=
  (List.range 64).all (fun j =>
    let i := 64*b+j
    prefixPrimeBits.testBit i == prefixPrimeOK (2*i+1))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB0 : prefixPrimeBlock 0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB1 : prefixPrimeBlock 1 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB2 : prefixPrimeBlock 2 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB3 : prefixPrimeBlock 3 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB4 : prefixPrimeBlock 4 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB5 : prefixPrimeBlock 5 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB6 : prefixPrimeBlock 6 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB7 : prefixPrimeBlock 7 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB8 : prefixPrimeBlock 8 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB9 : prefixPrimeBlock 9 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB10 : prefixPrimeBlock 10 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB11 : prefixPrimeBlock 11 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB12 : prefixPrimeBlock 12 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB13 : prefixPrimeBlock 13 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB14 : prefixPrimeBlock 14 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB15 : prefixPrimeBlock 15 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB16 : prefixPrimeBlock 16 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB17 : prefixPrimeBlock 17 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB18 : prefixPrimeBlock 18 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB19 : prefixPrimeBlock 19 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB20 : prefixPrimeBlock 20 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB21 : prefixPrimeBlock 21 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB22 : prefixPrimeBlock 22 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB23 : prefixPrimeBlock 23 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB24 : prefixPrimeBlock 24 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB25 : prefixPrimeBlock 25 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB26 : prefixPrimeBlock 26 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB27 : prefixPrimeBlock 27 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB28 : prefixPrimeBlock 28 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB29 : prefixPrimeBlock 29 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB30 : prefixPrimeBlock 30 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB31 : prefixPrimeBlock 31 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB32 : prefixPrimeBlock 32 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB33 : prefixPrimeBlock 33 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB34 : prefixPrimeBlock 34 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB35 : prefixPrimeBlock 35 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB36 : prefixPrimeBlock 36 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB37 : prefixPrimeBlock 37 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB38 : prefixPrimeBlock 38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem prefixB39 : prefixPrimeBlock 39 = true := by decide +kernel

private theorem prefixPrimeBlock_all : (List.range 40).all prefixPrimeBlock = true := by
  have h : List.range 40 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39] := by decide
  rw [h]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    prefixB0, prefixB1, prefixB2, prefixB3, prefixB4, prefixB5, prefixB6, prefixB7, prefixB8, prefixB9, prefixB10, prefixB11, prefixB12, prefixB13, prefixB14, prefixB15, prefixB16, prefixB17, prefixB18, prefixB19, prefixB20, prefixB21, prefixB22, prefixB23, prefixB24, prefixB25, prefixB26, prefixB27, prefixB28, prefixB29, prefixB30, prefixB31, prefixB32, prefixB33, prefixB34, prefixB35, prefixB36, prefixB37, prefixB38, prefixB39]

private theorem prefixOffsets_good {a : ℕ} (ha : a ∈ prefixCoverOffsets) :
    (2*a+3).Prime := by
  have h : prefixCoverOffsets.all (fun a => decide ((2*a+3).Prime)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prefixRecurrenceCheck :
    prefixOddBits = prefixClear prefixPrimeBits &&&
      ((prefixOddBits <<< 1) ^^^ (prefixLow (prefixBound+1))) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem prefixCoverCheck :
    prefixCover &&& (prefixLow (prefixBound+1) ^^^ prefixLow 157) =
      (prefixLow (prefixBound+1) ^^^ prefixLow 157) := by
  decide +kernel

private theorem prefixLow_bit (b i : ℕ) :
    (prefixLow b).testBit i = decide (i < b) := by
  simpa [prefixLow, Nat.shiftLeft_eq] using Nat.testBit_two_pow_sub_one b i

private theorem prefixUnion_bit (f : ℕ → ℕ) (as : List ℕ) (i : ℕ) :
    (prefixUnion f as).testBit i = true ↔ ∃ a ∈ as, (f a).testBit i = true := by
  induction as with
  | nil => simp [prefixUnion]
  | cons a as ih =>
      simp only [prefixUnion, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · rintro (ha | ⟨b, hb, h⟩)
        · exact ⟨a, Or.inl rfl, ha⟩
        · exact ⟨b, Or.inr hb, h⟩
      · rintro ⟨b, rfl | hb, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨b, hb, h⟩

private theorem prefixPrime_bit (i : ℕ) (hi : i ≤ prefixBound) :
    prefixPrimeBits.testBit i = true ↔ (2*i+1).Prime := by
  change i ≤ 2500 at hi
  let b := i/64
  let j := i%64
  have hb : b ∈ List.range 40 := List.mem_range.mpr (by dsimp [b]; omega)
  have hj : j ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (List.all_eq_true.mp prefixPrimeBlock_all b hb) j hj
  have hi' : 64*b+j=i := Nat.div_add_mod i 64
  have he : prefixPrimeBits.testBit i = prefixPrimeOK (2*i+1) := by
    have hh := beq_iff_eq.mp h
    change prefixPrimeBits.testBit (64*b+j) = prefixPrimeOK (2*(64*b+j)+1) at hh
    rwa [hi'] at hh
  rw [he, prefixPrimeOK_iff _ (by omega)]

private theorem prefixClear_bit (i : ℕ) (hi : i ≤ prefixBound) :
    (prefixClear prefixPrimeBits).testBit i = true ↔
      ¬ ∃ a ∈ prefixEvens, a ≤ i ∧ (2*(i-a)+1).Prime := by
  have hfull : (prefixLow (prefixBound+1)).testBit i = true := by
    rw [prefixLow_bit, decide_eq_true_eq]
    omega
  simp only [prefixClear, Nat.testBit_xor, Nat.testBit_and, hfull, Bool.true_xor, Bool.and_true]
  rw [Bool.not_eq_true', ← Bool.not_eq_true, prefixUnion_bit]
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h ⟨a, ha, hai, hp⟩
    exact h ⟨a, ha, hai, (prefixPrime_bit _ (by omega)).2 hp⟩
  · intro h ⟨a, ha, hai, hp⟩
    exact h ⟨a, ha, hai, (prefixPrime_bit _ (by omega)).1 hp⟩

private theorem prefixOdd_bit (i : ℕ) (hi : i ≤ prefixBound) :
    prefixOddBits.testBit i = true ↔
      (0 < i → prefixOddBits.testBit (i-1) = false) ∧
      ¬ ∃ a ∈ prefixEvens, a ≤ i ∧ (2*(i-a)+1).Prime := by
  have hcert : prefixOddBits =
      prefixClear prefixPrimeBits &&&
        ((prefixOddBits <<< 1) ^^^ (prefixLow (prefixBound+1))) := by
    exact prefixRecurrenceCheck
  have hfull : (prefixLow (prefixBound+1)).testBit i = true := by
    rw [prefixLow_bit, decide_eq_true_eq]
    omega
  have hb := congrArg (fun n : ℕ => n.testBit i) hcert
  change prefixOddBits.testBit i =
    (prefixClear prefixPrimeBits &&& ((prefixOddBits <<< 1) ^^^
      (prefixLow (prefixBound+1)))).testBit i at hb
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, hfull] at hb
  rw [hb, Bool.and_eq_true, prefixClear_bit _ hi, Bool.xor_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hn⟩
    exact ⟨fun hl => Bool.of_not_eq_true fun ho => hn ⟨hl, ho⟩, hc⟩
  · rintro ⟨ho, hc⟩
    refine ⟨hc, fun ⟨hl, hb⟩ => ?_⟩
    have hf := ho hl
    simp [hb] at hf

private theorem prefixCover_bit (i : ℕ) (hlo : 157 ≤ i) (hhi : i ≤ prefixBound) :
    ∃ a ∈ prefixCoverOffsets, a+2 ≤ i ∧
      prefixOddBits.testBit (i-(a+2)) = true := by
  let mask := prefixLow (prefixBound+1) ^^^ prefixLow 157
  have hcert : prefixCover &&& mask = mask := by
    exact prefixCoverCheck
  have hmask : mask.testBit i = true := by
    have hlow : ¬ i < 157 := by omega
    have hhigh : i < prefixBound+1 := by omega
    simp [mask, Nat.testBit_xor, prefixLow_bit, hlow, hhigh]
  have hb := congrArg (fun n : ℕ => n.testBit i) hcert
  change (prefixCover &&& mask).testBit i = mask.testBit i at hb
  rw [Nat.testBit_and, hmask, Bool.and_true, prefixCover, prefixUnion_bit] at hb
  obtain ⟨a, ha, hb⟩ := hb
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨a, ha, hb⟩

private theorem prefixEven_mem (e : ℕ) :
    e ∈ ([0,10,34,100,310] : List ℕ) ↔ ∃ a ∈ prefixEvens, e = 2*a := by
  have h : ([0,10,34,100,310] : List ℕ) = prefixEvens.map (2*·) := by decide
  rw [h, List.mem_map]
  simp only [eq_comm]

private theorem prefixOdd_mem {T : Set ℕ} (hT : IsTermSet T) {m : ℕ}
    (hprevious : ∀ n < m, n ∈ T → Even n → n ∈ ([0,10,34,100,310] : List ℕ))
    (hknown : ∀ e ∈ ([0,10,34,100,310] : List ℕ), e ∈ T) (i : ℕ)
    (hlt : 2*i+1 < m) (hhi : i ≤ prefixBound) :
    (2*i+1) ∈ T ↔ prefixOddBits.testBit i = true := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [sameParity_iff hT, prefixOdd_bit _ hhi]
    apply and_congr
    · have hrec (hi : 0 < i) :
          (2*i+1-2) ∈ T ↔ prefixOddBits.testBit (i-1) = true := by
        rw [show 2*i+1-2 = 2*(i-1)+1 by omega]
        exact ih (i-1) (by omega) (by omega) (by omega)
      constructor
      · intro h hi
        rw [← Bool.not_eq_true, ← hrec hi]
        exact h (by omega)
      · intro h h₂
        rw [hrec (by omega), Bool.not_eq_true]
        exact h (by omega)
    · constructor
      · intro h ⟨a, ha, hai, hp⟩
        apply h (2*a) (hknown _ ((prefixEven_mem _).2 ⟨a, ha, rfl⟩)) (by omega) (by omega)
        rwa [show 2*i+1 - 2*a = 2*(i-a)+1 by omega]
      · intro h k hk hki hpar hp
        have he : Even k := by rw [Nat.even_iff]; omega
        obtain ⟨a, ha, rfl⟩ := (prefixEven_mem _).1 (hprevious _ (by omega) hk he)
        exact h ⟨a, ha, by omega, by rwa [show 2*i+1 - 2*a = 2*(i-a)+1 by omega] at hp⟩

theorem prefix_even {T : Set ℕ} (hT : IsTermSet T)
    (hsmall : ∀ n ≤ 312, n ∈ T → Even n → n ∈ ([0,10,34,100,310] : List ℕ))
    (hknown : ∀ e ∈ ([0,10,34,100,310] : List ℕ), e ∈ T)
    {m : ℕ} (hm : m ∈ T) (he : Even m) (hb : m ≤ 5000) :
    m ∈ ([0,10,34,100,310] : List ℕ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m ≤ 312
    · exact hsmall _ hs hm he
    exfalso
    rw [Nat.even_iff] at he
    let i := m / 2
    have hmeq : m = 2*i := by dsimp [i]; omega
    have hib : i ≤ prefixBound := by change i ≤ 2500; omega
    obtain ⟨a, ha, hai, hbit⟩ := prefixCover_bit i (by omega) hib
    have hmem := (prefixOdd_mem hT (m := m)
      (fun n hn ht hen => ih n hn ht hen (by omega)) hknown
      (i-(a+2)) (by omega) (by omega)).2 hbit
    apply (hT m).mp hm _ hmem (by omega)
    rw [show m - (2*(i-(a+2))+1) = 2*a+3 by omega]
    exact prefixOffsets_good ha


end OMA.S_oeis_a025043

namespace A025043Modular

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem divisor_in_product {q : ℕ} (hq : q.Prime) (xs : List ℕ) :
    q ∣ xs.prod → ∃ d ∈ xs, q ∣ d := by
  induction xs with
  | nil =>
    intro h
    rw [List.prod_nil] at h
    exact (hq.ne_one (Nat.dvd_one.mp h)).elim
  | cons a xs ih =>
    rw [List.prod_cons, Nat.Prime.dvd_mul hq]
    rintro (ha | hx)
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨d, hd, hqd⟩ := ih hx
      exact ⟨d, by simp [hd], hqd⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem gcd_witness {xs : List ℕ} {m x M : ℕ} (hM : 0 < M)
    (hxs : ∀ d ∈ xs, d.Prime ∧ d ≤ 181)
    (h : 1 < ((M.gcd xs.prod).gcd (m % M + M - x % M))) :
    ∃ d : ℕ, d.Prime ∧ d ≤ 181 ∧ m % d = x % d := by
  let g := (M.gcd xs.prod).gcd (m % M + M - x % M)
  let q := g.minFac
  have hg : 1 < g := h
  have hp : q.Prime := Nat.minFac_prime (by omega : g ≠ 1)
  have hqd : q ∣ g := Nat.minFac_dvd g
  have hql : q ∣ M.gcd xs.prod := hqd.trans (Nat.gcd_dvd_left _ _)
  have hqM : q ∣ M := hql.trans (Nat.gcd_dvd_left _ _)
  have hqX : q ∣ m % M + M - x % M := hqd.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨d, hd, hqdd⟩ := divisor_in_product hp xs (hql.trans (Nat.gcd_dvd_right _ _))
  have hds := hxs d hd
  have hqe : q = d := ((Nat.dvd_prime hds.1).mp hqdd).resolve_left hp.ne_one
  refine ⟨d, hds.1, hds.2, ?_⟩
  rw [← hqe]
  have hleft : (m % M + M) % q = m % q := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hqM, Nat.add_zero, Nat.mod_mod,
      Nat.mod_mod_of_dvd _ hqM]
  have hle : x % M ≤ m % M + M := by
    have := Nat.mod_lt x hM
    omega
  calc
    m % q = (m % M + M) % q := hleft.symm
    _ = ((m % M + M - x % M) + x % M) % q := by rw [Nat.sub_add_cancel hle]
    _ = x % q := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hqX, Nat.zero_add, Nat.mod_mod,
        Nat.mod_mod_of_dvd _ hqM]

end A025043Modular

namespace A025043CoverSmall


set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def trialPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,61,181]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def evenTerms : List ℕ := [0,10,34,100,310]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def Covered (m : ℕ) : Prop :=
  ∃ p n : ℕ, p.Prime ∧ (p + 4*n + 2).Prime ∧ p % 2 = 1 ∧ p + 4*n + 2 + 491 < m ∧
    ∀ j ≤ n, ∀ e ∈ evenTerms, ∃ d : ℕ, d.Prime ∧ d ≤ 181 ∧ m % d = (p + 4*j + e) % d

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def divisorProduct : ℕ := 402387260077093773543702433923003985719374864210714632543799910429938512398629020592044208486969404800479988610197196058631666872994808558901323829669944590997424504087073759918823627727188732519779505950995276120874975462497043601418278094646496291056393887437886487337119181045825783647849977012476632889835955735432513185323958463075557409114262417474349347553428646576611667797396668820291207379143853719588249808126867838374559731746136085379534524221586593201928090878297308431392844403281231558611036976801357304216168747609675871348312025478589320767169132448426236131412508780208000261683151027341827977704784635868170164365024153691398281264810213092761244896359928705114964975419909342221566832572080821333186116811553615836546984046708975602900950537616475847728421889679646244945160765353408198901385442487984959953319101723355556602139450399736280750137837615307127761926849034352625200015888535147331611702103968175921510907788019393178114194545257223865541461062892187960223838971476088506276862967146674697562911234082439208160153780889893964518263243671616762179168909779911903754031274622289988005195444414282012187361745992642956581746628302955570299024324153181617210465832036786906117260158783520751516284225540265170483304226143974286933061690897968482590125458327168226458066526769958652682272807075781391858178889652208164348344825993266043367660176999612831860788386150279465955131156552036093988180612138558600301435694527224206344631797460594682573103790084024432438465657245014402821885252470935190620929023136493273497565513958720559654228749774011413346962715422845862377387538230483865688976461927383814900140767310446640259899490222221765904339901886018566526485061799702356193897017860040811889729918311021171229845901641921068884387121855646124960798722908519296819372388642614839657382291123125024186649353143970137428531926649875337218940694281434118520158014123344828015051399694290153483077644569099073152433278288269864602789864321139083506217095002597389863554277196742822248757586765752344220207573630569498825087968928162753848863396909959826280956121450994871701244516461260379029309120889086942028510640182154399457156805941872748998094254742173582401063677404595741785160829230135358081840096996372524230560855903700624271243416909004153690105933983835777939410970027753472000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem divisorProduct_valid : divisorProduct = Nat.factorial 1000 := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def smallDivisorProduct : ℕ := 263130836933693530167218012160000000

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem smallDivisorProduct_valid : smallDivisorProduct = Nat.factorial 32 := by decide

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem prime_of_coprime_factorial {n k F : ℕ} (hn : 2 ≤ n)
    (hbound : n ≤ k*k) (hgcd : n.gcd F = 1) (hF : F = Nat.factorial k) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro d hd hds hdvd
  have hdk : d ≤ k := calc
    d ≤ Nat.sqrt n := hds
    _ ≤ Nat.sqrt (k*k) := Nat.sqrt_le_sqrt hbound
    _ = k := Nat.sqrt_eq k
  have hdF : d ∣ F := hF.symm ▸ Nat.dvd_factorial (by omega) hdk
  have hdg := Nat.dvd_gcd hdvd hdF
  rw [hgcd] at hdg
  have := Nat.dvd_one.mp hdg
  omega

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def primeOK (n : ℕ) : Bool :=
  if n ≤ 32 then decide n.Prime
  else if n ≤ 1000 then decide (n.gcd smallDivisorProduct = 1)
  else decide (n ≤ 1000000 ∧ n.gcd divisorProduct = 1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem primeOK_sound {n : ℕ} (h : primeOK n = true) : n.Prime := by
  by_cases hsmall : n ≤ 32
  · simpa only [primeOK, if_pos hsmall, decide_eq_true_eq] using h
  by_cases hmid : n ≤ 1000
  · simp only [primeOK, if_neg hsmall, if_pos hmid, decide_eq_true_eq] at h
    exact prime_of_coprime_factorial (by omega) (by omega) h smallDivisorProduct_valid
  · simp only [primeOK, if_neg hsmall, if_neg hmid, decide_eq_true_eq] at h
    exact prime_of_coprime_factorial (by omega) h.1 h.2 divisorProduct_valid


set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def afterCutoff (M r : ℕ) : ℕ :=
  let k := if r ≤ 5000 then (5000 - r) / M + 1 else 0
  let t := r + k * M
  if t % 2 = 0 then t else t + M

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma afterCutoff_le (m M : ℕ) (he : m % 2 = 0) (hc : 5000 < m) :
    afterCutoff M (m % M) ≤ m := by
  let r := m % M
  let k := if r ≤ 5000 then (5000 - r) / M + 1 else 0
  let t := r + k * M
  change (if t % 2 = 0 then t else t + M) ≤ m
  have hm : r + (m / M) * M = m := by
    simpa [r, Nat.mul_comm] using Nat.mod_add_div m M
  have hk : k ≤ m / M := by
    by_cases hr : r ≤ 5000
    · change (if r ≤ 5000 then (5000 - r) / M + 1 else 0) ≤ m / M
      rw [if_pos hr]
      have hlt : 5000 - r < (m / M) * M := by omega
      exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)
    · simp [k, hr]
  have ht : t ≤ m := by
    have hmulk := Nat.mul_le_mul_right M hk
    dsimp [t]
    omega
  by_cases hte : t % 2 = 0
  · simpa [hte] using ht
  · rw [if_neg hte]
    have hklt : k < m / M := by
      by_contra h
      have hke : k = m / M := by omega
      have htm : t = m := by simpa [t, hke] using hm
      exact hte (by simpa [htm] using he)
    have hmul := Nat.mul_le_mul_right M (show k + 1 ≤ m / M by omega)
    rw [Nat.add_mul, one_mul] at hmul
    dsimp [t]
    omega


set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private abbrev Row := ℕ × Option (ℕ × ℕ)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def gapOK (M r p n : ℕ) : Bool :=
  ((primeOK p && primeOK (p + 4*n + 2)) &&
    decide (p % 2 = 1 ∧ p + 4*n + 2 + 491 < afterCutoff M r)) &&
  (decide (0 < M) && (List.range (n + 1)).all (fun j => evenTerms.all (fun e =>
    decide (1 < (M.gcd trialPrimes.prod).gcd (r + M - (p + 4*j + e) % M)))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma gapOK_sound {m M p n : ℕ} (he : m % 2 = 0) (hc : 5000 < m)
    (h : gapOK M (m % M) p n = true) : Covered m := by
  rw [gapOK, Bool.and_eq_true_iff] at h
  rcases h with ⟨hprime, htest⟩
  obtain ⟨hboth, hparity⟩ := Bool.and_eq_true_iff.mp hprime
  obtain ⟨hp, hp2⟩ := Bool.and_eq_true_iff.mp hboth
  obtain ⟨hpOdd, hpBound⟩ := of_decide_eq_true hparity
  obtain ⟨hM, htest⟩ := Bool.and_eq_true_iff.mp htest
  refine ⟨p, n, primeOK_sound hp, primeOK_sound hp2, hpOdd,
    lt_of_lt_of_le hpBound (afterCutoff_le m M he hc), ?_⟩
  intro j hj e he
  have h1 := List.all_eq_true.mp htest j (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 e he
  have htrial : trialPrimes.all (fun d => decide (d.Prime ∧ d ≤ 181)) = true := by decide
  exact A025043Modular.gcd_witness (of_decide_eq_true hM)
    (fun d hd => of_decide_eq_true (List.all_eq_true.mp htrial d hd)) (of_decide_eq_true h2)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def rowOK (M : ℕ) (next : List ℕ) (row : Row) : Bool :=
  match row.2 with
  | none => next.contains row.1
  | some (p, n) => gapOK M row.1 p n



set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private abbrev Block := ℕ × List ℕ

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def codeRow (r code : ℕ) : Row :=
  if code = 0 then (r, none) else (r, some (code % 1000000, code / 1000000))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blockOK (M f : ℕ) (next : List ℕ) (b : Block) : Bool :=
  (b.2.length == f) &&
    ((List.range f).zip b.2).all (fun (i, code) =>
      rowOK (M * f) next (codeRow (b.1 + i*M) code))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma lookupBlock {M f r i : ℕ} {next codes : List ℕ}
    (h : blockOK M f next (r, codes) = true) (hi : i < f) :
    ∃ code, rowOK (M * f) next (codeRow (r + i*M) code) = true := by
  rw [blockOK, Bool.and_eq_true_iff] at h
  have hlen : codes.length = f := beq_iff_eq.mp h.1
  have hi' : i < codes.length := by omega
  have hzip : i < ((List.range f).zip codes).length := by simp [hlen, hi]
  have hmem : (i, codes[i]) ∈ (List.range f).zip codes := by
    have hmem := List.getElem_mem (l := (List.range f).zip codes) hzip
    simpa only [List.getElem_zip, List.getElem_range] using hmem
  exact ⟨codes[i], List.all_eq_true.mp h.2 _ hmem⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma applyCompactStage (m M f : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (prev next : List ℕ) (blocks : List Block)
    (hM : 0 < M) (hf : 0 < f) (hm : m % M ∈ prev)
    (halign : blocks.map Prod.fst = prev)
    (hchecked : blocks.all (blockOK M f next) = true) :
    Covered m ∨ m % (M * f) ∈ next := by
  let r := m % (M * f)
  have hrlt : r < M * f := Nat.mod_lt _ (Nat.mul_pos hM hf)
  have hred : r % M = m % M := Nat.mod_mod_of_dvd _ (dvd_mul_right M f)
  have hdiv : r / M < f := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hrlt)
  have hdecomp : r = m % M + (r / M) * M := by
    simpa [hred, Nat.mul_comm] using (Nat.mod_add_div r M).symm
  rw [← halign] at hm
  obtain ⟨⟨a, codes⟩, hb, ha⟩ := List.mem_map.mp hm
  change a = m % M at ha
  subst a
  obtain ⟨code, hrow⟩ := lookupBlock (List.all_eq_true.mp hchecked _ hb) hdiv
  rw [← hdecomp] at hrow
  by_cases hzero : code = 0
  · exact Or.inr (by simpa [codeRow, hzero, rowOK, r] using hrow)
  · exact Or.inl (gapOK_sound he hc (by simpa [codeRow, hzero, rowOK, r] using hrow))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma concatOK {α : Type} {f : α → Bool} {a b : List α}
    (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  simp [List.all_append, ha, hb]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def StageTransition (M f : ℕ) (next parents : List ℕ) : Prop :=
  ∀ m : ℕ, m % 2 = 0 → 5000 < m → m % M ∈ parents →
    Covered m ∨ m % (M * f) ∈ next

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem transitionOfBlocks {M f : ℕ} {next : List ℕ} {blocks : List Block}
    (hM : 0 < M) (hf : 0 < f) (hchecked : blocks.all (blockOK M f next) = true) :
    StageTransition M f next (blocks.map Prod.fst) := by
  intro m he hc hm
  exact applyCompactStage m M f he hc _ next blocks hM hf hm rfl hchecked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem transitionAppend {M f : ℕ} {next a b : List ℕ}
    (ha : StageTransition M f next a) (hb : StageTransition M f next b) :
    StageTransition M f next (a ++ b) := by
  intro m he hc hm
  rcases List.mem_append.mp hm with h | h
  · exact ha m he hc h
  · exact hb m he hc h


set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors0 : List ℕ := [0]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors1 : List ℕ := [0,1,2]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks1_0 : List Block :=
  [(0, [0,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks1_0_ok :
    blocks1_0.all (blockOK 1 3 survivors1) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks1_0_transition :
    StageTransition 1 3 survivors1 (blocks1_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks1_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents1 : List ℕ :=
  (blocks1_0.map Prod.fst)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents1_align : parents1 = survivors0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents1_step :
    StageTransition 1 3 survivors1 parents1 :=
  blocks1_0_transition

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors2 : List ℕ := [3,1,4,7,10,2,5,8,11,14]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks2_0 : List Block :=
  [(0, [5,0,11,29,17]),
   (1, [0,0,0,0,3]),
   (2, [0,0,0,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks2_0_ok :
    blocks2_0.all (blockOK 3 5 survivors2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks2_0_transition :
    StageTransition 3 5 survivors2 (blocks2_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks2_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents2 : List ℕ :=
  (blocks2_0.map Prod.fst)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents2_align : parents2 = survivors1 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents2_step :
    StageTransition 3 5 survivors2 parents2 :=
  blocks2_0_transition

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors3 : List ℕ := [63,46,76,4,34,67,97,40,55,70,85,100,32,62,5,20,35,50,65,80,8,38,53,68,83,98,11,41,74,104]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks3_0 : List Block :=
  [(3, [17,11,5,41,0,29,3]),
   (1, [191,101,3,0,41,0,71]),
   (4, [0,419,0,29,149,59,3]),
   (7, [197,107,17,3,0,1427,0]),
   (10, [3,5,0,0,0,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks3_0_ok :
    blocks3_0.all (blockOK 15 7 survivors3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks3_0_transition :
    StageTransition 15 7 survivors3 (blocks3_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks3_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks3_1 : List Block :=
  [(2, [17,137,0,1427,0,197,107]),
   (5, [0,0,0,0,0,0,5]),
   (8, [0,3,0,0,0,0,0]),
   (11, [0,41,0,71,191,101,11]),
   (14, [29,149,59,179,0,419,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks3_1_ok :
    blocks3_1.all (blockOK 15 7 survivors3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks3_1_transition :
    StageTransition 15 7 survivors3 (blocks3_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks3_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents3 : List ℕ :=
  ((blocks3_0.map Prod.fst) ++ (blocks3_1.map Prod.fst))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents3_align : parents3 = survivors2 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents3_step :
    StageTransition 15 7 survivors3 parents3 :=
  (transitionAppend blocks3_0_transition blocks3_1_transition)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors4 : List ℕ := [109,529,34,769,727,40,145,250,460,565,670,775,880,1090,55,265,370,475,580,790,895,1000,1105,70,175,280,385,595,700,805,910,1120,85,295,400,505,610,715,925,1030,1135,100,205,310,415,625,730,835,940,1045,32,692,950,1055,440,1070,245,665,770,890,170,485,1010,395,815,1130,8,428,533,743,848,953,1058,563,668,1088,263,473,578,893,998,1103,68,173,593,1118,188,503,608,713,923,1133,98,203,308,413,518,623,728,833,938,1043,956,461,494,914,419,1154]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_0 : List Block :=
  [(63, [41,179,1004903,3,197,5,11,17,419,29,101]),
   (46, [881,821,3,41,311,1001601,191,461,71,11,281]),
   (76, [1005861,191,461,71,11,281,881,821,3,41,311])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_0_ok :
    blocks4_0.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_0_transition :
    StageTransition 105 11 survivors4 (blocks4_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_1 : List Block :=
  [(4, [179,0,59,659,269,0,149,419,29,3,239]),
   (34, [0,149,419,29,3,239,179,0,59,659,269]),
   (67, [1001097,17,617,227,3,107,1697,1000677,2237,197,137])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_1_ok :
    blocks4_1.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_1_transition :
    StageTransition 105 11 survivors4 (blocks4_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_2 : List Block :=
  [(97, [107,1001367,1004937,2237,197,137,0,17,617,227,3]),
   (40, [0,0,0,3,0,0,0,0,0,5,0]),
   (55, [0,5,0,0,0,0,3,0,0,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_2_ok :
    blocks4_2.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_2_transition :
    StageTransition 105 11 survivors4 (blocks4_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_3 : List Block :=
  [(70, [0,0,0,0,5,0,0,0,0,3,0]),
   (85, [0,3,0,0,0,0,0,5,0,0,0]),
   (100, [0,0,0,0,3,0,0,0,0,0,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_3_ok :
    blocks4_3.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_3_transition :
    StageTransition 105 11 survivors4 (blocks4_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_4 : List Block :=
  [(32, [0,2237,197,137,1002713,17,617,227,827,107,1001033]),
   (62, [17,617,227,827,107,1697,0,2237,197,137,1001063]),
   (5, [3251,1000061,5,101,3671,311,1001741,521,1002011,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_4_ok :
    blocks4_4.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_4_transition :
    StageTransition 105 11 survivors4 (blocks4_4.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_4_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_5 : List Block :=
  [(20, [1000031,1061,11,3581,0,5,431,1001861,641,1002131,0]),
   (35, [1003511,1000151,0,1002671,1001621,1000571,0,0,5,1000991,1004561]),
   (50, [5,1091,41,1301,1002791,1001741,461,1721,0,1931,881])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_5_ok :
    blocks4_5.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_5_transition :
    StageTransition 105 11 survivors4 (blocks4_5.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_5_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_6 : List Block :=
  [(65, [1001231,0,1003691,5,0,1000541,1001861,1000751,1002011,0,1002281]),
   (80, [1000031,1001291,71,0,281,3851,5,0,1003181,1002131,0]),
   (8, [0,1049,2309,3,0,0,419,0,0,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_6_ok :
    blocks4_6.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_6_transition :
    StageTransition 105 11 survivors4 (blocks4_6.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_6_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_7 : List Block :=
  [(38, [2129,3389,29,1289,239,0,0,4019,659,3,0]),
   (53, [3299,3,0,149,0,0,1619,569,0,0,0]),
   (68, [0,0,59,1319,3,0,2789,4049,2999,1949,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_7_ok :
    blocks4_7.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_7_transition :
    StageTransition 105 11 survivors4 (blocks4_7.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_7_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_8 : List Block :=
  [(83, [1019,0,1229,179,0,0,0,3,0,809,0]),
   (98, [0,0,0,0,0,0,0,0,0,0,3]),
   (11, [461,71,11,107,881,821,101,41,311,0,191])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_8_ok :
    blocks4_8.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_8_transition :
    StageTransition 105 11 survivors4 (blocks4_8.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_8_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks4_9 : List Block :=
  [(41, [821,101,41,137,0,191,461,71,11,281,881]),
   (74, [29,1289,239,179,0,59,659,269,0,149,419]),
   (104, [59,659,269,0,149,419,29,1289,239,179,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_9_ok :
    blocks4_9.all (blockOK 105 11 survivors4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks4_9_transition :
    StageTransition 105 11 survivors4 (blocks4_9.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks4_9_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents4 : List ℕ :=
  ((((blocks4_0.map Prod.fst) ++ (blocks4_1.map Prod.fst)) ++ ((blocks4_2.map Prod.fst) ++ ((blocks4_3.map Prod.fst) ++ (blocks4_4.map Prod.fst)))) ++ (((blocks4_5.map Prod.fst) ++ (blocks4_6.map Prod.fst)) ++ ((blocks4_7.map Prod.fst) ++ ((blocks4_8.map Prod.fst) ++ (blocks4_9.map Prod.fst)))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents4_align : parents4 = survivors3 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents4_step :
    StageTransition 105 11 survivors4 parents4 :=
  (transitionAppend (transitionAppend (transitionAppend blocks4_0_transition blocks4_1_transition) (transitionAppend blocks4_2_transition (transitionAppend blocks4_3_transition blocks4_4_transition))) (transitionAppend (transitionAppend blocks4_5_transition blocks4_6_transition) (transitionAppend blocks4_7_transition (transitionAppend blocks4_8_transition blocks4_9_transition))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors5 : List ℕ := [5884,7039,8614,9769,34,1189,12319,13474,6970,2455,8230,10540,11695,12850,1405,3715,460,3925,5080,6235,14320,6340,7495,8650,13270,5290,6445,11065,13375,14530,6550,7705,13480,14635,6655,7810,8965,14740,2245,4555,8020,12640,6985,12760,13915,265,4885,7195,8350,10765,11920,14230,475,6250,8560,13180,14335,4045,6355,7510,14440,4255,5410,10030,6670,7825,8980,13600,2155,10240,11395,12550,3415,4570,11500,13810,3535,9310,11620,175,2485,5950,8260,11725,12880,3745,6055,8365,385,2695,6160,7315,11935,13090,5215,8680,700,1855,3010,4165,7630,11095,12355,8995,10150,12460,6895,14980,85,5860,2605,11845,1555,3865,14260,1660,7435,10900,12055,13210,4075,9850,12160,1870,5335,8800,11110,12265,925,3235,11320,2185,4495,5650,7960,8065,11530,12685,13840,100,1255,5875,8185,10495,11650,13960,205,1360,2515,3670,4825,7135,8290,9445,10600,12910,14065,310,1465,2620,3775,6085,7240,8395,9550,10705,11860,13015,415,1570,3880,5035,6190,8500,9655,10810,11965,625,2935,6400,9865,11020,12175,13330,4195,5350,8815,9970,11125,12280,1990,5455,7765,8920,11230,12385,13540,14695,2095,4405,5560,6715,7870,11335,14800,1045,3355,7975,9130,10285,13750,32,6440,8,13868,1583,2738,5048,6308,5468,6728,5678,5288,6443,8018,2573,4883,6038,6248,6668,2153,5618,6878,5948,593,8678,14453,8588,10163,6908,98,1253,3563,5873,8183,9338,10493,11648,13958,2513,4823,7133,8288,9443,14063,308,1463,7238,8393,9548,11858,1568,3878,8498,2828,3983,5138,6293,8603,9758,10913,14378,2933,6398,7553,9863,12173,3038,5348,6503,7658,8813,9968,13433,833,5453,6608,8918,11228,12383,13538,938,4403,5558,12488,1043,7973,12593,13748,10889,2309]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_0 : List Block :=
  [(109, [179,3,149,4229,1289,0,0,269,59,239,29,599,1949]),
   (529, [599,1949,179,3,149,4229,1289,0,0,269,59,239,29])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_0_ok :
    blocks5_0.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_0_transition :
    StageTransition 1155 13 survivors5 (blocks5_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_1 : List Block :=
  [(34, [0,0,269,59,239,29,599,1949,179,3,149,4229,1289]),
   (769, [59,239,29,599,1949,179,3,149,4229,1289,0,0,269])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_1_ok :
    blocks5_1.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_1_transition :
    StageTransition 1155 13 survivors5 (blocks5_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_2 : List Block :=
  [(727, [17,197,1010903,1000947,347,137,1001097,107,2237,857,1427,3,227]),
   (40, [1005981,1014731,1003691,1017041,1003181,1151,0,5,1002131,1001361,1004441,3671,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_2_ok :
    blocks5_2.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_2_transition :
    StageTransition 1155 13 survivors5 (blocks5_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_3 : List Block :=
  [(145, [1008011,5,0,1002131,101,1004441,3,0,311,0,0,0,1000331]),
   (250, [3,0,1012911,0,1003691,1001361,1000031,3671,5,1005981,1004651,8291,1006961])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_3_ok :
    blocks5_3.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_3_transition :
    StageTransition 1155 13 survivors5 (blocks5_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_4 : List Block :=
  [(460, [0,3,1001291,0,0,0,1006211,1016411,1002551,5,1010831,4091,0]),
   (565, [1014401,1000541,1016411,5,521,0,0,0,3,1009781,1007451,0,1000751])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_4_ok :
    blocks5_4.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_4_transition :
    StageTransition 1155 13 survivors5 (blocks5_4.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_4_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_5 : List Block :=
  [(670, [1002011,1015661,3,1017971,0,0,1006421,4091,1008731,0,5,0,0]),
   (775, [1008641,1000751,1016921,1003061,5,0,0,1007681,1000941,3,3251,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_5_ok :
    blocks5_5.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_5_transition :
    StageTransition 1155 13 survivors5 (blocks5_5.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_5_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_6 : List Block :=
  [(880, [1023761,1009901,1002011,3,1004021,0,0,0,1008641,1025111,1011251,5,0]),
   (1090, [1023971,0,9341,0,3,1014731,0,101,1003181,1002411,0,4721,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_6_ok :
    blocks5_6.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_6_transition :
    StageTransition 1155 13 survivors5 (blocks5_6.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_6_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_7 : List Block :=
  [(55, [3,1000031,1015901,1002341,11,1004651,0,1000991,5,1003301,1019471,0,0]),
   (265, [0,3,1016411,1002551,0,1004561,0,0,431,5,1019681,1005821,9461])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_7_ok :
    blocks5_7.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_7_transition :
    StageTransition 1155 13 survivors5 (blocks5_7.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_7_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_8 : List Block :=
  [(370, [1006311,1009391,1004021,5,1003511,1481,1000151,1021991,3,0,0,4001,0]),
   (475, [0,1000151,3,1032491,431,0,1015271,0,641,1009391,5,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_8_ok :
    blocks5_8.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_8_transition :
    StageTransition 1155 13 survivors5 (blocks5_8.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_8_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_9 : List Block :=
  [(580, [1029131,1015271,1008831,0,5,0,0,4001,1002671,3,1010651,1004211,0]),
   (790, [1002131,1009811,1001621,0,0,5,1000571,1004211,0,2111,3,4421,1013171])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_9_ok :
    blocks5_9.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_9_transition :
    StageTransition 1155 13 survivors5 (blocks5_9.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_9_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_10 : List Block :=
  [(895, [1014431,1000571,1016741,1003181,3,0,0,0,1061,1009811,3371,0,5]),
   (1000, [1002341,0,1002131,1018301,1004441,2111,5,11,0,0,0,3,1013681])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_10_ok :
    blocks5_10.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_10_transition :
    StageTransition 1155 13 survivors5 (blocks5_10.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_10_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_11 : List Block :=
  [(1105, [5,12611,0,0,1061,3,3371,1008011,1018211,0,3581,0,1001291]),
   (70, [1028621,3,1030931,0,1003511,1001181,1005521,1021991,0,5,0,1008111,1012451])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_11_ok :
    blocks5_11.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_11_transition :
    StageTransition 1155 13 survivors5 (blocks5_11.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_11_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_12 : List Block :=
  [(175, [0,1000151,0,5,1000131,0,1002441,0,3,1009391,0,0,1009371]),
   (280, [1001621,1015271,3,0,1033751,0,1000061,0,1002371,1001601,5,1003911,1006991])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_12_ok :
    blocks5_12.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_12_transition :
    StageTransition 1155 13 survivors5 (blocks5_12.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_12_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_13 : List Block :=
  [(385, [0,1000061,0,1002371,5,0,0,1001321,1017491,3,0,0,1000571]),
   (595, [1008461,1000271,1016741,1032911,0,5,1021061,0,1023671,1009811,3,1011821,1005381])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_13_ok :
    blocks5_13.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_13_transition :
    StageTransition 1155 13 survivors5 (blocks5_13.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_13_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_14 : List Block :=
  [(700, [0,0,0,0,3,1014341,0,1016651,1002791,0,1005101,1008741,5]),
   (805, [1014341,1003301,1016651,1002791,1013291,1005101,5,1001741,1000971,1004051,0,3,1000991])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_14_ok :
    blocks5_14.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_14_transition :
    StageTransition 1155 13 survivors5 (blocks5_14.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_14_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_15 : List Block :=
  [(910, [5,1015601,1001741,1018211,1004051,3,1006361,0,0,1024841,0,1021481,1013291]),
   (1120, [1024001,5,1009371,1012451,1004561,0,3,1000131,1009181,1002441,1005521,1000151,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_15_ok :
    blocks5_15.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_15_transition :
    StageTransition 1155 13 survivors5 (blocks5_15.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_15_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_16 : List Block :=
  [(85, [0,1000061,3,1002371,41,0,1002351,1006991,1000251,1009001,5,1005641,1000271]),
   (295, [1008161,1000271,0,3,1000251,1004591,1021061,1001231,461,1003541,0,5,1005081])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_16_ok :
    blocks5_16.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_16_transition :
    StageTransition 1155 13 survivors5 (blocks5_16.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_16_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_17 : List Block :=
  [(400, [1001741,0,1001231,0,1003541,5,1005851,3821,1008161,1721,3,1026641,0]),
   (505, [1014341,0,1016651,1002791,3,1005101,0,1007411,1005081,0,0,0,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_17_ok :
    blocks5_17.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_17_transition :
    StageTransition 1155 13 survivors5 (blocks5_17.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_17_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_18 : List Block :=
  [(610, [6551,1015601,1001741,0,1004051,1721,5,1016561,0,1931,0,3,1013291]),
   (715, [5,0,1016561,1005521,0,3,1021481,0,881,0,0,1006271,5501])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_18_ok :
    blocks5_18.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_18_transition :
    StageTransition 1155 13 survivors5 (blocks5_18.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_18_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_19 : List Block :=
  [(925, [0,5,0,10331,881,1005521,3,1001861,1091,0,1020341,1012451,1005711]),
   (1030, [3,0,1001861,0,0,2141,0,41,5,1002351,1005431,1000061,1013411])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_19_ok :
    blocks5_19.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_19_transition :
    StageTransition 1155 13 survivors5 (blocks5_19.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_19_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_20 : List Block :=
  [(1135, [1009001,1003631,5,1014951,1091,1005431,0,3,1301,0,0,0,1001321]),
   (100, [0,0,1001231,3,1003541,0,1005851,0,1008161,0,0,5,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_20_ok :
    blocks5_20.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_20_transition :
    StageTransition 1155 13 survivors5 (blocks5_20.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_20_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_21 : List Block :=
  [(205, [0,0,0,0,0,5,0,0,0,0,3,0,0]),
   (310, [0,0,0,0,3,0,0,0,0,0,0,0,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_21_ok :
    blocks5_21.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_21_transition :
    StageTransition 1155 13 survivors5 (blocks5_21.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_21_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_22 : List Block :=
  [(415, [0,0,1016561,0,0,0,5,0,0,0,0,3,1000601]),
   (625, [0,1000601,0,1005431,1019081,0,1021391,5,0,0,0,0,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_22_ok :
    blocks5_22.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_22_transition :
    StageTransition 1155 13 survivors5 (blocks5_22.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_22_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_23 : List Block :=
  [(730, [1029581,5,1001861,0,0,1020341,3,0,0,0,0,1027271,1013411]),
   (835, [3,0,1016981,1005641,0,1005431,0,0,5,0,0,0,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_23_ok :
    blocks5_23.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_23_transition :
    StageTransition 1155 13 survivors5 (blocks5_23.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_23_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_24 : List Block :=
  [(940, [1002281,0,5,0,0,0,0,3,1009001,0,1011311,1027481,0]),
   (1045, [0,3,0,1005851,1019501,1005641,0,0,0,5,1026431,0,1001231])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_24_ok :
    blocks5_24.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_24_transition :
    StageTransition 1155 13 survivors5 (blocks5_24.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_24_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_25 : List Block :=
  [(32, [0,347,137,1487,107,1001453,857,1001033,827,227,17,197,1000373]),
   (692, [1000433,227,17,197,1000073,11,347,137,1487,107,1001063,857,1001033])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_25_ok :
    blocks5_25.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_25_transition :
    StageTransition 1155 13 survivors5 (blocks5_25.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_25_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_26 : List Block :=
  [(950, [1002287,1000571,1000271,1000061,1000331,269,3671,5,521,311,101,1002281,1001291]),
   (1055, [1002551,5,521,311,101,5651,1003631,4931,1003691,1000271,1000061,1000331,1151])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_26_ok :
    blocks5_26.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_26_transition :
    StageTransition 1155 13 survivors5 (blocks5_26.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_26_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_27 : List Block :=
  [(440, [1001777,1000061,4001,1000031,1607,641,431,857,11,3167,1001291,1000601,5]),
   (1070, [1001291,1000601,5,1001741,1000751,4001,1000031,1487,641,431,1949,11,1002671])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_27_ok :
    blocks5_27.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_27_transition :
    StageTransition 1155 13 survivors5 (blocks5_27.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_27_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_28 : List Block :=
  [(245, [1001741,1000751,1004051,1000031,1000991,1002341,1000571,1001181,1000151,1002671,4127,1005801,5]),
   (665, [5009,5,1004561,1001621,9629,0,1000991,1001601,1000571,1003911,1000151,1002671,1010651])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_28_ok :
    blocks5_28.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_28_transition :
    StageTransition 1155 13 survivors5 (blocks5_28.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_28_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_29 : List Block :=
  [(770, [1000991,1003511,1000571,1005821,1000151,1002671,1004021,1013171,5,1004561,1000061,1021341,1002371]),
   (890, [2141,1931,1721,5,1000271,1000061,881,1002371,461,1005521,41,1005521,1001231])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_29_ok :
    blocks5_29.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_29_transition :
    StageTransition 1155 13 survivors5 (blocks5_29.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_29_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_30 : List Block :=
  [(170, [1005851,1005641,1301,1002011,1002281,1009781,1001861,5,1003691,1000751,1000541,1000331,1000601]),
   (485, [1006211,461,5,1000271,1000751,1000541,1000331,1000601,1005851,1005641,1004951,1002011,1002281])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_30_ok :
    blocks5_30.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_30_transition :
    StageTransition 1155 13 survivors5 (blocks5_30.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_30_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_31 : List Block :=
  [(1010, [1000751,1000541,1000331,1000601,1004451,1005407,1003727,1427,1002281,1000031,1001861,5,1003691]),
   (395, [281,71,2591,2381,1003637,1001231,4481,1000031,1002551,5,1000571,1004651,2000577])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_31_ok :
    blocks5_31.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_31_transition :
    StageTransition 1155 13 survivors5 (blocks5_31.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_31_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_32 : List Block :=
  [(815, [1004651,2000787,281,71,2591,2381,1000073,1003181,1002383,1000031,1000991,5,1000271]),
   (1130, [1001741,1000751,1002791,1003061,1000031,1877,5,1001543,2339,1000151,281,71,2591])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_32_ok :
    blocks5_32.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_32_transition :
    StageTransition 1155 13 survivors5 (blocks5_32.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_32_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_33 : List Block :=
  [(8, [0,1049,6299,3359,419,3,2729,10709,2309,7559,3527,13691,0]),
   (428, [15329,0,0,1049,0,3359,419,3,2729,10709,2309,1006673,7349])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_33_ok :
    blocks5_33.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_33_transition :
    StageTransition 1155 13 survivors5 (blocks5_33.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_33_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_34 : List Block :=
  [(533, [419,3,2729,6089,2309,0,6089,6089,1003313,6089,1049,6089,1931]),
   (743, [1721,419,3,2729,6299,2309,5,6299,3527,6299,6299,1049,2141])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_34_ok :
    blocks5_34.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_34_transition :
    StageTransition 1155 13 survivors5 (blocks5_34.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_34_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_35 : List Block :=
  [(848, [7559,7349,7559,7559,0,1049,6299,3359,419,3,2729,1091,2309]),
   (953, [1931,3359,419,3,2729,0,1427,7559,1003733,1003313,41,8819,1049])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_35_ok :
    blocks5_35.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_35_transition :
    StageTransition 1155 13 survivors5 (blocks5_35.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_35_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_36 : List Block :=
  [(1058, [2309,7559,7349,5501,0,1000373,1049,2687,2267,419,3,1301,881]),
   (563, [1004903,239,29,3,2339,2129,1001033,617,1002131,1289,1004441,8429,659])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_36_ok :
    blocks5_36.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_36_transition :
    StageTransition 1155 13 survivors5 (blocks5_36.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_36_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_37 : List Block :=
  [(668, [4649,1000157,4229,1289,0,0,659,1013093,239,29,3,2339,2129]),
   (1088, [2339,2129,4649,15359,4229,1289,0,1002713,659,16829,239,29,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_37_ok :
    blocks5_37.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_37_transition :
    StageTransition 1155 13 survivors5 (blocks5_37.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_37_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_38 : List Block :=
  [(263, [149,239,0,2549,0,0,1000733,6869,3929,3,8969,569,14009]),
   (473, [1451,149,1001117,5279,9437,0,5741,1619,3257,197,3,8969,569])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_38_ok :
    blocks5_38.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_38_transition :
    StageTransition 1155 13 survivors5 (blocks5_38.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_38_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_39 : List Block :=
  [(578, [13931,71,4229,2381,3,7331,569,1000991,149,1003301,1001453,821,3767]),
   (893, [1871,569,6449,149,3851,0,1000151,6449,6449,617,6449,3929,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_39_ok :
    blocks5_39.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_39_transition :
    StageTransition 1155 13 survivors5 (blocks5_39.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_39_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_40 : List Block :=
  [(998, [2339,0,2129,1619,0,3929,3,8969,569,14009,149,29,821]),
   (1103, [3,6659,569,3389,149,0,1006367,6659,1002671,827,191,6659,1289])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_40_ok :
    blocks5_40.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_40_transition :
    StageTransition 1155 13 survivors5 (blocks5_40.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_40_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_41 : List Block :=
  [(68, [1319,1005563,4931,1871,6779,269,59,1697,1277,3,1949,311,3257]),
   (173, [59,149,821,3,1949,0,4259,227,1001741,6359,1004051,11699,269])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_41_ok :
    blocks5_41.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_41_transition :
    StageTransition 1155 13 survivors5 (blocks5_41.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_41_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_42 : List Block :=
  [(593, [0,269,59,1012613,5099,3,1001063,0,4259,1319,1005683,6359,0]),
   (1118, [3671,3,1949,5519,4259,1000433,17,5519,5519,5519,269,59,5519])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_42_ok :
    blocks5_42.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_42_transition :
    StageTransition 1155 13 survivors5 (blocks5_42.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_42_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_43 : List Block :=
  [(188, [9629,1229,1019,809,3,3119,179,1000601,7949,4127,1001063,431,11]),
   (503, [1481,179,1151,2789,3461,4799,11777,0,9629,227,1019,809,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_43_ok :
    blocks5_43.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_43_transition :
    StageTransition 1155 13 survivors5 (blocks5_43.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_43_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_44 : List Block :=
  [(608, [1949,101,4259,1229,1019,809,3,2237,179,4547,1487,5009,431]),
   (713, [3,3119,179,2999,3671,5009,4799,6269,1002281,1000433,1229,1019,809])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_44_ok :
    blocks5_44.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_44_transition :
    StageTransition 1155 13 survivors5 (blocks5_44.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_44_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_45 : List Block :=
  [(923, [809,3,3119,179,10889,5519,5009,4799,0,10139,11,1229,1019]),
   (1133, [1019,809,3,3119,179,0,1607,5009,3917,857,6689,3167,1229])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_45_ok :
    blocks5_45.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_45_transition :
    StageTransition 1155 13 survivors5 (blocks5_45.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_45_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_46 : List Block :=
  [(98, [0,0,1229,0,3539,0,5849,0,0,0,0,3,0]),
   (203, [4547,179,0,5009,0,3,0,0,0,9419,10091,2237,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_46_ok :
    blocks5_46.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_46_transition :
    StageTransition 1155 13 survivors5 (blocks5_46.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_46_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_47 : List Block :=
  [(308, [0,0,15971,2111,6269,4421,0,0,0,9041,0,11351,3]),
   (413, [14249,0,1061,0,5,5009,3,0,13997,137,10301,11939,599])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_47_ok :
    blocks5_47.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_47_transition :
    StageTransition 1155 13 survivors5 (blocks5_47.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_47_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_48 : List Block :=
  [(518, [3,11,0,0,0,0,6269,0,0,0,10889,27059,0]),
   (623, [4967,599,0,32939,3581,0,0,3,0,347,0,2657,809])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_48_ok :
    blocks5_48.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_48_transition :
    StageTransition 1155 13 survivors5 (blocks5_48.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_48_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_49 : List Block :=
  [(728, [14081,3,0,8537,0,0,0,0,0,9461,1607,0,3917]),
   (833, [0,809,1481,3119,0,0,12107,0,3,0,0,0,1019])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_49_ok :
    blocks5_49.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_49_transition :
    StageTransition 1155 13 survivors5 (blocks5_49.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_49_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_50 : List Block :=
  [(938, [0,431,3,0,0,11057,6689,22859,8999,25169,0,17987,4127]),
   (1043, [0,1019,17189,3329,4001,5639,0,7949,14627,3,0,0,1229])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_50_ok :
    blocks5_50.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_50_transition :
    StageTransition 1155 13 survivors5 (blocks5_50.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_50_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_51 : List Block :=
  [(956, [311,101,281,71,641,41,1006703,11,191,1151,107,1001117,521]),
   (461, [11,137,1151,1721,1000727,521,311,101,281,71,641,41,1000647])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_51_ok :
    blocks5_51.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_51_transition :
    StageTransition 1155 13 survivors5 (blocks5_51.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_51_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_52 : List Block :=
  [(494, [239,29,599,1949,179,2309,149,4229,1289,0,1010861,269,59]),
   (914, [269,59,239,29,599,1949,179,2309,149,1003637,1289,1011953,1013591])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_52_ok :
    blocks5_52.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_52_transition :
    StageTransition 1155 13 survivors5 (blocks5_52.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_52_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks5_53 : List Block :=
  [(419, [2309,149,1001063,431,11,2005011,269,59,239,29,599,1949,179]),
   (1154, [1289,0,11,269,59,239,29,599,1949,179,2309,149,4229])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_53_ok :
    blocks5_53.all (blockOK 1155 13 survivors5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks5_53_transition :
    StageTransition 1155 13 survivors5 (blocks5_53.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks5_53_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents5 : List ℕ :=
  ((((((blocks5_0.map Prod.fst) ++ ((blocks5_1.map Prod.fst) ++ (blocks5_2.map Prod.fst))) ++ ((blocks5_3.map Prod.fst) ++ ((blocks5_4.map Prod.fst) ++ (blocks5_5.map Prod.fst)))) ++ (((blocks5_6.map Prod.fst) ++ ((blocks5_7.map Prod.fst) ++ (blocks5_8.map Prod.fst))) ++ (((blocks5_9.map Prod.fst) ++ (blocks5_10.map Prod.fst)) ++ ((blocks5_11.map Prod.fst) ++ (blocks5_12.map Prod.fst))))) ++ ((((blocks5_13.map Prod.fst) ++ ((blocks5_14.map Prod.fst) ++ (blocks5_15.map Prod.fst))) ++ (((blocks5_16.map Prod.fst) ++ (blocks5_17.map Prod.fst)) ++ ((blocks5_18.map Prod.fst) ++ (blocks5_19.map Prod.fst)))) ++ (((blocks5_20.map Prod.fst) ++ ((blocks5_21.map Prod.fst) ++ (blocks5_22.map Prod.fst))) ++ (((blocks5_23.map Prod.fst) ++ (blocks5_24.map Prod.fst)) ++ ((blocks5_25.map Prod.fst) ++ (blocks5_26.map Prod.fst)))))) ++ (((((blocks5_27.map Prod.fst) ++ ((blocks5_28.map Prod.fst) ++ (blocks5_29.map Prod.fst))) ++ ((blocks5_30.map Prod.fst) ++ ((blocks5_31.map Prod.fst) ++ (blocks5_32.map Prod.fst)))) ++ (((blocks5_33.map Prod.fst) ++ ((blocks5_34.map Prod.fst) ++ (blocks5_35.map Prod.fst))) ++ (((blocks5_36.map Prod.fst) ++ (blocks5_37.map Prod.fst)) ++ ((blocks5_38.map Prod.fst) ++ (blocks5_39.map Prod.fst))))) ++ ((((blocks5_40.map Prod.fst) ++ ((blocks5_41.map Prod.fst) ++ (blocks5_42.map Prod.fst))) ++ (((blocks5_43.map Prod.fst) ++ (blocks5_44.map Prod.fst)) ++ ((blocks5_45.map Prod.fst) ++ (blocks5_46.map Prod.fst)))) ++ (((blocks5_47.map Prod.fst) ++ ((blocks5_48.map Prod.fst) ++ (blocks5_49.map Prod.fst))) ++ (((blocks5_50.map Prod.fst) ++ (blocks5_51.map Prod.fst)) ++ ((blocks5_52.map Prod.fst) ++ (blocks5_53.map Prod.fst)))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents5_align : parents5 = survivors4 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents5_step :
    StageTransition 1155 13 survivors5 parents5 :=
  (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks5_0_transition (transitionAppend blocks5_1_transition blocks5_2_transition)) (transitionAppend blocks5_3_transition (transitionAppend blocks5_4_transition blocks5_5_transition))) (transitionAppend (transitionAppend blocks5_6_transition (transitionAppend blocks5_7_transition blocks5_8_transition)) (transitionAppend (transitionAppend blocks5_9_transition blocks5_10_transition) (transitionAppend blocks5_11_transition blocks5_12_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks5_13_transition (transitionAppend blocks5_14_transition blocks5_15_transition)) (transitionAppend (transitionAppend blocks5_16_transition blocks5_17_transition) (transitionAppend blocks5_18_transition blocks5_19_transition))) (transitionAppend (transitionAppend blocks5_20_transition (transitionAppend blocks5_21_transition blocks5_22_transition)) (transitionAppend (transitionAppend blocks5_23_transition blocks5_24_transition) (transitionAppend blocks5_25_transition blocks5_26_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks5_27_transition (transitionAppend blocks5_28_transition blocks5_29_transition)) (transitionAppend blocks5_30_transition (transitionAppend blocks5_31_transition blocks5_32_transition))) (transitionAppend (transitionAppend blocks5_33_transition (transitionAppend blocks5_34_transition blocks5_35_transition)) (transitionAppend (transitionAppend blocks5_36_transition blocks5_37_transition) (transitionAppend blocks5_38_transition blocks5_39_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks5_40_transition (transitionAppend blocks5_41_transition blocks5_42_transition)) (transitionAppend (transitionAppend blocks5_43_transition blocks5_44_transition) (transitionAppend blocks5_45_transition blocks5_46_transition))) (transitionAppend (transitionAppend blocks5_47_transition (transitionAppend blocks5_48_transition blocks5_49_transition)) (transitionAppend (transitionAppend blocks5_50_transition blocks5_51_transition) (transitionAppend blocks5_52_transition blocks5_53_transition))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors6 : List ℕ := [246124,218824,24784,34,120154,61249,196384,27334,103564,223684,6970,8230,12850,16420,5080,14320,6340,21460,7810,8020,22000,15280,19900,6250,7510,5410,6670,17170,10240,9310,11620,47530,5950,8260,12880,18760,15400,6160,8680,19180,7630,27370,12460,15100,5860,16570,9850,11320,19510,5650,7960,11530,100,30130,20890,25510,41680,121480,19840,22150,82210,112240,8290,10600,160750,12910,42940,310,46510,242860,7240,9550,39580,11860,15430,20050,6190,8500,23515,128620,10810,15640,17950,6400,114970,19210,5350,9970,20470,8920,11230,13540,17110,5560,7870,67930,44830,18370,32,8,5048,6308,5468,6248,5618,8678,98,30128,135233,18578,78638,83258,9338,25508,41678,71708,43988,104048,17528,232358,8288,308,135443,7238,37268,9548,32858,5138,9758,14378,44408,6398,93128,5348,20468,6608,8918,60998,5558]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_0 : List Block :=
  [(5884, [3929,3389,809,269,239,1229,179,149,1093377,599,59,29,1019,3,2999,419,0]),
   (7039, [239,1229,179,149,1289727,191,59,29,1019,3,2999,419,2198469,3929,3389,809,269])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_0_ok :
    blocks6_0.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_0_transition :
    StageTransition 15015 17 survivors6 (blocks6_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_1 : List Block :=
  [(8614, [29,1019,3,2081,419,11,3929,3389,809,269,239,1229,179,149,0,599,59]),
   (9769, [419,0,3929,3389,809,269,239,1229,179,149,2017659,191,59,29,1019,3,2081])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_1_ok :
    blocks6_1.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_1_transition :
    StageTransition 15015 17 survivors6 (blocks6_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_2 : List Block :=
  [(34, [0,599,59,29,1019,3,857,11,0,3929,431,809,269,239,1229,179,149]),
   (1189, [1019,3,347,419,0,3929,431,809,269,239,1229,179,149,0,599,59,29])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_2_ok :
    blocks6_2.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_2_transition :
    StageTransition 15015 17 survivors6 (blocks6_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_3 : List Block :=
  [(12319, [11,0,3929,3389,809,269,239,1229,179,149,1078791,599,59,29,1019,3,2999]),
   (13474, [809,269,239,1229,179,149,0,599,59,29,1019,3,347,11,0,3929,3389])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_3_ok :
    blocks6_3.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_3_transition :
    StageTransition 15015 17 survivors6 (blocks6_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_4 : List Block :=
  [(6970, [0,1008311,1487,1000331,3671,3,1008311,1002551,1007451,1787,1000941,1002131,1005981,1000031,5,1008311,1008311]),
   (2455, [1002411,521,32441,2015991,1010831,2010321,1697,4931,5,101,6779,1040351,3251,1004951,1000331,1000947,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_4_ok :
    blocks6_4.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_4_transition :
    StageTransition 15015 17 survivors6 (blocks6_4.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_4_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_5 : List Block :=
  [(8230, [0,10937,1009781,1697,4931,5,101,1004021,17,521,1004951,1000331,1002131,3,1002411,1031321,21737]),
   (10540, [1003691,1016481,1004951,1000331,1002131,3,1002411,2081,1016481,2001171,7877,1000023,1697,1871,5,101,6779])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_5_ok :
    blocks6_5.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_5_transition :
    StageTransition 15015 17 survivors6 (blocks6_5.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_5_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_6 : List Block :=
  [(11695, [1002131,3,1002411,1001741,1008641,1018301,1003691,1028051,1697,1000751,5,101,6779,1014401,1006211,1004951,1000331]),
   (12850, [0,1018301,1003083,1006211,269,1001361,5,101,4049,1007901,1016921,1002333,1000331,1002131,3,1000751,4091])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_6_ok :
    blocks6_6.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_6_transition :
    StageTransition 15015 17 survivors6 (blocks6_6.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_6_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_7 : List Block :=
  [(1405, [1001361,0,1014731,1006653,1006211,3251,1000031,5,3671,1004021,17,521,1007541,5231,1002341,3,1005981]),
   (3715, [101,1008311,1003691,1008963,1008521,1006961,1002341,3,1005981,1001361,1024671,16067,1009851,1006211,1004651,1000031,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_7_ok :
    blocks6_7.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_7_transition :
    StageTransition 15015 17 survivors6 (blocks6_7.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_7_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_8 : List Block :=
  [(460, [1006961,5,1001291,17489,1005521,1006211,1004441,9719,1000941,3,857,1001231,14591,1000151,1008081,1319,1008731]),
   (3925, [311,1008521,1017971,1000131,1008731,6359,5,1001291,1014731,10139,1006211,1012911,4721,1006421,3,857,4091])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_8_ok :
    blocks6_8.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_8_transition :
    StageTransition 15015 17 survivors6 (blocks6_8.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_8_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_9 : List Block :=
  [(5080, [0,1006421,5,101,1006421,1003691,1006211,1006421,569,1000131,3,857,4091,1006421,1006421,1006421,1319]),
   (6235, [1012491,1010831,1006211,569,1003181,1006421,3,857,4091,1008641,1008521,1003691,1319,1000571,1000751,5,1001291])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_9_ok :
    blocks6_9.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_9_transition :
    StageTransition 15015 17 survivors6 (blocks6_9.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_9_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_10 : List Block :=
  [(14320, [0,1319,1004441,1007681,5,1001291,1015661,1005861,5519,1004951,1005431,101,3,857,4091,1013751,1008521]),
   (6340, [0,3,1000751,1001361,1007451,1004951,1007681,1002131,269,1007681,5,1007681,1007681,1007681,521,1007681,1000541])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_10_ok :
    blocks6_10.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_10_transition :
    StageTransition 15015 17 survivors6 (blocks6_10.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_10_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_11 : List Block :=
  [(7495, [1007451,191,1027961,1002851,269,1007681,5,2004861,1014051,1007901,521,1004951,1000541,101,3,1000751,1002551]),
   (8650, [269,1006961,5,1002011,14591,1000047,521,191,1000541,1000941,3,1000751,1002551,1007451,14591,1008081,1002851])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_11_ok :
    blocks6_11.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_11_transition :
    StageTransition 15015 17 survivors6 (blocks6_11.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_11_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_12 : List Block :=
  [(13270, [1002851,269,1007681,5,101,19211,1003691,521,1013751,1000541,1016411,3,1000751,1002551,1007451,19211,19211]),
   (5290, [3,15641,1002693,311,15641,15641,1006421,14549,6359,5,1002011,5477,15641,4091,1008731,4721,15641])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_12_ok :
    blocks6_12.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_12_transition :
    StageTransition 15015 17 survivors6 (blocks6_12.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_12_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_13 : List Block :=
  [(6445, [1015661,0,1006421,1023011,1011251,5,101,1013331,1003691,4091,1008731,51971,21647,3,1025741,1004937,1080341]),
   (11065, [1007451,1003761,1000941,1002851,2001801,1000031,5,1002011,1008311,1013681,4091,1487,1000331,3671,3,15137,1002551])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_13_ok :
    blocks6_13.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_13_transition :
    StageTransition 15015 17 survivors6 (blocks6_13.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_13_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_14 : List Block :=
  [(13375, [1013331,1005861,3251,1008731,1021751,1002131,3,1032371,521,1068771,1015661,1010831,1006421,1005981,1011251,5,1002011]),
   (14530, [1007681,25931,3,857,1001361,26729,1004951,23201,1002131,16691,1005641,5,1002011,1005861,1017971,4091,1008731])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_14_ok :
    blocks6_14.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_14_transition :
    StageTransition 15015 17 survivors6 (blocks6_14.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_14_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_15 : List Block :=
  [(6550, [5,1008641,1004021,17,3251,1012491,1007681,1002131,3,1001601,521,1012491,1012491,1000941,1012491,1005981,1000751]),
   (7705, [3251,191,1007681,1003061,3,857,1001361,14591,1004951,1000941,1002131,16691,1000751,5,1008641,1004021,17])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_15_ok :
    blocks6_15.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_15_transition :
    StageTransition 15015 17 survivors6 (blocks6_15.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_15_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_16 : List Block :=
  [(13480, [1003061,3,1010883,6947,311,1014821,1000941,5021,8969,1000751,5,1002963,1000353,17,3251,1012911,4721]),
   (14635, [14591,1007121,1000941,1006421,1019441,1000751,5,101,1004021,17,3251,1013751,1007681,1003061,3,8837,6947])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_16_ok :
    blocks6_16.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_16_transition :
    StageTransition 15015 17 survivors6 (blocks6_16.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_16_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_17 : List Block :=
  [(6655, [1012911,4721,1023011,3,15137,1009901,311,1277,21647,22739,14549,6359,5,1000991,13001,857,1021101]),
   (7810, [0,1009151,1008641,1277,1009151,1006421,1009151,6359,5,101,1009151,1003691,1009151,1009151,1009151,1009151,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_17_ok :
    blocks6_17.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_17_transition :
    StageTransition 15015 17 survivors6 (blocks6_17.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_17_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_18 : List Block :=
  [(8965, [1003691,1451,1023011,1000751,5,1009151,1012491,1014401,1006211,1009371,1003181,1006421,3,1003301,1009901,3167,1277]),
   (14740, [6359,5,1009151,16061,1025111,3251,17909,2010321,1000131,3,1005851,521,1001613,1277,1010831,39161,1005981])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_18_ok :
    blocks6_18.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_18_transition :
    StageTransition 15015 17 survivors6 (blocks6_18.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_18_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_19 : List Block :=
  [(2245, [23201,5,4259,11777,23201,4091,1487,4721,101,3,857,1001361,23201,1004133,1003181,1002131,1002411]),
   (4555, [101,3,6569,1949,14591,1029921,1003181,22739,1002411,1006961,5,1002011,1014731,1029921,29669,1487,4721])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_19_ok :
    blocks6_19.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_19_transition :
    StageTransition 15015 17 survivors6 (blocks6_19.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_19_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_20 : List Block :=
  [(8020, [0,19421,15731,1487,4721,101,3,6569,1949,311,1036871,1003181,22739,1002411,6359,5,4259]),
   (12640, [4259,1014731,2011161,19469,59,1151,101,3,1000031,1949,25301,1003761,1000331,1016921,1697,1000541,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_20_ok :
    blocks6_20.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_20_transition :
    StageTransition 15015 17 survivors6 (blocks6_20.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_20_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_21 : List Block :=
  [(6985, [3371,0,1006961,1319,1017021,137,5,1000991,20549,1009391,11,1004441,1000031,1001321,3,1003301,1009901]),
   (12760, [1002341,1018211,9239,5,179,4157,1003181,11,1000151,1000031,1012541,3,1003301,4091,1029663,40037,4001])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_21_ok :
    blocks6_21.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_21_transition :
    StageTransition 15015 17 survivors6 (blocks6_21.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_21_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_22 : List Block :=
  [(13915, [1000991,2111,1027961,11,1004651,1000031,1012541,3,1061,2000241,1021221,1000151,1003181,1002341,1018211,2309,5]),
   (265, [1021221,0,1013591,5,1607,2111,1021221,1016411,1010861,1002671,1002551,3,1061,4091,1004561,1000151,431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_22_ok :
    blocks6_22.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_22_transition :
    StageTransition 15015 17 survivors6 (blocks6_22.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_22_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_23 : List Block :=
  [(4885, [431,0,1018211,1091,5,1011491,1003511,1023671,1002131,13829,1014951,1002341,3,11057,1005821,1004561,9461]),
   (7195, [3581,13829,24917,1002551,3,347,1005821,1004561,1004441,431,1001621,1004651,1013331,5,1011491,1003511,32561])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_23_ok :
    blocks6_23.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_23_transition :
    StageTransition 15015 17 survivors6 (blocks6_23.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_23_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_24 : List Block :=
  [(8350, [3,11057,1005821,3371,9461,431,25799,1017021,137,5,1011491,1003511,1009391,1016411,1004441,24917,1002551]),
   (10765, [1006311,3251,641,1002551,3,3917,4421,31721,1000151,4001,1016411,1721,1000031,5,1008641,1004021,1005821])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_24_ok :
    blocks6_24.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_24_transition :
    StageTransition 15015 17 survivors6 (blocks6_24.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_24_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_25 : List Block :=
  [(11920, [3,14627,1009391,22271,1000151,431,1002341,3461,3119,5,1008641,1004021,1005821,3251,1008011,1481,15329]),
   (14230, [5849,5,1004561,1004021,1061,1006311,1004651,1481,1001621,3,14627,11,1001103,1000151,4001,1002131,1005471])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_25_ok :
    blocks6_25.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_25_transition :
    StageTransition 15015 17 survivors6 (blocks6_25.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_25_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_26 : List Block :=
  [(475, [431,3,1025841,1005821,1021221,4337,4001,1019471,1025841,881,5,179,1010651,1003181,2027,1000151,641]),
   (6250, [0,1004561,2729,1011981,1011311,1018211,9419,5,179,1301,1009391,2027,1000151,641,431,3,1029131])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_26_ok :
    blocks6_26.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_26_transition :
    StageTransition 15015 17 survivors6 (blocks6_26.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_26_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_27 : List Block :=
  [(8560, [179,1009901,1009391,2027,1000151,641,431,3,347,1009901,1009901,4337,1009811,1001621,1004651,9419,5]),
   (13180, [5,179,1003301,1009391,11,1000151,641,431,3,1005471,1009901,1021221,1000053,10427,2237,3329,4421])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_27_ok :
    blocks6_27.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_27_transition :
    StageTransition 15015 17 survivors6 (blocks6_27.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_27_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_28 : List Block :=
  [(14335, [2027,1000151,641,431,3,1003301,1009901,1021221,1481,1011981,31511,1000571,5849,5,179,2729,1005821]),
   (4045, [431,3,1004021,1000251,1000991,1010651,1002671,1034261,1001291,3527,5,31721,2011161,1020101,1013451,1008831,1004211])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_28_ok :
    blocks6_28.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_28_transition :
    StageTransition 15015 17 survivors6 (blocks6_28.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_28_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_29 : List Block :=
  [(6355, [1001901,4421,5,1011491,1003301,22481,11,1008831,1004211,4001,3,1004021,1010853,2000691,1010651,1002671,2237]),
   (7510, [0,1005821,2027,3119,1004211,4001,3,1003301,2999,1013451,1481,1002671,1013451,1000571,5849,5,1013451])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_29_ok :
    blocks6_29.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_29_transition :
    StageTransition 15015 17 survivors6 (blocks6_29.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_29_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_30 : List Block :=
  [(14440, [1004021,1025841,1004561,9461,1002671,1034261,1001901,1005981,5,1009491,11777,1003923,1002131,1008831,1004211,1002341,3]),
   (4255, [5,10889,6269,461,1034261,1004441,11351,1001621,3,1001901,1009901,3371,1014431,1006961,1002131,1000571,137])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_30_ok :
    blocks6_30.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_30_transition :
    StageTransition 15015 17 survivors6 (blocks6_30.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_30_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_31 : List Block :=
  [(5410, [0,1004441,1004451,431,3,1001901,1009181,1000991,11351,227,1002131,1000571,4421,5,10889,6269,8819]),
   (10030, [1003181,15971,1000151,1005431,1001621,3,1001901,1005821,1229,1005081,4001,1151,1000571,1001361,5,179,6269])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_31_ok :
    blocks6_31.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_31_transition :
    StageTransition 15015 17 survivors6 (blocks6_31.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_31_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_32 : List Block :=
  [(6670, [0,1008011,1004073,1000031,5,1008011,1008011,1003181,599,1487,641,1002551,3,1061,4421,1008011,1008011]),
   (7825, [5,311,37811,1003181,599,1008011,1481,10301,3,1061,1015131,37337,1301,431,1002341,2027,137])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_32_ok :
    blocks6_32.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_32_transition :
    StageTransition 15015 17 survivors6 (blocks6_32.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_32_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_33 : List Block :=
  [(8980, [599,1008011,1009811,1002341,3,1061,1025841,521,179,13997,2010321,101,137,5,1032911,1030341,1003181]),
   (13600, [1003181,599,1008011,1006961,431,3,1061,1009181,1000991,2004231,10937,1003083,1001291,137,5,19541,19541])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_33_ok :
    blocks6_33.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_33_transition :
    StageTransition 15015 17 survivors6 (blocks6_33.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_33_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_34 : List Block :=
  [(2155, [2111,0,1002131,1024671,1006961,1002341,3,9041,11,1004561,1004441,1046021,1006653,1004651,1000031,5,1046021]),
   (10240, [0,31511,1000571,1000031,5,2015991,2111,1005821,2027,3119,1004211,1001361,3,1003301,11,1031601,1481])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_34_ok :
    blocks6_34.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_34_transition :
    StageTransition 15015 17 survivors6 (blocks6_34.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_34_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_35 : List Block :=
  [(11395, [5,179,2111,1003181,1002131,1000151,5639,1002341,3,9041,11,1002351,1004441,4001,1019471,1004651,1000031]),
   (12550, [1002131,1010861,1002671,1002341,3,1061,11,4091,1000151,1003181,1022901,3671,1000031,5,1607,2111,1022901])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_35_ok :
    blocks6_35.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_35_transition :
    StageTransition 15015 17 survivors6 (blocks6_35.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_35_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_36 : List Block :=
  [(3415, [3371,1481,1016741,809,1000571,5849,5,10301,16979,1061,2027,3119,1004211,1005303,3,347,3581]),
   (4570, [1015467,1015131,5,179,1015791,1061,45821,1000151,59,1030181,3,347,3581,3371,1008011,4001,809])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_36_ok :
    blocks6_36.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_36_transition :
    StageTransition 15015 17 survivors6 (blocks6_36.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_36_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_37 : List Block :=
  [(11500, [3119,1009811,1001621,3,347,11,3371,1008011,1003691,809,1005471,1015131,5,1004561,16979,1061,20717]),
   (13810, [1006961,809,1017021,137,5,10301,16979,1061,5009,3119,1013591,4931,3,347,3581,3371,1008011])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_37_ok :
    blocks6_37.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_37_transition :
    StageTransition 15015 17 survivors6 (blocks6_37.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_37_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_38 : List Block :=
  [(3535, [32057,3,1003511,1019381,1049921,1005381,1005521,1019681,1005801,1001181,5,1000991,1010651,1012451,1034361,2027,1008111]),
   (9310, [0,1010651,1010651,1002671,1010651,1005801,1001181,5,4799,1001601,1010651,431,1010651,641,1010651,3,1003511])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_38_ok :
    blocks6_38.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_38_transition :
    StageTransition 15015 17 survivors6 (blocks6_38.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_38_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_39 : List Block :=
  [(11620, [0,1010651,1001741,1062921,1021991,1000131,1015601,3,1003511,1003911,1070201,1001103,431,1011311,1005801,1001181,5]),
   (175, [5,1002011,1000151,1005521,1030181,1021991,1027361,1032051,3,1002791,1005821,1074071,1000971,1002063,1019471,1000061,1014621])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_39_ok :
    blocks6_39.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_39_transition :
    StageTransition 15015 17 survivors6 (blocks6_39.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_39_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_40 : List Block :=
  [(2485, [3,1010651,1087911,0,1010861,1002671,1087911,1009371,1000031,5,1054541,1000151,1026731,1006311,1008831,1000977,1016931]),
   (5950, [0,1030181,1013451,1000971,2034501,3,1022811,1001741,1097381,1008111,1002671,2015391,1006991,1005641,5,1005381,1000151])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_40_ok :
    blocks6_40.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_40_transition :
    StageTransition 15015 17 survivors6 (blocks6_40.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_40_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_41 : List Block :=
  [(8260, [0,1006571,1002671,1001621,1009371,1028081,5,1004051,1000151,1064811,1030181,1017491,1022391,1001321,3,1042571,1021767]),
   (11725, [1008111,1004211,3,1003511,1020101,1028081,1005381,1002671,1028081,1009371,1019031,5,1000991,1000151,1026431,1028081,1026171])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_41_ok :
    blocks6_41.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_41_transition :
    StageTransition 15015 17 survivors6 (blocks6_41.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_41_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_42 : List Block :=
  [(12880, [0,1106391,1014431,1002671,1019681,1009371,1003301,5,1000271,1000151,1043391,4001,1000571,1004211,31721,3,1026387]),
   (3745, [5,0,1020101,1013171,1020101,1006991,1002371,1009181,3,1006361,1009391,1020101,1010861,1020101,1001621,1000061,1003911])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_42_ok :
    blocks6_42.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_42_transition :
    StageTransition 15015 17 survivors6 (blocks6_42.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_42_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_43 : List Block :=
  [(6055, [3,1010651,1019381,1027011,1010861,1007901,1001621,1000061,1003301,5,1000271,1003511,1013171,1027011,1000571,1002371,1027011]),
   (8365, [1003911,5,179,1000151,1005521,1030181,1006991,1002371,1032051,3,1002791,1005821,1027011,1000971,2023071,1001621,1000061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_43_ok :
    blocks6_43.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_43_transition :
    StageTransition 15015 17 survivors6 (blocks6_43.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_43_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_44 : List Block :=
  [(385, [1016741,0,1014431,1005521,1016741,1000571,1002371,5,1016741,1002791,1002671,1009371,1001181,1004211,1001321,3,1003301]),
   (2695, [1037511,1010861,1002671,1040591,1019031,27059,1001321,3,1013291,1005101,1040591,1000151,1008831,1030181,1000571,1001187,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_44_ok :
    blocks6_44.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_44_transition :
    StageTransition 15015 17 survivors6 (blocks6_44.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_44_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_45 : List Block :=
  [(6160, [0,1012101,1000571,1001181,5,1012101,1012101,1001741,1012101,1012101,1000131,1001321,3,1005851,1003911,1012101,1012101]),
   (7315, [5,11,1023671,1002671,1023671,1019031,1000971,1001321,3,1022811,1001741,1023671,1008111,1009203,1023671,1000571,1002371])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_45_ok :
    blocks6_45.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_45_transition :
    StageTransition 15015 17 survivors6 (blocks6_45.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_45_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_46 : List Block :=
  [(11935, [1002371,5,1036691,6269,1002671,1033751,1015461,1028081,1001321,3,1006361,1009391,1062921,1006271,1009811,10427,1000571]),
   (13090, [1002671,1014431,1003323,1008111,1001321,3,1003511,1014431,1014431,1005381,1009811,1004211,1000571,1002371,5,1000991,1014431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_46_ok :
    blocks6_46.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_46_transition :
    StageTransition 15015 17 survivors6 (blocks6_46.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_46_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_47 : List Block :=
  [(5215, [1001601,1009811,1026171,1000571,1002371,1008461,3,1010651,1007481,1026171,1010861,1002671,11351,1007103,1013291,5,1000271]),
   (8680, [0,1006991,1014621,5,1000271,1014431,1009811,2004261,1000571,1000971,1008461,3,1012101,11,1014621,1008111,1014621])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_47_ok :
    blocks6_47.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_47_transition :
    StageTransition 15015 17 survivors6 (blocks6_47.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_47_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_48 : List Block :=
  [(700, [3,1002791,1003911,1036671,1021061,1024091,1015901,1009371,1001181,5,1018121,1008741,1001741,1034361,1018211,1000131,1015601]),
   (1855, [1008111,1003691,1015901,1006991,1018211,5,1001097,1008741,1012451,1018211,1018211,1000971,1006353,3,1002791,347,1018211])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_48_ok :
    blocks6_48.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_48_transition :
    StageTransition 15015 17 survivors6 (blocks6_48.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_48_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_49 : List Block :=
  [(3010, [1013907,5,1004561,1007901,1009811,1001621,1006991,1013591,2015391,3,347,1012451,1004051,1028921,1019913,1002441,1014341]),
   (4165, [1025121,0,1015661,1009413,1001321,3,1002791,1025121,1025121,1006571,1009811,1001621,1008663,1025121,5,2657,1000047])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_49_ok :
    blocks6_49.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_49_transition :
    StageTransition 15015 17 survivors6 (blocks6_49.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_49_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_50 : List Block :=
  [(7630, [0,1017981,5,1000991,1008741,1017981,1017981,1017981,3119,1017981,3,1002791,1017981,2007321,1005381,1017981,1015901]),
   (11095, [1005821,3581,1000971,1032051,1015901,1000061,1010337,5,1008641,1000151,1005521,1030181,1018211,1005431,1032051,3,1002791])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_50_ok :
    blocks6_50.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_50_transition :
    StageTransition 15015 17 survivors6 (blocks6_50.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_50_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_51 : List Block :=
  [(12355, [1002791,0,1033311,6689,1022391,1001321,3,1003301,1001741,22859,1000971,1009811,1001621,2006691,1013291,5,1000991]),
   (8995, [1005381,1481,809,3329,1019031,5,1000991,1006361,1001741,1015901,1026171,1008111,1015131,3,1003511,7487,1004051])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_51_ok :
    blocks6_51.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_51_transition :
    StageTransition 15015 17 survivors6 (blocks6_51.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_51_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_52 : List Block :=
  [(10150, [1003301,5,1000271,1003511,1001741,1011491,1000571,1011491,1002341,3,7487,1011491,2000691,1481,1007901,1011491,1011491]),
   (12460, [0,3,1002693,1005821,1004051,1000971,1013591,4001,1000061,1014621,5,3581,1000151,1001741,1015901,1021991,1022811])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_52_ok :
    blocks6_52.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_52_transition :
    StageTransition 15015 17 survivors6 (blocks6_52.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_52_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_53 : List Block :=
  [(6895, [1001621,1008731,1024001,5,1004051,1008741,1005521,2004261,1004441,1000131,1001321,3,1011393,1001231,2021601,1000151,1009811]),
   (14980, [3,1013291,1005101,1050951,1000151,1013591,1002441,1011491,1002371,5,1018121,1010861,1002671,1006311,1032491,1000131,1009181])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_53_ok :
    blocks6_53.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_53_transition :
    StageTransition 15015 17 survivors6 (blocks6_53.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_53_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_54 : List Block :=
  [(85, [41,0,1000061,1005431,1427,3,1027061,1005521,1002351,6299,1002371,1006211,881,1001973,5,4157,1000251]),
   (5860, [0,1002341,3,881,1006971,1002351,1006991,1002371,1011801,1011801,1005641,5,1004871,1000251,41,1011801,1000061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_54_ok :
    blocks6_54.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_54_transition :
    StageTransition 15015 17 survivors6 (blocks6_54.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_54_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_55 : List Block :=
  [(2605, [8861,1004441,1016651,1018451,3,1002791,1001231,1005081,1000151,1000251,10499,1000061,1007103,5,1003541,1001097,1005521]),
   (11845, [1002281,41,1721,1003631,1009001,1000601,3,1002791,1001231,1005081,461,1000251,3359,1000271,1006361,5,1003541])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_55_ok :
    blocks6_55.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_55_transition :
    StageTransition 15015 17 survivors6 (blocks6_55.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_55_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_56 : List Block :=
  [(1555, [1024841,0,1015601,3,1006361,1001741,1003541,1006991,3821,1008461,5879,1007681,5,1004051,1005851,1000047,1721]),
   (3865, [1000251,1931,5879,71,5,1004051,1005851,1001231,1721,4271,2009511,1001321,3,1006361,1001741,1003541,18311])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_56_ok :
    blocks6_56.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_56_transition :
    StageTransition 15015 17 survivors6 (blocks6_56.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_56_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_57 : List Block :=
  [(14260, [5879,1013291,5,1004051,1091,1001231,1721,1005801,1001861,6551,3,41,1001741,1003541,1015601,3821,5501]),
   (1660, [1008161,16631,2000181,6551,1008461,1000271,1002791,5,2141,3821,2003001,15287,1005081,461,1005101,3,1016561])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_57_ok :
    blocks6_57.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_57_transition :
    StageTransition 15015 17 survivors6 (blocks6_57.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_57_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_58 : List Block :=
  [(7435, [3821,1000131,1007411,1002791,5,9281,1091,14321,31121,1005081,461,1005101,3,41,19697,16631,32801]),
   (10900, [3,1049201,1001231,1015791,35447,1016651,1001321,1002441,2687,5,1002011,1000383,14321,26711,1005081,461,2141])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_58_ok :
    blocks6_58.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_58_transition :
    StageTransition 15015 17 survivors6 (blocks6_58.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_58_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_59 : List Block :=
  [(12055, [18311,1000251,1931,1007411,1002791,5,1004051,2009421,14321,2039451,1005081,461,1001321,3,1006571,25409,1003541]),
   (13210, [1000031,5,1003541,1006571,41,1721,1003631,461,1000601,3,1014551,1002693,1000083,1006271,2267,3359,1004451])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_59_ok :
    blocks6_59.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_59_transition :
    StageTransition 15015 17 survivors6 (blocks6_59.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_59_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_60 : List Block :=
  [(4075, [461,2141,3,281,1001231,1015791,11171,6551,1001321,1721,2687,5,1004871,1006571,25031,8861,4241]),
   (9850, [0,1008161,1000083,1004871,6551,1931,1000271,1005431,5,2141,3821,1000971,8861,1001181,1013291,9281,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_60_ok :
    blocks6_60.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_60_transition :
    StageTransition 15015 17 survivors6 (blocks6_60.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_60_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_61 : List Block :=
  [(12160, [5,1008641,1002281,1005521,2005011,3557,1013291,10709,3,1002791,6131,2004261,1000971,6551,1931,1000061,1006361]),
   (1870, [1005521,67409,1005081,6761,1035111,3,1005641,419,1002351,2000691,2267,5501,881,11969,5,1301,5279])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_61_ok :
    blocks6_61.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_61_transition :
    StageTransition 15015 17 survivors6 (blocks6_61.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_61_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_62 : List Block :=
  [(5335, [1000061,11969,5,2729,1002281,1005521,8861,1021481,1027361,5741,3,1002791,419,1021391,1006271,2267,1001217]),
   (8800, [419,1014741,5279,2267,5501,197,11969,5,1000991,1091,1005521,1014741,1014741,1000131,6551,3,41])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_62_ok :
    blocks6_62.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_62_transition :
    StageTransition 15015 17 survivors6 (blocks6_62.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_62_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_63 : List Block :=
  [(11110, [2729,1012451,1001231,6131,1012451,1012451,1012451,3,2309,419,1005081,1000593,2267,1002441,881,11969,5]),
   (12265, [1006991,461,2141,3,2003001,419,1015791,1006271,2267,1001321,881,2687,5,2729,1016561,659,26711])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_63_ok :
    blocks6_63.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_63_transition :
    StageTransition 15015 17 survivors6 (blocks6_63.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_63_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_64 : List Block :=
  [(925, [881,1005521,1021391,1006271,2267,3359,1000167,1006361,5,1003541,1006571,41,1721,1003631,1001861,1000601,3]),
   (3235, [5,1301,1014731,17291,419,1005081,1001861,1000601,3,881,1005521,1002351,1009371,1019501,4787,7307,17681])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_64_ok :
    blocks6_64.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_64_transition :
    StageTransition 15015 17 survivors6 (blocks6_64.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_64_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_65 : List Block :=
  [(11320, [0,1013411,1001553,4787,1018121,1037561,5,19991,1003511,2010141,11717,1002441,1000131,1000601,3,881,1005521]),
   (2185, [2141,1000251,1013681,11717,3527,1002371,1427,3,41,1667,1009491,1301,17387,1004073,1000061,1000677,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_65_ok :
    blocks6_65.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_65_transition :
    StageTransition 15015 17 survivors6 (blocks6_65.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_65_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_66 : List Block :=
  [(4495, [41,0,1042391,1009743,1042391,1042391,1000061,1001861,5,2141,8819,1042391,15287,1006991,1002371,1427,3]),
   (5650, [0,1002131,1000061,1001861,5,2141,1006991,1001231,6131,1006991,1002371,1427,3,41,1001741,1005081,1006991])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_66_ok :
    blocks6_66.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_66_transition :
    StageTransition 15015 17 survivors6 (blocks6_66.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_66_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_67 : List Block :=
  [(7960, [0,1004441,1002371,1001321,3,41,13901,1003541,1000151,1000251,1931,1000061,1001861,5,2141,8819,13901]),
   (8065, [1002791,6131,1021391,4271,29021,10499,1000061,2687,5,1301,1091,1005521,8861,1016981,1009001,1001321,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_67_ok :
    blocks6_67.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_67_transition :
    StageTransition 15015 17 survivors6 (blocks6_67.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_67_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_68 : List Block :=
  [(11530, [0,1008011,1001861,1001321,3,41,1017471,1017471,2729,3821,5501,1001013,2687,5,1301,1091,1017471]),
   (12685, [3,881,1026731,24179,1017491,1033641,1011311,1003631,2687,5,1301,1091,1017183,26711,1016981,1009001,1001321])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_68_ok :
    blocks6_68.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_68_transition :
    StageTransition 15015 17 survivors6 (blocks6_68.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_68_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_69 : List Block :=
  [(13840, [1006991,1035111,1004073,1003631,2687,5,1301,1091,1001231,6131,1004951,1003323,1001321,3,1042391,1001741,1005081]),
   (100, [0,1063601,0,1054361,1049741,1005851,5,329471,1089231,1026641,1050581,1042391,1052051,1008161,3,1148861,2187081])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_69_ok :
    blocks6_69.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_69_transition :
    StageTransition 15015 17 survivors6 (blocks6_69.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_69_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_70 : List Block :=
  [(1255, [1042391,1005851,5,1045121,1045121,2023071,1045121,1045121,1045121,1008161,3,1020341,1017041,1005081,1042181,1035111,1045121]),
   (5875, [1000601,0,1005851,5,1049741,1027691,1019501,1011311,1049531,1049741,1008161,3,1049741,26861,1049741,1016981,1049741])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_70_ok :
    blocks6_70.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_70_transition :
    StageTransition 15015 17 survivors6 (blocks6_70.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_70_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_71 : List Block :=
  [(8185, [1052051,881,1008161,3,1016561,1052051,1052051,1052051,1005431,1052051,2013831,1005641,5,2002521,1027481,1026641,1052051]),
   (10495, [1051631,0,2309,1000541,5,1054361,1054361,1026641,1054361,1054361,1052051,1451,3,14321,1051421,1044351,1013411])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_71_ok :
    blocks6_71.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_71_transition :
    StageTransition 15015 17 survivors6 (blocks6_71.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_71_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_72 : List Block :=
  [(11650, [5,1021391,0,1026641,1018451,2141121,1048481,1008161,3,1002281,1062131,1160621,461,32801,2021001,1049741,1005851]),
   (13960, [3,1070111,13001,1102871,1063601,1070501,1054361,5501,1005851,5,1102871,1005081,1026431,1035111,2023311,1001861,1008161])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_72_ok :
    blocks6_72.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_72_transition :
    StageTransition 15015 17 survivors6 (blocks6_72.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_72_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_73 : List Block :=
  [(205, [1016561,5,1016561,11699,1016561,1016561,1016561,1005641,6761,3,1005851,1016561,2007321,1016561,6551,1011311,1016561]),
   (1360, [1065701,135977,8861,1069691,1006421,3,1016561,1056821,0,2000181,1005431,1002131,7331,2001051,5,1022721,14867])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_73_ok :
    blocks6_73.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_73_transition :
    StageTransition 15015 17 survivors6 (blocks6_73.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_73_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_74 : List Block :=
  [(2515, [2056911,3,1016561,14009,91097,26879,1042961,1054361,1000061,1997,5,1008641,1007013,1038671,8861,2026881,1005431]),
   (3670, [72221,1000151,149,10499,1008731,1002281,5,2039451,1095101,2069481,2005011,1004441,49121,2003361,3,1016561,1051421])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_74_ok :
    blocks6_74.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_74_transition :
    StageTransition 15015 17 survivors6 (blocks6_74.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_74_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_75 : List Block :=
  [(4825, [33347,0,5,1031,1059611,1026641,1018451,2056671,1002371,5231,3,1002281,1062131,75389,11171,2029191,41201]),
   (7135, [1001861,0,3,1016561,85619,0,59009,0,13691,1007541,2012781,5,1073751,2001471,2021841,58151,1071693])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_75_ok :
    blocks6_75.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_75_transition :
    StageTransition 15015 17 survivors6 (blocks6_75.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_75_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_76 : List Block :=
  [(8290, [0,51827,7331,1003691,2015091,1069691,1045121,5,1069691,1059747,33809,1050581,1042391,1027803,1069691,3,11699]),
   (9445, [1050581,1931,57899,5,2000181,33809,2205981,1061291,1006991,1009851,2015091,3,15581,51827,1015791,1042181,45821])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_76_ok :
    blocks6_76.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_76_transition :
    StageTransition 15015 17 survivors6 (blocks6_76.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_76_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_77 : List Block :=
  [(10600, [0,1020341,18311,136691,1015661,1997,1045691,3,1002791,1001231,0,1000083,1135781,1931,96179,49121,5]),
   (12910, [0,1009391,0,1006271,1017971,2018661,1049741,1004451,5,1003541,1004021,1002393,1000601,4241,1009001,1022441,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_77_ok :
    blocks6_77.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_77_transition :
    StageTransition 15015 17 survivors6 (blocks6_77.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_77_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_78 : List Block :=
  [(14065, [1055201,1000601,5879,1005851,5,1034141,20477,1019501,1011311,1049531,1041641,5021,3,1016561,37571,114659,1016981]),
   (310, [0,33749,1001861,1073877,3,1025741,1035401,21737,1006271,51767,15731,1070951,1027061,5,1051481,2081031,1026431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_78_ok :
    blocks6_78.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_78_transition :
    StageTransition 15015 17 survivors6 (blocks6_78.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_78_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_79 : List Block :=
  [(1465, [3,1003301,49919,0,1006271,54011,7877,1057731,1027061,5,1137941,2113371,1097967,1050581,1024971,1091961,1137941]),
   (2620, [1006271,120077,1000023,1029131,1007681,5,2039451,1148861,2069481,1061291,18041,1069691,1023761,3,2011971,41141,0])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_79_ok :
    blocks6_79.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_79_transition :
    StageTransition 15015 17 survivors6 (blocks6_79.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_79_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_80 : List Block :=
  [(3775, [1027061,5,1015271,15269,1092357,30011,1042181,1053881,1001321,3,2009421,1001231,2039451,1006271,27281,2267,40151]),
   (6085, [1022441,3,1022441,419,1022441,1006271,1012497,1022441,1003631,1013291,5,1003541,1016981,2000421,1000601,1022441,1009001])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_80_ok :
    blocks6_80.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_80_transition :
    StageTransition 15015 17 survivors6 (blocks6_80.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_80_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_81 : List Block :=
  [(7240, [0,1006271,1004643,1000601,33749,1005851,5,1107071,2729,1019501,1011311,1008011,51767,15731,3,92381,20747]),
   (8395, [1049531,881,5,2000181,1049921,49919,1174901,64661,1005641,7877,3,1005851,1871,2002731,1006271,1019501,1011311])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_81_ok :
    blocks6_81.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_81_transition :
    StageTransition 15015 17 survivors6 (blocks6_81.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_81_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_82 : List Block :=
  [(9550, [0,53087,0,1004951,20771,1000947,3,1091,1001741,2000181,1006271,1005431,65099,881,1005641,5,23057]),
   (10705, [1005431,1012541,3,1000751,1019081,1027061,1006271,1027061,1027061,1027061,20771,5,1027061,1013411,1027061,1027061,1027061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_82_ok :
    blocks6_82.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_82_transition :
    StageTransition 15015 17 survivors6 (blocks6_82.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_82_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_83 : List Block :=
  [(11860, [0,1133321,1006271,1038371,1016921,3257,1002281,5,1004051,1006911,27281,1133321,39227,93491,2021211,3,15269]),
   (13015, [2067411,5501,1027061,5,1021391,54539,19427,1018451,1019571,1048481,2018661,3,1002281,1049171,109661,1006271,1037561])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_83_ok :
    blocks6_83.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_83_transition :
    StageTransition 15015 17 survivors6 (blocks6_83.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_83_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_84 : List Block :=
  [(415, [64301,0,48869,1016981,1010831,1000601,6827,1005851,5,821,1027691,1019501,6551,4241,6761,1051431,3]),
   (1570, [1019501,1000601,9281,1016561,5,2007321,58109,1051421,70979,1042181,1005641,1002341,3,1005851,1019081,1273181,1015077])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_84_ok :
    blocks6_84.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_84_transition :
    StageTransition 15015 17 survivors6 (blocks6_84.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_84_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_85 : List Block :=
  [(3880, [1035251,1035251,1001283,10709,3,1027271,1019081,25307,1035251,1035251,1000601,1004651,1009851,5,1021391,1013411,17387]),
   (5035, [3,0,1019081,1021391,1013411,1021391,1000601,1021391,1002281,5,14867,17387,1009533,8861,1021391,3527,1021391])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_85_ok :
    blocks6_85.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_85_transition :
    StageTransition 15015 17 survivors6 (blocks6_85.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_85_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_86 : List Block :=
  [(6190, [0,1002671,1000601,1035251,1011251,5,1021391,1037561,1026641,2005011,3527,1006961,12161,3,1002281,1019081,19697]),
   (8500, [0,0,1007541,1001861,37571,3,1043591,41,0,2007321,1044491,1000601,1035251,1016561,5,1021391,1095311])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_86_ok :
    blocks6_86.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_86_transition :
    StageTransition 15015 17 survivors6 (blocks6_86.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_86_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_87 : List Block :=
  [(9655, [1038177,3,58109,1005861,1116101,1062201,16067,1000601,1035251,1010061,5,1021391,1014153,1051421,1016001,1042181,1037561]),
   (10810, [0,1042181,1009851,1000601,1022031,1002207,5,1002351,6299,1005861,25307,1931,1037561,2141,3,1020341,1019081])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_87_ok :
    blocks6_87.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_87_transition :
    StageTransition 15015 17 survivors6 (blocks6_87.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_87_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_88 : List Block :=
  [(11965, [30389,1004451,5,1002011,1020341,1051421,63839,1042181,18521,1114473,3,1049201,1001231,2006301,18311,10457,1000601]),
   (625, [1016981,0,1000601,1013043,1005431,1016981,3,1016981,1016981,107,1006271,1016981,6761,1004451,1006971,5,1003541])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_88_ok :
    blocks6_88.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_88_transition :
    StageTransition 15015 17 survivors6 (blocks6_88.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_88_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_89 : List Block :=
  [(2935, [1051421,0,1014431,1019501,1011311,1023011,1016561,5,1009491,1023911,13001,1000601,1035251,1005431,9281,3,1005851]),
   (6400, [0,1005431,5441,3,32909,1035251,1035251,1013411,1035251,1451,20897,1002281,5,2006091,1023911,1035251,1000601])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_89_ok :
    blocks6_89.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_89_transition :
    StageTransition 15015 17 survivors6 (blocks6_89.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_89_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_90 : List Block :=
  [(9865, [5,1002351,1023911,1026431,1000601,1035251,1001861,0,3,10271,19697,821,1016001,2004201,1075571,1042391,1077041]),
   (11020, [1000601,1035251,1005431,1006421,3,1002417,1042391,1042391,1016981,1037561,1002131,1000503,1042391,5,1042391,1023911,1024527])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_90_ok :
    blocks6_90.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_90_transition :
    StageTransition 15015 17 survivors6 (blocks6_90.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_90_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_91 : List Block :=
  [(12175, [3,1004871,1023671,23669,1016981,1032251,1018587,1042391,2062971,5,1048761,1018301,5651,1000601,18521,569,2056911]),
   (13330, [1000151,1009811,1010733,1008731,39839,5,1042181,1004871,1005521,1000601,1004441,1004451,2141,3,1042181,1001231,1042181])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_91_ok :
    blocks6_91.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_91_transition :
    StageTransition 15015 17 survivors6 (blocks6_91.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_91_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_92 : List Block :=
  [(4195, [1013411,0,1050581,18251,1009001,1029581,3,1020341,1001741,1050581,1045751,1001861,1008693,1040351,1027271,5,1050581]),
   (5350, [0,1029581,3,1000751,1032783,1064231,1042181,1001861,1011311,1026921,2687,5,32717,1013411,1041351,26711,1064231])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_92_ok :
    blocks6_92.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_92_transition :
    StageTransition 15015 17 survivors6 (blocks6_92.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_92_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_93 : List Block :=
  [(8815, [1003541,1301,1055201,1000601,1019231,1009001,1015227,3,1006361,1009221,1055201,1006271,1001861,1011311,32321,7307,5]),
   (9970, [0,1009001,6449,3,1011311,1001367,1011311,1011311,1001861,1000601,7307,1091,5,1301,1011311,1011311,1011311])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_93_ok :
    blocks6_93.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_93_transition :
    StageTransition 15015 17 survivors6 (blocks6_93.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_93_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_94 : List Block :=
  [(11125, [1005851,3821,1027481,7331,1001861,1011311,1027481,1016561,5,1027481,1013411,2081,1027481,1014951,1005641,1027481,3]),
   (12280, [1001861,1011311,19991,1005641,5,1035671,1013411,3821,1071161,7331,1009001,1008161,3,2011971,31121,1033641,1045751])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_94_ok :
    blocks6_94.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_94_transition :
    StageTransition 15015 17 survivors6 (blocks6_94.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_94_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_95 : List Block :=
  [(1990, [1005641,5,1031,8819,1026431,1000601,1042391,1009001,1022441,3,1023911,2030841,1063391,1006271,1005431,53171,1049531]),
   (5455, [1141931,0,1005431,28181,1049531,1005641,5,1035671,1016981,1005861,15287,1042391,2041131,1008161,3,1016561,1058991])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_95_ok :
    blocks6_95.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_95_transition :
    StageTransition 15015 17 survivors6 (blocks6_95.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_95_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_96 : List Block :=
  [(7765, [1016981,1000251,1051631,30491,1051631,1029581,3,1023911,14321,1051631,1013411,1005431,1012263,28751,1002281,5,1035671]),
   (8920, [0,1067801,3,1002281,37991,1067801,1045751,461,1067801,1021481,1000031,5,1014891,1000251,1026431,1018451,1042391])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_96_ok :
    blocks6_96.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_96_transition :
    StageTransition 15015 17 survivors6 (blocks6_96.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_96_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_97 : List Block :=
  [(11230, [0,1049531,1005641,5,1035671,1016981,1026431,1070111,1042391,1001861,1002341,3,41,66107,1070111,1060773,1005431]),
   (12385, [1035671,1004871,1026431,1035111,1042391,1065141,1018797,3,1023911,1088801,1088801,1063391,1005431,1088801,1049531,1005641,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_97_ok :
    blocks6_97.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_97_transition :
    StageTransition 15015 17 survivors6 (blocks6_97.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_97_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_98 : List Block :=
  [(13540, [0,1042391,1042391,3,1020341,1004937,1042391,1005081,1005431,1035111,1004651,1005641,5,1004871,1016981,1026431,1042391]),
   (14695, [1023911,1001231,1268771,2006481,1005431,1057143,1049531,1005641,5,2001021,1016981,5651,1268771,18521,2029401,1150961,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_98_ok :
    blocks6_98.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_98_transition :
    StageTransition 15015 17 survivors6 (blocks6_98.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_98_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_99 : List Block :=
  [(2095, [1011311,0,1013591,1018451,3,1002281,1018451,1018451,1018451,1009001,12161,14447,8231,5,1018451,1000587,1018451]),
   (4405, [1027691,1009001,1015901,1016823,1014821,5,1078301,1078301,1026431,1011311,70877,1001861,44267,3,1002281,1002897,1078301])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_99_ok :
    blocks6_99.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_99_transition :
    StageTransition 15015 17 survivors6 (blocks6_99.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_99_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_100 : List Block :=
  [(5560, [0,5,1002963,69029,1032993,1011311,1042391,1026987,1049,3,1002281,1062131,1157051,1014051,1009001,1018451,8969]),
   (6715, [1050581,1011311,1018211,1049,1050581,3,1002281,1050581,1050581,6197,1009001,1018451,191,2001051,5,2031081,1050581])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_100_ok :
    blocks6_100.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_100_transition :
    StageTransition 15015 17 survivors6 (blocks6_100.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_100_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_101 : List Block :=
  [(7870, [0,3,1002281,1001231,0,1027691,1009001,1018451,1000061,2687,5,1008641,1020341,16361,1011311,1042181,21377]),
   (11335, [1027691,3821,1011311,1007541,1021751,1027691,3,1002281,1027691,21839,1016981,1009001,1000601,1027691,1005851,5,1027691])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_101_ok :
    blocks6_101.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_101_transition :
    StageTransition 15015 17 survivors6 (blocks6_101.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_101_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_102 : List Block :=
  [(14800, [1001621,1070951,0,5,1019861,6197,1051631,1011311,191,1005431,1075991,3,1002281,6131,1033641,1027691,1009001]),
   (1045, [19469,1005641,1012541,3,1005851,1001231,7457,1051151,1026641,1451,2006691,13397,5,1003541,1020341,1019501,54581])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_102_ok :
    blocks6_102.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_102_transition :
    StageTransition 15015 17 survivors6 (blocks6_102.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_102_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_103 : List Block :=
  [(3355, [1026641,0,1049741,1035221,5,1003541,9767,1019501,1000601,1003761,1005641,1022441,3,1005851,1001231,1049741,1006271]),
   (7975, [1054361,461,1019471,2309,1052051,5,1003541,1013411,1005521,7457,18041,1005431,1451,3,1005851,1001231,1044351])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_103_ok :
    blocks6_103.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_103_transition :
    StageTransition 15015 17 survivors6 (blocks6_103.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_103_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_104 : List Block :=
  [(9130, [1002281,5,1003541,1063391,1019501,1098041,1049531,1005641,1001321,3,1005851,1000251,1015101,461,1026641,30491,12539]),
   (10285, [1019501,1018451,1026641,1000331,2001021,3,1002281,1001231,1026641,9767,1026641,1016411,1003761,1026641,5,1003541,1026641])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_104_ok :
    blocks6_104.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_104_transition :
    StageTransition 15015 17 survivors6 (blocks6_104.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_104_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_105 : List Block :=
  [(13750, [1000571,1045121,5,1003541,1024971,1005147,1045121,1042391,1005641,1045121,3,1004871,1001231,1005081,1045121,1026641,1045121]),
   (32, [0,1277,227,197,1697,137,107,1607,1001097,17,191,1487,1001283,1427,1000373,347,827])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_105_ok :
    blocks6_105.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_105_transition :
    StageTransition 15015 17 survivors6 (blocks6_105.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_105_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_106 : List Block :=
  [(6440, [2237,1000031,5,1003511,1009391,1009391,1008521,1000331,1002371,1009391,1002281,179,1007481,1000151,1002671,1001621,1000571]),
   (8, [0,10457,11549,3,2309,9929,7349,2729,8819,1040813,35279,3119,1049,2141,1000373,33599,419])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_106_ok :
    blocks6_106.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_106_transition :
    StageTransition 15015 17 survivors6 (blocks6_106.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_106_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_107 : List Block :=
  [(13868, [6089,41,419,1009473,1001283,11549,3,2309,11969,7349,2729,8819,1035863,1020393,3527,1049,2141]),
   (1583, [2729,8819,1006211,1020393,9239,1049,2549,6089,41,419,1009473,1001283,11549,3,2309,11969,7349])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_107_ok :
    blocks6_107.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_107_transition :
    StageTransition 15015 17 survivors6 (blocks6_107.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_107_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_108 : List Block :=
  [(2738, [9239,1049,10709,1000373,10139,419,1032083,1001283,11549,3,2309,5849,7349,2729,8819,1071353,35279]),
   (5048, [0,3,2309,1000653,6299,2729,6299,1931,6299,6299,1049,2141,6089,6299,419,6299,1001283])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_108_ok :
    blocks6_108.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_108_transition :
    StageTransition 15015 17 survivors6 (blocks6_108.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_108_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_109 : List Block :=
  [(6308, [0,1049,6089,6089,6089,419,4241,1002851,1000233,3,2309,4217,6089,461,3821,1931,1002543]),
   (5468, [0,11,2729,1006673,4787,7559,7559,1049,7559,1000373,7559,419,7559,7559,7559,3,2309])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_109_ok :
    blocks6_109.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_109_transition :
    StageTransition 15015 17 survivors6 (blocks6_109.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_109_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_110 : List Block :=
  [(6728, [1091,347,419,2129,1003313,1427,3,41,1000653,7349,2729,3821,8819,881,4241,1049,1002963]),
   (5678, [41,419,8231,1001283,2267,3,881,1871,7349,2729,8231,6449,7307,2687,1049,1301,6089])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_110_ok :
    blocks6_110.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_110_transition :
    StageTransition 15015 17 survivors6 (blocks6_110.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_110_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_111 : List Block :=
  [(5288, [4649,29,2549,4967,1877,1001543,1054673,1000157,3389,3,1289,239,12041,5279,659,1002467,2129]),
   (6443, [1877,1001543,1040813,1000157,3389,3,1289,239,12041,5279,659,1002467,2129,3119,29,2549,11699])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_111_ok :
    blocks6_111.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_111_transition :
    StageTransition 15015 17 survivors6 (blocks6_111.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_111_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_112 : List Block :=
  [(8018, [239,22037,5279,659,1010903,2129,4649,29,2549,1016363,4019,1001753,1009643,8009,3389,3,1289]),
   (2573, [149,6827,1619,569,821,1005003,3539,1004093,1031,29759,3929,29,3,5279,3299,13679,9767])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_112_ok :
    blocks6_112.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_112_transition :
    StageTransition 15015 17 survivors6 (blocks6_112.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_112_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_113 : List Block :=
  [(4883, [34589,1001621,3929,239,3,1009343,3299,23669,2129,149,1005521,1619,569,6659,1006703,11699,10139]),
   (6038, [3,5651,3299,23669,1008923,149,1009203,1619,569,6659,6197,11699,17789,191,2129,1001657,239])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_113_ok :
    blocks6_113.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_113_transition :
    StageTransition 15015 17 survivors6 (blocks6_113.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_113_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_114 : List Block :=
  [(6248, [0,2729,659,7457,1005563,3929,1451,3,1000173,3299,2969,2129,149,3257,197,569,6659]),
   (6668, [1031,6449,3929,29,3,5279,1871,6449,1000593,149,3389,1619,569,821,617,1002287,1002903])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_114_ok :
    blocks6_114.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_114_transition :
    StageTransition 15015 17 survivors6 (blocks6_114.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_114_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_115 : List Block :=
  [(2153, [1877,821,2129,149,6959,1619,569,4517,12041,1008363,1002791,25307,1010903,3929,29,3,1009343]),
   (5618, [0,3929,29,3,6869,1877,821,2129,149,6869,1619,569,4517,6869,6869,2801,6869])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_115_ok :
    blocks6_115.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_115_transition :
    StageTransition 15015 17 survivors6 (blocks6_115.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_115_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_116 : List Block :=
  [(6878, [29,1619,569,239,3467,6659,2081,191,6659,1787,6449,3,6659,1031,827,6659,149]),
   (5948, [311,2129,6779,1001553,6827,59,1151,821,4049,857,1949,9929,8291,101,3,269,149])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_116_ok :
    blocks6_116.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_116_transition :
    StageTransition 15015 17 survivors6 (blocks6_116.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_116_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_117 : List Block :=
  [(593, [26729,4259,569,1027361,8969,59,9719,5099,1001063,2999,1001231,1039563,1009343,3299,3,269,2789]),
   (8678, [0,8291,101,3,269,2789,311,4259,569,1001553,1427,59,9719,5099,1001063,857,1949])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_117_ok :
    blocks6_117.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_117_transition :
    StageTransition 15015 17 survivors6 (blocks6_117.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_117_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_118 : List Block :=
  [(14453, [3,269,1001231,1001987,4259,569,6449,1000503,59,4721,2549,1001063,2999,1949,8969,1027803,1007237]),
   (8588, [3,3329,11,1229,179,6269,227,599,3119,5639,1019,3539,7487,5009,9929,1481,1151])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_118_ok :
    blocks6_118.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_118_transition :
    StageTransition 15015 17 survivors6 (blocks6_118.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_118_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_119 : List Block :=
  [(10163, [599,3119,5639,1019,3539,9629,5009,65579,17189,431,3,1000073,11,1229,179,6269,42017]),
   (6908, [59,1451,599,269,5639,1019,2111,1001777,5009,6689,6689,2789,3,1061,857,1229,179])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_119_ok :
    blocks6_119.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_119_transition :
    StageTransition 15015 17 survivors6 (blocks6_119.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_119_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_120 : List Block :=
  [(98, [0,63599,0,172169,49739,5849,3,86369,20549,0,94949,569,124979,176459,3539,9629,151379]),
   (1253, [34031,5849,3,1035053,9629,23669,45119,6689,45119,45119,3539,45119,10007,45119,20549,4001,25799])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_120_ok :
    blocks6_120.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_120_transition :
    StageTransition 15015 17 survivors6 (blocks6_120.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_120_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_121 : List Block :=
  [(3563, [36341,0,3539,1037363,11939,0,17189,8999,809,42281,5849,3,39239,239,22859,30269,8819]),
   (5873, [599,1009643,5849,3,1003637,27689,44279,14561,3119,49739,33149,3329,14627,2549,25169,16979,49739])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_121_ok :
    blocks6_121.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_121_transition :
    StageTransition 15015 17 survivors6 (blocks6_121.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_121_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_122 : List Block :=
  [(8183, [4001,1011953,19379,569,49409,0,179,63599,109469,43649,1010861,5639,3,10889,10007,65699,40037]),
   (9338, [0,5519,10889,63599,16139,7949,44129,5849,3,21599,2087,1112207,32117,39839,27059,26111,3539])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_122_ok :
    blocks6_122.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_122_transition :
    StageTransition 15015 17 survivors6 (blocks6_122.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_122_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_123 : List Block :=
  [(10493, [84389,0,36341,239,3,30269,8819,19181,84389,84389,1013171,7949,3539,5,5009,21599,42281]),
   (11648, [3,22481,0,5,0,135209,46439,71387,3539,23909,62129,131447,63599,160619,160619,49739,5849])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_123_ok :
    blocks6_123.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_123_transition :
    StageTransition 15015 17 survivors6 (blocks6_123.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_123_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_124 : List Block :=
  [(13958, [1002713,10139,0,1303013,63599,70199,0,49739,5849,3,1006703,1116827,1182893,1061681,135209,67757,31721]),
   (2513, [2237,0,12071,11939,281,26261,16139,7949,59,9419,3,179,149,5009,4271,9431,16451])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_124_ok :
    blocks6_124.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_124_transition :
    StageTransition 15015 17 survivors6 (blocks6_124.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_124_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_125 : List Block :=
  [(4823, [641,6659,3,179,2591,5,29759,36779,15329,2237,60647,1012583,11939,23027,4019,72647,80669]),
   (7133, [55619,2237,16691,1040933,11939,23027,3821,1015817,106781,4547,9419,3,179,9629,5009,0,22697])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_125_ok :
    blocks6_125.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_125_transition :
    StageTransition 15015 17 survivors6 (blocks6_125.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_125_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_126 : List Block :=
  [(8288, [0,9629,9629,9629,9629,4547,9419,3,179,9629,1001033,2027,9629,9629,191,7211,1049]),
   (9443, [3557,4547,2789,3,179,9629,5009,18131,6689,16649,2237,59,22367,11939,23027,16361,25799])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_126_ok :
    blocks6_126.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_126_transition :
    StageTransition 15015 17 survivors6 (blocks6_126.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_126_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_127 : List Block :=
  [(14063, [21839,599,4547,5849,3,179,9629,5009,69029,3119,1016741,2237,3329,41759,11939,20981,16979]),
   (308, [0,9437,10427,84347,9041,4421,70487,10889,6269,0,99131,1013723,11351,3,2111,857,32141])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_127_ok :
    blocks6_127.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_127_transition :
    StageTransition 15015 17 survivors6 (blocks6_127.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_127_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_128 : List Block :=
  [(1463, [9041,3299,1010093,4157,6269,3389,35837,15971,11351,3,2111,7589,14387,22109,659,10427,17027]),
   (7238, [0,857,0,599,9437,5849,3,2111,27689,32141,38609,3119,10427,19889,3329,4421,38609])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_128_ok :
    blocks6_128.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_128_transition :
    StageTransition 15015 17 survivors6 (blocks6_128.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_128_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_129 : List Block :=
  [(8393, [3119,11351,3,179,3299,1025603,4157,1000151,5639,1030181,9041,4421,21317,2729,6269,58367,32939]),
   (9548, [0,3167,10889,10889,10427,10889,9041,4421,10889,179,659,7457,10889,9239,1451,3,2111])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_129_ok :
    blocks6_129.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_129_transition :
    StageTransition 15015 17 survivors6 (blocks6_129.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_129_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_130 : List Block :=
  [(11858, [617,5477,6269,35507,29567,15971,11351,3,2111,24419,2969,9767,17489,10427,7949,9041,5]),
   (1568, [21839,599,3119,9929,3,179,1061,5,32939,13829,5639,2339,12611,137,3371,32939,27689])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_130_ok :
    blocks6_130.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_130_transition :
    StageTransition 15015 17 survivors6 (blocks6_130.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_130_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_131 : List Block :=
  [(3878, [32831,59,13997,3557,1006073,137,3371,71,1008713,16139,599,1787,53267,3,21599,1061,5]),
   (8498, [5,111269,28109,13997,1026203,12611,137,3371,13337,21059,108959,599,19541,37361,3,1009043,1061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_131_ok :
    blocks6_131.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_131_transition :
    StageTransition 15015 17 survivors6 (blocks6_131.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_131_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_132 : List Block :=
  [(2828, [1033403,1011953,0,157049,7589,1056503,1035053,38609,116099,28349,1037693,1000733,3,10889,6269,11,85667]),
   (3983, [45119,7757,1012613,1006673,1001747,25799,2309,9419,3,10889,1002383,11,1619,659,5741,28349,9239])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_132_ok :
    blocks6_132.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_132_transition :
    StageTransition 15015 17 survivors6 (blocks6_132.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_132_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_133 : List Block :=
  [(5138, [0,1319,6689,177209,3,10889,6269,11,1028837,42179,27059,1019,10067,9419,1229,1005683,38609]),
   (6293, [3,10067,6269,11,29669,8219,27059,56099,3539,1028081,11939,118799,3929,2969,809,9041,11549])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_133_ok :
    blocks6_133.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_133_transition :
    StageTransition 15015 17 survivors6 (blocks6_133.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_133_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_134 : List Block :=
  [(8603, [1002713,12377,1949,25169,1006367,10529,599,17291,5849,3,10889,6269,11,1000073,3119,11351,22541]),
   (9758, [0,38609,28547,3119,1011953,3,179,6269,11,35279,13829,5639,38609,1037693,5849,38609,38609])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_134_ok :
    blocks6_134.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_134_transition :
    StageTransition 15015 17 survivors6 (blocks6_134.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_134_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_135 : List Block :=
  [(10913, [5639,3,4259,659,11,33329,1006673,1000733,32939,18119,1013591,827,179,1002383,84809,35279,13829]),
   (14378, [0,10859,0,22739,1289,44087,3,10889,6269,5,7127,17489,27059,45179,2111,1014923,32141])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_135_ok :
    blocks6_135.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_135_transition :
    StageTransition 15015 17 survivors6 (blocks6_135.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_135_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_136 : List Block :=
  [(2933, [2657,1006703,16979,37307,32939,3119,37307,3,179,347,3581,599,569,5639,809,19751,5849]),
   (6398, [0,17,809,1006073,5,2657,71,2591,1013171,19751,3119,137,3,4967,347,3581,599])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_136_ok :
    blocks6_136.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_136_transition :
    StageTransition 15015 17 survivors6 (blocks6_136.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_136_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_137 : List Block :=
  [(7553, [1667,2657,16187,16979,23909,23909,3119,23909,3,4967,347,5,599,4229,23909,809,19751]),
   (9863, [3,4967,347,3581,599,65027,6551,809,19751,30839,2657,21599,16979,47657,32939,3119,61331])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_137_ok :
    blocks6_137.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_137_transition :
    StageTransition 15015 17 survivors6 (blocks6_137.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_137_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_138 : List Block :=
  [(12173, [19751,14009,2657,281,16979,29387,8861,1997,9419,3,269,347,3581,599,6689,44699,809]),
   (3038, [6689,182711,3,1002713,3917,1015817,0,1102253,7877,27941,1039841,1871,14081,1607,20549,1182893,129119])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_138_ok :
    blocks6_138.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_138_transition :
    StageTransition 15015 17 survivors6 (blocks6_138.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_138_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_139 : List Block :=
  [(5348, [0,6689,6689,6689,6689,1607,6689,6689,6689,6689,6689,3,6689,3917,6689,4271,6689]),
   (6503, [617,1607,15137,22859,4271,6689,2267,3,4049,3917,1004903,22859,19427,8999,1019,22859,9419])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_139_ok :
    blocks6_139.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_139_transition :
    StageTransition 15015 17 survivors6 (blocks6_139.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_139_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_140 : List Block :=
  [(7658, [809,1277,8999,3,8537,3917,8999,3851,8999,8999,8999,3539,8999,7349,1607,8999,419]),
   (8813, [3539,3917,1017443,599,17189,8999,809,1000571,6359,14081,1607,6269,6449,25169,3329,15731,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_140_ok :
    blocks6_140.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_140_transition :
    StageTransition 15015 17 survivors6 (blocks6_140.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_140_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_141 : List Block :=
  [(9968, [3119,6449,27941,3329,58787,14081,1607,16979,1016741,599,1002713,5849,3,8537,1871,22859,2729]),
   (13433, [3,8537,3917,617,47807,15359,8999,3257,39227,20639,1011833,1607,11069,1004903,7949,6689,47807])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_141_ok :
    blocks6_141.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_141_transition :
    StageTransition 15015 17 survivors6 (blocks6_141.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_141_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_142 : List Block :=
  [(833, [17189,8999,809,3527,5639,3,12107,6269,12041,17189,1481,6959,7949,3329,29,3581,6089]),
   (5453, [179,0,16649,809,13829,5639,3,10889,2999,25307,39827,1481,28277,2129,3329,22271,10709])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_142_ok :
    blocks6_142.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_142_transition :
    StageTransition 15015 17 survivors6 (blocks6_142.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_142_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_143 : List Block :=
  [(6608, [0,227,3,7949,7487,7949,281,1481,7949,7949,3329,347,7949,6299,7949,7949,809]),
   (8918, [0,3461,3329,8597,11117,22271,2591,19697,809,22271,29,3,12107,7487,5,22271,1481])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_143_ok :
    blocks6_143.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_143_transition :
    StageTransition 15015 17 survivors6 (blocks6_143.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_143_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_144 : List Block :=
  [(11228, [809,20357,5639,3,12107,7487,44381,97499,1481,28277,2339,3329,22271,1054673,83717,11777,44699]),
   (12383, [12107,7487,21017,2129,1481,28277,7949,3329,9629,2141,68207,2999,25307,809,49529,5639,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_144_ok :
    blocks6_144.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_144_transition :
    StageTransition 15015 17 survivors6 (blocks6_144.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_144_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_145 : List Block :=
  [(13538, [1481,9719,7949,3329,1151,26891,7211,20549,26891,809,4649,5639,3,281,5441,26891,6299]),
   (938, [3,10067,11057,617,0,6689,431,7949,63197,5,5009,4049,4127,8999,34157,1487,24917])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_145_ok :
    blocks6_145.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_145_transition :
    StageTransition 15015 17 survivors6 (blocks6_145.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_145_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_146 : List Block :=
  [(4403, [4127,8999,28547,13829,24917,3,1091,11057,1949,129119,6689,431,18251,84317,17987,22859,1092893]),
   (5558, [0,3,18911,11057,7757,18911,6689,431,18911,18119,9629,3467,18911,4127,8999,4481,13829])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_146_ok :
    blocks6_146.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_146_transition :
    StageTransition 15015 17 survivors6 (blocks6_146.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_146_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_147 : List Block :=
  [(12488, [431,8969,13829,5849,101,13829,4127,8999,13829,1000151,13829,3,179,11057,13829,2729,6689]),
   (1043, [8819,4001,1019,1003733,5849,1229,1028837,17189,11549,7949,3329,36341,3,3539,239,10007,6299])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_147_ok :
    blocks6_147.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_147_transition :
    StageTransition 15015 17 survivors6 (blocks6_147.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_147_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_148 : List Block :=
  [(7973, [2087,16139,1319,3329,5741,3,3539,14627,5519,36341,1006373,4001,1019,2309,5849,1229,10889]),
   (12593, [1006703,1016363,75401,2339,3329,32369,3,3539,10139,10007,1015271,20357,4001,1019,34031,5849,1229])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_148_ok :
    blocks6_148.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_148_transition :
    StageTransition 15015 17 survivors6 (blocks6_148.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_148_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_149 : List Block :=
  [(13748, [569,8291,3,3539,659,10007,31391,9239,4001,1019,18521,5849,1229,45119,1481,45119,7949]),
   (10889, [179,149,1010861,599,59,29,1000271,3539,2999,419,1013171,3929,1000151,809,269,239,1229])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_149_ok :
    blocks6_149.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_149_transition :
    StageTransition 15015 17 survivors6 (blocks6_149.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_149_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks6_150 : List Block :=
  [(2309, [269,239,1229,179,1000073,2018661,599,59,29,1019,3539,2999,11,2005011,2000181,3389,809])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_150_ok :
    blocks6_150.all (blockOK 15015 17 survivors6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks6_150_transition :
    StageTransition 15015 17 survivors6 (blocks6_150.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks6_150_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents6 : List ℕ :=
  ((((((((blocks6_0.map Prod.fst) ++ (blocks6_1.map Prod.fst)) ++ ((blocks6_2.map Prod.fst) ++ (blocks6_3.map Prod.fst))) ++ (((blocks6_4.map Prod.fst) ++ (blocks6_5.map Prod.fst)) ++ ((blocks6_6.map Prod.fst) ++ ((blocks6_7.map Prod.fst) ++ (blocks6_8.map Prod.fst))))) ++ ((((blocks6_9.map Prod.fst) ++ (blocks6_10.map Prod.fst)) ++ ((blocks6_11.map Prod.fst) ++ (blocks6_12.map Prod.fst))) ++ (((blocks6_13.map Prod.fst) ++ (blocks6_14.map Prod.fst)) ++ ((blocks6_15.map Prod.fst) ++ ((blocks6_16.map Prod.fst) ++ (blocks6_17.map Prod.fst)))))) ++ (((((blocks6_18.map Prod.fst) ++ (blocks6_19.map Prod.fst)) ++ ((blocks6_20.map Prod.fst) ++ (blocks6_21.map Prod.fst))) ++ (((blocks6_22.map Prod.fst) ++ (blocks6_23.map Prod.fst)) ++ ((blocks6_24.map Prod.fst) ++ ((blocks6_25.map Prod.fst) ++ (blocks6_26.map Prod.fst))))) ++ ((((blocks6_27.map Prod.fst) ++ (blocks6_28.map Prod.fst)) ++ ((blocks6_29.map Prod.fst) ++ ((blocks6_30.map Prod.fst) ++ (blocks6_31.map Prod.fst)))) ++ (((blocks6_32.map Prod.fst) ++ (blocks6_33.map Prod.fst)) ++ ((blocks6_34.map Prod.fst) ++ ((blocks6_35.map Prod.fst) ++ (blocks6_36.map Prod.fst))))))) ++ ((((((blocks6_37.map Prod.fst) ++ (blocks6_38.map Prod.fst)) ++ ((blocks6_39.map Prod.fst) ++ (blocks6_40.map Prod.fst))) ++ (((blocks6_41.map Prod.fst) ++ (blocks6_42.map Prod.fst)) ++ ((blocks6_43.map Prod.fst) ++ ((blocks6_44.map Prod.fst) ++ (blocks6_45.map Prod.fst))))) ++ ((((blocks6_46.map Prod.fst) ++ (blocks6_47.map Prod.fst)) ++ ((blocks6_48.map Prod.fst) ++ ((blocks6_49.map Prod.fst) ++ (blocks6_50.map Prod.fst)))) ++ (((blocks6_51.map Prod.fst) ++ (blocks6_52.map Prod.fst)) ++ ((blocks6_53.map Prod.fst) ++ ((blocks6_54.map Prod.fst) ++ (blocks6_55.map Prod.fst)))))) ++ (((((blocks6_56.map Prod.fst) ++ (blocks6_57.map Prod.fst)) ++ ((blocks6_58.map Prod.fst) ++ (blocks6_59.map Prod.fst))) ++ (((blocks6_60.map Prod.fst) ++ (blocks6_61.map Prod.fst)) ++ ((blocks6_62.map Prod.fst) ++ ((blocks6_63.map Prod.fst) ++ (blocks6_64.map Prod.fst))))) ++ ((((blocks6_65.map Prod.fst) ++ (blocks6_66.map Prod.fst)) ++ ((blocks6_67.map Prod.fst) ++ ((blocks6_68.map Prod.fst) ++ (blocks6_69.map Prod.fst)))) ++ (((blocks6_70.map Prod.fst) ++ (blocks6_71.map Prod.fst)) ++ ((blocks6_72.map Prod.fst) ++ ((blocks6_73.map Prod.fst) ++ (blocks6_74.map Prod.fst)))))))) ++ (((((((blocks6_75.map Prod.fst) ++ (blocks6_76.map Prod.fst)) ++ ((blocks6_77.map Prod.fst) ++ (blocks6_78.map Prod.fst))) ++ (((blocks6_79.map Prod.fst) ++ (blocks6_80.map Prod.fst)) ++ ((blocks6_81.map Prod.fst) ++ ((blocks6_82.map Prod.fst) ++ (blocks6_83.map Prod.fst))))) ++ ((((blocks6_84.map Prod.fst) ++ (blocks6_85.map Prod.fst)) ++ ((blocks6_86.map Prod.fst) ++ ((blocks6_87.map Prod.fst) ++ (blocks6_88.map Prod.fst)))) ++ (((blocks6_89.map Prod.fst) ++ (blocks6_90.map Prod.fst)) ++ ((blocks6_91.map Prod.fst) ++ ((blocks6_92.map Prod.fst) ++ (blocks6_93.map Prod.fst)))))) ++ (((((blocks6_94.map Prod.fst) ++ (blocks6_95.map Prod.fst)) ++ ((blocks6_96.map Prod.fst) ++ (blocks6_97.map Prod.fst))) ++ (((blocks6_98.map Prod.fst) ++ (blocks6_99.map Prod.fst)) ++ ((blocks6_100.map Prod.fst) ++ ((blocks6_101.map Prod.fst) ++ (blocks6_102.map Prod.fst))))) ++ ((((blocks6_103.map Prod.fst) ++ (blocks6_104.map Prod.fst)) ++ ((blocks6_105.map Prod.fst) ++ ((blocks6_106.map Prod.fst) ++ (blocks6_107.map Prod.fst)))) ++ (((blocks6_108.map Prod.fst) ++ (blocks6_109.map Prod.fst)) ++ ((blocks6_110.map Prod.fst) ++ ((blocks6_111.map Prod.fst) ++ (blocks6_112.map Prod.fst))))))) ++ ((((((blocks6_113.map Prod.fst) ++ (blocks6_114.map Prod.fst)) ++ ((blocks6_115.map Prod.fst) ++ (blocks6_116.map Prod.fst))) ++ (((blocks6_117.map Prod.fst) ++ (blocks6_118.map Prod.fst)) ++ ((blocks6_119.map Prod.fst) ++ ((blocks6_120.map Prod.fst) ++ (blocks6_121.map Prod.fst))))) ++ ((((blocks6_122.map Prod.fst) ++ (blocks6_123.map Prod.fst)) ++ ((blocks6_124.map Prod.fst) ++ ((blocks6_125.map Prod.fst) ++ (blocks6_126.map Prod.fst)))) ++ (((blocks6_127.map Prod.fst) ++ (blocks6_128.map Prod.fst)) ++ ((blocks6_129.map Prod.fst) ++ ((blocks6_130.map Prod.fst) ++ (blocks6_131.map Prod.fst)))))) ++ (((((blocks6_132.map Prod.fst) ++ (blocks6_133.map Prod.fst)) ++ ((blocks6_134.map Prod.fst) ++ (blocks6_135.map Prod.fst))) ++ (((blocks6_136.map Prod.fst) ++ (blocks6_137.map Prod.fst)) ++ ((blocks6_138.map Prod.fst) ++ ((blocks6_139.map Prod.fst) ++ (blocks6_140.map Prod.fst))))) ++ ((((blocks6_141.map Prod.fst) ++ (blocks6_142.map Prod.fst)) ++ ((blocks6_143.map Prod.fst) ++ ((blocks6_144.map Prod.fst) ++ (blocks6_145.map Prod.fst)))) ++ (((blocks6_146.map Prod.fst) ++ (blocks6_147.map Prod.fst)) ++ ((blocks6_148.map Prod.fst) ++ ((blocks6_149.map Prod.fst) ++ (blocks6_150.map Prod.fst)))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents6_align : parents6 = survivors5 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents6_step :
    StageTransition 15015 17 survivors6 parents6 :=
  (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks6_0_transition blocks6_1_transition) (transitionAppend blocks6_2_transition blocks6_3_transition)) (transitionAppend (transitionAppend blocks6_4_transition blocks6_5_transition) (transitionAppend blocks6_6_transition (transitionAppend blocks6_7_transition blocks6_8_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks6_9_transition blocks6_10_transition) (transitionAppend blocks6_11_transition blocks6_12_transition)) (transitionAppend (transitionAppend blocks6_13_transition blocks6_14_transition) (transitionAppend blocks6_15_transition (transitionAppend blocks6_16_transition blocks6_17_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks6_18_transition blocks6_19_transition) (transitionAppend blocks6_20_transition blocks6_21_transition)) (transitionAppend (transitionAppend blocks6_22_transition blocks6_23_transition) (transitionAppend blocks6_24_transition (transitionAppend blocks6_25_transition blocks6_26_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks6_27_transition blocks6_28_transition) (transitionAppend blocks6_29_transition (transitionAppend blocks6_30_transition blocks6_31_transition))) (transitionAppend (transitionAppend blocks6_32_transition blocks6_33_transition) (transitionAppend blocks6_34_transition (transitionAppend blocks6_35_transition blocks6_36_transition)))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks6_37_transition blocks6_38_transition) (transitionAppend blocks6_39_transition blocks6_40_transition)) (transitionAppend (transitionAppend blocks6_41_transition blocks6_42_transition) (transitionAppend blocks6_43_transition (transitionAppend blocks6_44_transition blocks6_45_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks6_46_transition blocks6_47_transition) (transitionAppend blocks6_48_transition (transitionAppend blocks6_49_transition blocks6_50_transition))) (transitionAppend (transitionAppend blocks6_51_transition blocks6_52_transition) (transitionAppend blocks6_53_transition (transitionAppend blocks6_54_transition blocks6_55_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks6_56_transition blocks6_57_transition) (transitionAppend blocks6_58_transition blocks6_59_transition)) (transitionAppend (transitionAppend blocks6_60_transition blocks6_61_transition) (transitionAppend blocks6_62_transition (transitionAppend blocks6_63_transition blocks6_64_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks6_65_transition blocks6_66_transition) (transitionAppend blocks6_67_transition (transitionAppend blocks6_68_transition blocks6_69_transition))) (transitionAppend (transitionAppend blocks6_70_transition blocks6_71_transition) (transitionAppend blocks6_72_transition (transitionAppend blocks6_73_transition blocks6_74_transition))))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks6_75_transition blocks6_76_transition) (transitionAppend blocks6_77_transition blocks6_78_transition)) (transitionAppend (transitionAppend blocks6_79_transition blocks6_80_transition) (transitionAppend blocks6_81_transition (transitionAppend blocks6_82_transition blocks6_83_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks6_84_transition blocks6_85_transition) (transitionAppend blocks6_86_transition (transitionAppend blocks6_87_transition blocks6_88_transition))) (transitionAppend (transitionAppend blocks6_89_transition blocks6_90_transition) (transitionAppend blocks6_91_transition (transitionAppend blocks6_92_transition blocks6_93_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks6_94_transition blocks6_95_transition) (transitionAppend blocks6_96_transition blocks6_97_transition)) (transitionAppend (transitionAppend blocks6_98_transition blocks6_99_transition) (transitionAppend blocks6_100_transition (transitionAppend blocks6_101_transition blocks6_102_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks6_103_transition blocks6_104_transition) (transitionAppend blocks6_105_transition (transitionAppend blocks6_106_transition blocks6_107_transition))) (transitionAppend (transitionAppend blocks6_108_transition blocks6_109_transition) (transitionAppend blocks6_110_transition (transitionAppend blocks6_111_transition blocks6_112_transition)))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks6_113_transition blocks6_114_transition) (transitionAppend blocks6_115_transition blocks6_116_transition)) (transitionAppend (transitionAppend blocks6_117_transition blocks6_118_transition) (transitionAppend blocks6_119_transition (transitionAppend blocks6_120_transition blocks6_121_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks6_122_transition blocks6_123_transition) (transitionAppend blocks6_124_transition (transitionAppend blocks6_125_transition blocks6_126_transition))) (transitionAppend (transitionAppend blocks6_127_transition blocks6_128_transition) (transitionAppend blocks6_129_transition (transitionAppend blocks6_130_transition blocks6_131_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks6_132_transition blocks6_133_transition) (transitionAppend blocks6_134_transition blocks6_135_transition)) (transitionAppend (transitionAppend blocks6_136_transition blocks6_137_transition) (transitionAppend blocks6_138_transition (transitionAppend blocks6_139_transition blocks6_140_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks6_141_transition blocks6_142_transition) (transitionAppend blocks6_143_transition (transitionAppend blocks6_144_transition blocks6_145_transition))) (transitionAppend (transitionAppend blocks6_146_transition blocks6_147_transition) (transitionAppend blocks6_148_transition (transitionAppend blocks6_149_transition blocks6_150_transition))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors7 : List ℕ := [2771374,34,2238424,614074,5080,14320,6340,8020,15280,6250,7510,5410,9310,8260,6160,8680,15100,5860,11320,5650,7960,100,20890,41680,19840,8290,10600,310,11860,15430,6190,8500,17950,6400,5350,9970,20470,8920,13540,17110,5560,67930,8,6248,5618,8678,98,30128,18578,43988,8288,308,9548,5138,9758,14378,6608,60998]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_0 : List Block :=
  [(246124, [59,239,419,29,2041389,5519,569,179,1326993,3,149,11159,2789,2969,6569,1049,659,269,1019])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_0_ok :
    blocks7_0.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_0_transition :
    StageTransition 255255 19 survivors7 (blocks7_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_1 : List Block :=
  [(218824, [2969,6569,1049,659,269,1019,11,239,419,29,0,5519,569,179,2135469,3,149,11159,2789])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_1_ok :
    blocks7_1.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_1_transition :
    StageTransition 255255 19 survivors7 (blocks7_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_2 : List Block :=
  [(24784, [1019,59,239,419,29,1106367,5519,569,179,1291293,3,149,11,2789,2969,6569,1049,659,269])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_2_ok :
    blocks7_2.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_2_transition :
    StageTransition 255255 19 survivors7 (blocks7_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_3 : List Block :=
  [(34, [0,5519,569,179,1028403,3,149,11159,11,2969,6569,1049,659,269,1019,59,239,419,29])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_3_ok :
    blocks7_3.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_3_transition :
    StageTransition 255255 19 survivors7 (blocks7_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_4 : List Block :=
  [(120154, [59,239,419,29,1238151,1001103,569,179,1437357,3,149,11159,11,2969,6569,1049,659,269,1019])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_4_ok :
    blocks7_4.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_4_transition :
    StageTransition 255255 19 survivors7 (blocks7_4.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_4_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_5 : List Block :=
  [(61249, [149,8537,2789,2969,6569,1049,659,269,1019,59,239,419,29,1323243,5519,569,179,1327401,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_5_ok :
    blocks7_5.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_5_transition :
    StageTransition 255255 19 survivors7 (blocks7_5.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_5_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_6 : List Block :=
  [(196384, [1049,659,269,1019,59,239,419,29,0,5519,569,179,1847151,3,149,8537,2789,2969,6569])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_6_ok :
    blocks7_6.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_6_transition :
    StageTransition 255255 19 survivors7 (blocks7_6.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_6_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_7 : List Block :=
  [(27334, [149,11159,2789,2969,6569,1049,659,269,1019,59,239,419,29,1038231,1001103,569,179,1038231,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_7_ok :
    blocks7_7.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_7_transition :
    StageTransition 255255 19 survivors7 (blocks7_7.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_7_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_8 : List Block :=
  [(103564, [1000251,179,0,3,149,11159,11,2969,6569,1049,659,269,1019,59,239,419,29,1022691,5519])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_8_ok :
    blocks7_8.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_8_transition :
    StageTransition 255255 19 survivors7 (blocks7_8.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_8_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_9 : List Block :=
  [(223684, [419,29,1015101,5519,569,179,1038231,3,149,11159,11,2969,6569,1049,659,269,1019,59,239])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_9_ok :
    blocks7_9.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_9_transition :
    StageTransition 255255 19 survivors7 (blocks7_9.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_9_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_10 : List Block :=
  [(6970, [149,1002851,1002551,1008311,1000331,3671,3461,3,1000031,1151,1003691,5,1000941,4721,5519,2801,17,1008311,2591])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_10_ok :
    blocks7_10.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_10_transition :
    StageTransition 255255 19 survivors7 (blocks7_10.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_10_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_11 : List Block :=
  [(8230, [3,3251,1009781,1006271,5,4931,4721,1014731,521,1002411,2001171,311,101,1005981,6779,1004441,1000331,2004231,1002131])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_11_ok :
    blocks7_11.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_11_transition :
    StageTransition 255255 19 survivors7 (blocks7_11.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_11_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_12 : List Block :=
  [(12850, [4091,617,1004441,1000331,1006211,1002131,3,1001361,1007121,6779,5,4931,4721,2005701,14591,1002411,1004951,311,101])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_12_ok :
    blocks7_12.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_12_transition :
    StageTransition 255255 19 survivors7 (blocks7_12.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_12_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_13 : List Block :=
  [(16420, [1002341,1008311,3,1000031,1009781,1013121,5,1031,1015461,1010601,521,1031601,8291,311,1014731,5231,1004651,1013751,3671])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_13_ok :
    blocks7_13.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_13_transition :
    StageTransition 255255 19 survivors7 (blocks7_13.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_13_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_14 : List Block :=
  [(5080, [0,101,1000571,1000271,569,1002441,1000131,269,3,1006421,3251,1006421,5,1003691,1006421,1001291,1006421,1002411,1006421])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_14_ok :
    blocks7_14.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_14_transition :
    StageTransition 255255 19 survivors7 (blocks7_14.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_14_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_15 : List Block :=
  [(14320, [0,3,5441,857,1007681,5,1003691,2711,227,1003181,5651,4001,1006653,2004861,101,1004651,1002551,1000331,1014401])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_15_ok :
    blocks7_15.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_15_transition :
    StageTransition 255255 19 survivors7 (blocks7_15.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_15_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_16 : List Block :=
  [(6340, [0,3,1007681,1007681,1007681,5,1000941,1007681,1005381,269,1003061,5099,311,101,1002851,1002551,2004861,1000541,1006421])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_16_ok :
    blocks7_16.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_16_transition :
    StageTransition 255255 19 survivors7 (blocks7_16.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_16_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_17 : List Block :=
  [(21460, [227,2001171,1012491,8291,1014821,101,1010831,1008731,1013751,1000331,1006421,1025111,3,18917,1002671,10271,5,1003691,1024671])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_17_ok :
    blocks7_17.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_17_transition :
    StageTransition 255255 19 survivors7 (blocks7_17.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_17_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_18 : List Block :=
  [(7810, [5,1003691,1003301,1005851,3299,1009151,1002411,2999,101,1008641,1000751,6569,1005381,1006421,6359,3,1000031,1002011,1009151])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_18_ok :
    blocks7_18.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_18_transition :
    StageTransition 255255 19 survivors7 (blocks7_18.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_18_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_19 : List Block :=
  [(8020, [0,4637,5,1012911,1014731,4721,1012491,1003181,311,1949,1014731,101,1000353,5477,6569,3851,1014633,3,9341])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_19_ok :
    blocks7_19.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_19_transition :
    StageTransition 255255 19 survivors7 (blocks7_19.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_19_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_20 : List Block :=
  [(22000, [1000031,9767,1013121,1006271,461,641,1003301,17189,2008821,3,1004871,11,1002551,5,20549,1018211,1000151,3371,1319])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_20_ok :
    blocks7_20.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_20_transition :
    StageTransition 255255 19 survivors7 (blocks7_20.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_20_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_21 : List Block :=
  [(15280, [0,431,3,2111,1002671,1000571,5,1002551,14321,269,1000151,1016931,1005711,1607,1061,4091,2309,1001291,1000061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_21_ok :
    blocks7_21.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_21_transition :
    StageTransition 255255 19 survivors7 (blocks7_21.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_21_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_22 : List Block :=
  [(19900, [1005821,1001621,1011491,1003511,2237,1009181,1014951,431,3,1008461,809,1004561,5,1002341,1016411,9461,22571,1002131,7949])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_22_ok :
    blocks7_22.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_22_transition :
    StageTransition 255255 19 survivors7 (blocks7_22.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_22_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_23 : List Block :=
  [(6250, [0,1002131,1001741,1009901,1949,1009901,1301,1009901,521,179,4421,3,3821,11,1004561,5,1002341,3581,1000151])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_23_ok :
    blocks7_23.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_23_transition :
    StageTransition 255255 19 survivors7 (blocks7_23.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_23_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_24 : List Block :=
  [(7510, [0,1003301,2003001,1006311,3,1004211,2111,1002671,5,1013451,1013451,6269,1481,4967,1004021,1013451,2011161,1003511,7211])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_24_ok :
    blocks7_24.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_24_transition :
    StageTransition 255255 19 survivors7 (blocks7_24.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_24_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_25 : List Block :=
  [(5410, [0,431,1000991,3,9677,2111,11,5,1004451,11351,1002131,11351,11351,1004021,2005701,1001621,1008081,11351,1031])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_25_ok :
    blocks7_25.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_25_transition :
    StageTransition 255255 19 survivors7 (blocks7_25.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_25_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_26 : List Block :=
  [(6670, [5,1002551,1008011,1001861,1000031,3371,1721,1008011,1000941,599,1008011,1008011,641,431,1003181,3,1008011,1002671,1000571])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_26_ok :
    blocks7_26.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_26_transition :
    StageTransition 255255 19 survivors7 (blocks7_26.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_26_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_27 : List Block :=
  [(17170, [1006961,3,2111,4001,11,5,1002341,1004441,9461,1000031,41,1023671,1005821,1061,1013681,1005981,1009391,1000251,4421])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_27_ok :
    blocks7_27.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_27_transition :
    StageTransition 255255 19 survivors7 (blocks7_27.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_27_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_28 : List Block :=
  [(10240, [1000031,1002131,1001361,1005431,1016741,10427,1011491,1016741,1003301,431,1003181,3,2111,1002671,11,5,1000251,1004441,1005861])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_28_ok :
    blocks7_28.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_28_transition :
    StageTransition 255255 19 survivors7 (blocks7_28.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_28_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_29 : List Block :=
  [(9310, [0,1001367,431,1008111,1002671,7559,1003911,1010651,1001601,1010651,641,1010651,1001181,3,1005821,1005521,4229,5,4931])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_29_ok :
    blocks7_29.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_29_transition :
    StageTransition 255255 19 survivors7 (blocks7_29.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_29_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_30 : List Block :=
  [(11620, [4799,5,1013171,1015271,1015271,1012653,1000991,11,1003911,2000181,1004561,1301,1000271,179,1015271,431,3,1005821,1005521])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_30_ok :
    blocks7_30.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_30_transition :
    StageTransition 255255 19 survivors7 (blocks7_30.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_30_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_31 : List Block :=
  [(47530, [16631,5,2969,1002441,3581,1010861,1000131,1002671,2032611,1010651,1005003,1001601,1028081,1009371,1000151,36341,3,1013591,1016931])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_31_ok :
    blocks7_31.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_31_transition :
    StageTransition 255255 19 survivors7 (blocks7_31.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_31_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_32 : List Block :=
  [(5950, [3,1000971,1005521,1012451,5,1009391,1002441,1006991,1012451,1000131,1002671,1012451,1012451,1004561,1012451,1012451,1009371,1000151,5651])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_32_ok :
    blocks7_32.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_32_transition :
    StageTransition 255255 19 survivors7 (blocks7_32.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_32_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_33 : List Block :=
  [(8260, [0,1000151,1009811,3,1001621,1017491,1008741,5,1001321,1002441,1019157,1019157,1000131,1002671,1006571,4091,2006781,2004261,1019157])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_33_ok :
    blocks7_33.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_33_transition :
    StageTransition 255255 19 survivors7 (blocks7_33.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_33_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_34 : List Block :=
  [(12880, [1002671,1000647,1003911,1000571,1000271,1019381,1007481,1000151,1019381,3,1004211,1003511,1019381,5,1009391,1002441,1005101,10007,1000131])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_34_ok :
    blocks7_34.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_34_transition :
    StageTransition 255255 19 survivors7 (blocks7_34.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_34_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_35 : List Block :=
  [(18760, [11939,1003911,1004561,1002371,1000271,1004051,1000061,179,3,1001621,1003631,1009391,5,1013171,1015271,1009181,1006991,1000131,1003541])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_35_ok :
    blocks7_35.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_35_transition :
    StageTransition 255255 19 survivors7 (blocks7_35.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_35_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_36 : List Block :=
  [(15400, [1001321,3167,1006991,1016741,1002791,1012101,1000571,11,1002371,1016741,1000271,1000061,1004051,1009811,3,1004211,1002011,1016741,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_36_ok :
    blocks7_36.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_36_transition :
    StageTransition 255255 19 survivors7 (blocks7_36.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_36_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_37 : List Block :=
  [(6160, [0,1001181,3,1009811,1003631,1005521,5,1001321,431,1006991,1009811,1009811,1000131,1000571,1002671,1002371,1008831,1009811,1000061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_37_ok :
    blocks7_37.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_37_transition :
    StageTransition 255255 19 survivors7 (blocks7_37.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_37_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_38 : List Block :=
  [(8680, [0,1000571,1000271,1007481,1014621,1005381,1011821,3,1000971,1014621,11,5,1001013,1002441,1006991,1014621,1002131,1008111,1012541])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_38_ok :
    blocks7_38.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_38_transition :
    StageTransition 255255 19 survivors7 (blocks7_38.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_38_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_39 : List Block :=
  [(19180, [1005101,6947,10301,1002791,1006571,1005801,1025121,599,2004261,1009371,1004051,8861,3,1001621,1017491,1008741,5,1001321,1022391])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_39_ok :
    blocks7_39.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_39_transition :
    StageTransition 255255 19 survivors7 (blocks7_39.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_39_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_40 : List Block :=
  [(7630, [809,5,1009181,12611,1000991,5879,4967,1002791,1001901,1008461,1000571,1008731,1001601,1000061,1009371,3461,3,1003631,3251])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_40_ok :
    blocks7_40.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_40_transition :
    StageTransition 255255 19 survivors7 (blocks7_40.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_40_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_41 : List Block :=
  [(27370, [1001321,1005101,1000991,1026171,1002791,1002671,1006571,1007901,1012451,1006361,1024091,1005381,1004051,1009811,3,1001621,1000971,1007411,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_41_ok :
    blocks7_41.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_41_transition :
    StageTransition 255255 19 survivors7 (blocks7_41.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_41_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_42 : List Block :=
  [(12460, [5639,227,3581,1000061,1005821,3,1015601,1000971,1005521,5,1009181,2141,1002341,1019,1016741,1002791,1004561,1008461,1006361])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_42_ok :
    blocks7_42.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_42_transition :
    StageTransition 255255 19 survivors7 (blocks7_42.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_42_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_43 : List Block :=
  [(15100, [0,1000251,41,3,1008461,1721,1000271,5,2000181,9281,1000061,25307,1006971,1427,881,1003911,2129,1021061,1002351])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_43_ok :
    blocks7_43.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_43_transition :
    StageTransition 255255 19 survivors7 (blocks7_43.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_43_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_44 : List Block :=
  [(5860, [0,881,1004871,1011311,1011801,1011801,461,1049,1000131,41,3,2339,1011801,1000271,5,1009491,9281,1000061,1481])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_44_ok :
    blocks7_44.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_44_transition :
    StageTransition 255255 19 survivors7 (blocks7_44.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_44_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_45 : List Block :=
  [(16570, [1006361,1721,5,1004051,1026641,1001861,1001741,1001181,1003541,1005431,1007901,1001231,1026641,461,1049,1005381,1003181,3,3821])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_45_ok :
    blocks7_45.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_45_transition :
    StageTransition 255255 19 survivors7 (blocks7_45.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_45_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_46 : List Block :=
  [(9850, [1091,1001741,881,1014741,1015791,6551,1004451,1049,2141,41,3,1931,281,1002281,5,1000271,1003301,1004051,1005471])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_46_ok :
    blocks7_46.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_46_transition :
    StageTransition 255255 19 survivors7 (blocks7_46.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_46_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_47 : List Block :=
  [(11320, [0,1021391,1002351,1021391,19991,3,2000691,1021391,1005711,5,2004261,1018121,18059,1001861,1091,1000131,1003541,1005521,1012641])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_47_ok :
    blocks7_47.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_47_transition :
    StageTransition 255255 19 survivors7 (blocks7_47.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_47_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_48 : List Block :=
  [(19510, [1005431,1001231,1004451,1006991,1002351,2141,14561,3,1004591,1002371,419,5,1000061,1018121,1001861,2009931,1015601,881,6761])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_48_ok :
    blocks7_48.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_48_transition :
    StageTransition 255255 19 survivors7 (blocks7_48.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_48_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_49 : List Block :=
  [(5650, [0,2267,1001231,1003691,1006991,1002351,1000251,1006991,3,1006991,1002371,2129,5,1000061,1006991,1481,569,1005081,1006971])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_49_ok :
    blocks7_49.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_49_transition :
    StageTransition 255255 19 survivors7 (blocks7_49.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_49_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_50 : List Block :=
  [(7960, [0,17,1003541,6761,1001321,6299,1004451,1006991,1000251,2141,6131,3,1931,2000811,1006271,5,1000061,13901,1001861])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_50_ok :
    blocks7_50.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_50_transition :
    StageTransition 255255 19 survivors7 (blocks7_50.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_50_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_51 : List Block :=
  [(11530, [1001321,6551,1017471,10331,1009001,8231,6131,3,3821,1721,13691,5,2000181,431,1301,1091,1003631,8861,1005431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_51_ok :
    blocks7_51.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_51_transition :
    StageTransition 255255 19 survivors7 (blocks7_51.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_51_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_52 : List Block :=
  [(100, [0,1123661,1005851,1005081,3,1003541,1061291,2026701,5,1044351,1088801,1110641,209621,1026641,1124291,1042391,1064231,1004561,1008161])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_52_ok :
    blocks7_52.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_52_transition :
    StageTransition 255255 19 survivors7 (blocks7_52.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_52_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_53 : List Block :=
  [(30130, [1008161,1001861,1005861,1005851,1003181,3,1003541,11549,1055201,5,1003691,1031231,1069691,1019031,1026641,1044491,1016741,42899,1069691])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_53_ok :
    blocks7_53.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_53_transition :
    StageTransition 255255 19 survivors7 (blocks7_53.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_53_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_54 : List Block :=
  [(20890, [0,1000601,1022441,1049741,1033931,7307,1049741,2081,26861,5879,1003761,1021991,3,1003541,42461,1011311,5,1049741,1049741])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_54_ok :
    blocks7_54.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_54_transition :
    StageTransition 255255 19 survivors7 (blocks7_54.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_54_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_55 : List Block :=
  [(25510, [1003541,1016921,1011311,5,1054361,1022871,1054361,6701,1026641,1000601,1018451,1054361,1002281,1008161,1044351,14321,1005851,2015091,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_55_ok :
    blocks7_55.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_55_transition :
    StageTransition 255255 19 survivors7 (blocks7_55.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_55_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_56 : List Block :=
  [(41680, [0,3,1003541,1036871,1014731,5,4127,6701,1000251,1059611,4049,1048481,1002281,1020341,1059611,1008161,461,1023911,1005851])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_56_ok :
    blocks7_56.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_56_transition :
    StageTransition 255255 19 survivors7 (blocks7_56.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_56_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_57 : List Block :=
  [(121480, [8861,3,10709,1005431,1027271,5,1031,2002521,1038231,2000181,1015791,37361,1004391,1022721,1019861,1008161,1065701,2007321,1005641])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_57_ok :
    blocks7_57.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_57_transition :
    StageTransition 255255 19 survivors7 (blocks7_57.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_57_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_58 : List Block :=
  [(19840, [0,1011251,3,5231,15329,2018661,5,1031,2084181,41201,2711,1997,1000031,1002281,2001051,1062131,6869,1005851,1015461])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_58_ok :
    blocks7_58.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_58_transition :
    StageTransition 255255 19 survivors7 (blocks7_58.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_58_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_59 : List Block :=
  [(22150, [15329,1001861,1033581,1006421,1044501,3,1095101,6761,1016421,5,5021,11831,1002341,1004591,2003361,13691,12161,5231,1090911])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_59_ok :
    blocks7_59.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_59_transition :
    StageTransition 255255 19 survivors7 (blocks7_59.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_59_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_60 : List Block :=
  [(82210, [43577,2141961,2141961,1001861,2007321,1007541,77261,3,1076481,58151,21191,5,821,2002731,19697,1004591,1015791,13691,1070111])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_60_ok :
    blocks7_60.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_60_transition :
    StageTransition 255255 19 survivors7 (blocks7_60.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_60_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_61 : List Block :=
  [(112240, [1070111,43577,1036671,1003691,1001861,1012491,2711,26879,3,2004201,6551,1010831,5,60101,2012781,1024091,1004591,1026431,13691])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_61_ok :
    blocks7_61.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_61_transition :
    StageTransition 255255 19 survivors7 (blocks7_61.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_61_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_62 : List Block :=
  [(8290, [0,347,1046811,33809,1069691,5651,3,14009,7331,52541,5,1009391,1005861,53279,1016561,1015791,1001741,5417,1003911])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_62_ok :
    blocks7_62.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_62_transition :
    StageTransition 255255 19 survivors7 (blocks7_62.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_62_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_63 : List Block :=
  [(10600, [0,1002011,1721,1008641,6089,2009421,5651,54581,1004871,3,1931,281,1031,5,23669,2001021,1004051,2000181,1997])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_63_ok :
    blocks7_63.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_63_transition :
    StageTransition 255255 19 survivors7 (blocks7_63.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_63_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_64 : List Block :=
  [(160750, [1031,2141,21017,1016561,1997,1020341,1042181,1721,2069481,6089,2009421,5651,14591,97169,3,1931,1001231,1019157,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_64_ok :
    blocks7_64.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_64_transition :
    StageTransition 255255 19 survivors7 (blocks7_64.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_64_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_65 : List Block :=
  [(12910, [6089,1000677,1016561,1000601,1006271,10271,1002281,1301,11699,2001471,4241,2591,3,1016561,1016561,1721,5,10037,12611])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_65_ok :
    blocks7_65.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_65_transition :
    StageTransition 255255 19 survivors7 (blocks7_65.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_65_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_66 : List Block :=
  [(42940, [12041,1030707,14591,1015791,1000601,1006271,37991,1074311,12251,64301,2007321,4241,1003541,3,1063391,1069061,1721,5,1031])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_66_ok :
    blocks7_66.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_66_transition :
    StageTransition 255255 19 survivors7 (blocks7_66.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_66_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_67 : List Block :=
  [(310, [0,145511,1001861,1075571,1133321,1234961,3,1011311,2081031,1027061,5,316031,133811,1050581,1000601,1018451,1021101,1006271,11])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_67_ok :
    blocks7_67.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_67_transition :
    StageTransition 255255 19 survivors7 (blocks7_67.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_67_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_68 : List Block :=
  [(46510, [7877,1006271,1949,87629,2000181,11969,1057731,31121,1005081,3,2039451,19889,21737,5,1115061,2002731,1110641,1115061,1022441])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_68_ok :
    blocks7_68.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_68_transition :
    StageTransition 255255 19 survivors7 (blocks7_68.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_68_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_69 : List Block :=
  [(242860, [2009421,21737,5,40151,2002731,1050581,11969,1022441,1060773,1006271,18041,1042181,2000181,1069691,1005081,31121,54011,3,29129])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_69_ok :
    blocks7_69.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_69_transition :
    StageTransition 255255 19 survivors7 (blocks7_69.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_69_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_70 : List Block :=
  [(7240, [5,1051481,2002731,15731,1000601,1022441,24179,1006271,17657,1107693,2000181,20747,1075571,1005851,1027691,3,1019501,51767,1011311])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_70_ok :
    blocks7_70.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_70_transition :
    StageTransition 255255 19 survivors7 (blocks7_70.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_70_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_71 : List Block :=
  [(9550, [2729,1607,20981,5,1019081,1006911,20771,15269,3821,1017183,881,2000181,1007121,1008161,22619,1091,1005641,1027481,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_71_ok :
    blocks7_71.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_71_transition :
    StageTransition 255255 19 survivors7 (blocks7_71.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_71_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_72 : List Block :=
  [(39580, [3,1011311,1005431,1024971,5,1019081,2027,20771,1000601,1018451,1949,881,2000181,1070951,1008161,31121,1091,1005641,1027481])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_72_ok :
    blocks7_72.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_72_transition :
    StageTransition 255255 19 survivors7 (blocks7_72.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_72_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_73 : List Block :=
  [(11860, [0,3917,3,1009901,7349,1009221,5,1000251,6131,2000421,15269,2018661,1001741,419,49391,1002281,1871,33287,3257])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_73_ok :
    blocks7_73.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_73_transition :
    StageTransition 255255 19 survivors7 (blocks7_73.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_73_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_74 : List Block :=
  [(15430, [0,7487,5,821,1019081,13679,1000601,41,1016561,419,6761,1019081,1005861,1019081,1019081,4241,5441,3,6827])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_74_ok :
    blocks7_74.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_74_transition :
    StageTransition 255255 19 survivors7 (blocks7_74.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_74_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_75 : List Block :=
  [(20050, [4517,1007817,1005851,5441,3,1021391,2009421,1019081,5,1021391,1021391,1021391,1000601,1021391,1016561,8861,1010061,1002281,19751])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_75_ok :
    blocks7_75.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_75_transition :
    StageTransition 255255 19 survivors7 (blocks7_75.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_75_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_76 : List Block :=
  [(6190, [0,1037561,2015451,11171,10457,3,3527,1013411,461,5,1015077,1016981,1003761,1000601,2006481,13691,1002281,1010651,1006271])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_76_ok :
    blocks7_76.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_76_transition :
    StageTransition 255255 19 survivors7 (blocks7_76.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_76_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_77 : List Block :=
  [(8500, [0,1000557,1026431,1003691,1001861,1005861,1026431,1019501,3,1026431,17387,1019081,5,13001,1026431,41,1000601,1026431,1016561])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_77_ok :
    blocks7_77.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_77_transition :
    StageTransition 255255 19 survivors7 (blocks7_77.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_77_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_78 : List Block :=
  [(23515, [8861,64577,12161,5,60101,2005011,41,1000601,1018451,1016561,3251,1091951,43577,6551,1001861,2007321,1037561,37571,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_78_ok :
    blocks7_78.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_78_transition :
    StageTransition 255255 19 survivors7 (blocks7_78.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_78_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_79 : List Block :=
  [(128620, [41,1000601,1026431,2006301,1015791,1091951,64577,2000691,1001861,2007321,1037561,19697,3,1035251,58151,1019081,5,821,2002731])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_79_ok :
    blocks7_79.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_79_transition :
    StageTransition 255255 19 survivors7 (blocks7_79.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_79_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_80 : List Block :=
  [(10810, [1000601,1042181,1931,1015791,6299,1042181,2000181,1042181,1005081,1037561,2141,3,1035251,1042181,1019081,5,821,1015271,25307])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_80_ok :
    blocks7_80.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_80_transition :
    StageTransition 255255 19 survivors7 (blocks7_80.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_80_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_81 : List Block :=
  [(15640, [3,1003407,6761,1031,5,13001,2005011,1000251,1016981,2004201,1000601,1006271,1005521,1016981,1016981,1004451,5651,1016981,2000421])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_81_ok :
    blocks7_81.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_81_transition :
    StageTransition 255255 19 survivors7 (blocks7_81.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_81_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_82 : List Block :=
  [(17950, [0,10007,2013441,3,1011311,1021391,2007321,5,1019081,1025583,821,107,1427,1000601,36791,6761,1004561,1031,2002731])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_82_ok :
    blocks7_82.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_82_transition :
    StageTransition 255255 19 survivors7 (blocks7_82.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_82_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_83 : List Block :=
  [(6400, [0,1002281,1013723,1004441,1019441,1003761,1451,3,5441,18521,15287,5,1019081,1013043,2006691,13901,1319,1000601,8861])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_83_ok :
    blocks7_83.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_83_transition :
    StageTransition 255255 19 survivors7 (blocks7_83.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_83_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_84 : List Block :=
  [(114970, [5,1019081,2044701,1002131,2141,1427,1000601,2001627,1008161,1042181,9281,1001861,821,1029581,1044501,3,11117,2000811,13691])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_84_ok :
    blocks7_84.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_84_transition :
    StageTransition 255255 19 survivors7 (blocks7_84.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_84_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_85 : List Block :=
  [(19210, [5,1006977,10331,1014401,1032251,1050581,22697,3821,18251,1050581,2081,32717,2687,1001861,2000421,3,1005821,1013411,18911])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_85_ok :
    blocks7_85.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_85_transition :
    StageTransition 255255 19 survivors7 (blocks7_85.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_85_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_86 : List Block :=
  [(5350, [0,5,1009001,1000541,1049,2711,2687,1009001,1004391,1009001,1009001,1009001,1009001,1009001,1001861,1001181,3,1009001,1000971])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_86_ok :
    blocks7_86.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_86_transition :
    StageTransition 255255 19 survivors7 (blocks7_86.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_86_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_87 : List Block :=
  [(9970, [0,1001861,1091,3,1011311,7331,5021,5,4241,1011311,1301,1000601,1007541,1011311,1011311,1005801,1011311,1011311,1011311])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_87_ok :
    blocks7_87.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_87_transition :
    StageTransition 255255 19 survivors7 (blocks7_87.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_87_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_88 : List Block :=
  [(20470, [0,2000181,1006271,1005861,1045751,1023911,1005641,1005081,3,1057781,1005431,1027271,5,1009371,1016981,9281,1016561,2006481,1016091])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_88_ok :
    blocks7_88.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_88_transition :
    StageTransition 255255 19 survivors7 (blocks7_88.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_88_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_89 : List Block :=
  [(8920, [0,1000331,41,1006961,1002281,1013591,1048481,1035521,1014891,1023911,1000251,1019501,3,32801,1005431,461,5,1048481,1009001])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_89_ok :
    blocks7_89.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_89_transition :
    StageTransition 255255 19 survivors7 (blocks7_89.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_89_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_90 : List Block :=
  [(11230, [5,28181,1002351,1006421,1004591,1012263,1000601,1018451,5501,1070111,1020117,1001861,1023911,1000131,1019501,3,13901,2000811,1011311])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_90_ok :
    blocks7_90.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_90_transition :
    StageTransition 255255 19 survivors7 (blocks7_90.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_90_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_91 : List Block :=
  [(13540, [0,1004951,2006691,5,9239,1016981,17027,1931,1026431,1042391,1004871,1020341,1042181,1002441,2013831,1002351,1000151,1019501,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_91_ok :
    blocks7_91.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_91_transition :
    StageTransition 255255 19 survivors7 (blocks7_91.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_91_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_92 : List Block :=
  [(17110, [0,1008521,8231,1004591,1018451,3527,1002281,1721,1018451,1018451,1018451,6791,1006991,1018451,3,1018451,1007121,191,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_92_ok :
    blocks7_92.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_92_transition :
    StageTransition 255255 19 survivors7 (blocks7_92.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_92_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_93 : List Block :=
  [(5560, [0,1003911,2001051,5,1049,1009001,16691,1004591,2006691,17681,1002281,7211,1045121,1010061,1005851,1027691,8231,2687,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_93_ok :
    blocks7_93.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_93_transition :
    StageTransition 255255 19 survivors7 (blocks7_93.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_93_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_94 : List Block :=
  [(7870, [1049,29021,3,1003061,1001231,5231,5,1075991,2141,19991,2000811,1018451,5441,1002281,1008161,15581,1001321,20639,10331])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_94_ok :
    blocks7_94.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_94_transition :
    StageTransition 255255 19 survivors7 (blocks7_94.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_94_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_95 : List Block :=
  [(67930, [0,1015271,23369,6131,3,16361,1001231,2006691,5,2127681,1006911,78137,1004591,1015791,5417,1002281,26711,15581,2004261])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_95_ok :
    blocks7_95.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_95_transition :
    StageTransition 255255 19 survivors7 (blocks7_95.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_95_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_96 : List Block :=
  [(44830, [6197,1004591,269,17681,191,1008161,1048481,1009851,1005851,20771,8231,2687,3,1027271,1013411,2001051,5,1027061,1009001])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_96_ok :
    blocks7_96.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_96_transition :
    StageTransition 255255 19 survivors7 (blocks7_96.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_96_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_97 : List Block :=
  [(18370, [1008161,1009781,1009491,1003761,22637,4787,1003541,3,1012641,1001231,1011311,5,1049741,1016981,2018661,1035111,1011821,1000601,1006271])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_97_ok :
    blocks7_97.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_97_transition :
    StageTransition 255255 19 survivors7 (blocks7_97.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_97_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_98 : List Block :=
  [(32, [17,197,1000373,1001123,1000733,347,1001283,137,1001453,1001063,107,857,1001033,11,827,1000433,1000271,227,1001543])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_98_ok :
    blocks7_98.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_98_transition :
    StageTransition 255255 19 survivors7 (blocks7_98.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_98_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_99 : List Block :=
  [(8, [0,10457,1000373,25409,3359,9239,11699,1049,2141,3119,2729,17387,809,419,2309,1002333,6089,11969,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_99_ok :
    blocks7_99.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_99_transition :
    StageTransition 255255 19 survivors7 (blocks7_99.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_99_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_100 : List Block :=
  [(5048, [1451,2729,1427,239,419,2309,1004993,1000233,6299,3,1931,1006211,5849,6299,3359,1002851,1003691,1049,2141])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_100_ok :
    blocks7_100.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_100_transition :
    StageTransition 255255 19 survivors7 (blocks7_100.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_100_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_101 : List Block :=
  [(6308, [2711,1000541,3,59,6089,1003313,6089,1001493,1002333,1000233,1049,6089,6089,2729,3821,2789,419,461,6089])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_101_ok :
    blocks7_101.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_101_transition :
    StageTransition 255255 19 survivors7 (blocks7_101.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_101_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_102 : List Block :=
  [(5468, [1871,7559,1049,659,7559,1002383,5417,1000653,419,2309,7559,6089,1000541,3,1004013,11,1000373,1002011,3359])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_102_ok :
    blocks7_102.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_102_transition :
    StageTransition 255255 19 survivors7 (blocks7_102.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_102_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_103 : List Block :=
  [(6248, [0,1001117,1005563,1871,1619,3167,197,1001433,7589,1000173,2969,1005003,1001321,659,569,3,2339,1451,149])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_103_ok :
    blocks7_103.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_103_transition :
    StageTransition 255255 19 survivors7 (blocks7_103.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_103_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_104 : List Block :=
  [(5618, [0,1931,1997,809,6869,4271,1005563,4649,569,3,2339,5441,149,29,2129,6869,4517,821,2711])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_104_ok :
    blocks7_104.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_104_transition :
    StageTransition 255255 19 survivors7 (blocks7_104.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_104_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_105 : List Block :=
  [(8678, [0,569,269,8291,59,101,1001987,1002281,9929,5519,1619,3,9929,311,1427,9929,2129,1487,6569])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_105_ok :
    blocks7_105.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_105_transition :
    StageTransition 255255 19 survivors7 (blocks7_105.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_105_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_106 : List Block :=
  [(98, [0,77489,5849,63599,9629,3539,31079,26699,3,33329,36929,10889,50969,1000073,7211,1510583,116099,569,179])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_106_ok :
    blocks7_106.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_106_transition :
    StageTransition 255255 19 survivors7 (blocks7_106.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_106_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_107 : List Block :=
  [(30128, [0,116099,1011953,5849,1000733,9629,3539,86369,13997,3,84059,3389,4001,1001033,1059077,16649,58367,5519,569])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_107_ok :
    blocks7_107.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_107_transition :
    StageTransition 255255 19 survivors7 (blocks7_107.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_107_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_108 : List Block :=
  [(135233, [3539,23669,87119,3,101501,1001033,11,167021,1048157,19181,1050593,18059,569,56039,1975643,58451,5849,57329,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_108_ok :
    blocks7_108.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_108_transition :
    StageTransition 255255 19 survivors7 (blocks7_108.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_108_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_109 : List Block :=
  [(18578, [0,57527,65447,6269,2549,65447,7949,239,35897,65447,3539,33149,19379,3,22859,5099,7127,809,3359])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_109_ok :
    blocks7_109.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_109_transition :
    StageTransition 255255 19 survivors7 (blocks7_109.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_109_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_110 : List Block :=
  [(78638, [809,12251,6089,59441,68879,6269,179,10067,30269,239,1005683,21599,3539,1037363,71387,3,22859,8999,10889])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_110_ok :
    blocks7_110.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_110_transition :
    StageTransition 255255 19 survivors7 (blocks7_110.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_110_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_111 : List Block :=
  [(83258, [5519,569,3,2549,11,4001,1607,12251,34589,9461,179,19379,84059,13829,11939,5639,27479,827,3539])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_111_ok :
    blocks7_111.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_111_transition :
    StageTransition 255255 19 survivors7 (blocks7_111.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_111_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_112 : List Block :=
  [(9338, [5741,3,10889,56207,30839,9719,56207,5,56207,5519,56207,16139,10139,7949,2087,347,2789,3539,9419])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_112_ok :
    blocks7_112.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_112_transition :
    StageTransition 255255 19 survivors7 (blocks7_112.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_112_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_113 : List Block :=
  [(25508, [3539,84389,27059,3,8819,809,27941,239,51719,599,58439,16139,84389,7949,1025183,43649,3359,32909,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_113_ok :
    blocks7_113.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_113_transition :
    StageTransition 255255 19 survivors7 (blocks7_113.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_113_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_114 : List Block :=
  [(41678, [2381,9629,3539,22481,110921,3,46439,2591,2087,239,64919,5,5657,1012583,62129,8819,65927,23909,5849])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_114_ok :
    blocks7_114.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_114_transition :
    StageTransition 255255 19 survivors7 (blocks7_114.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_114_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_115 : List Block :=
  [(71708, [5849,36467,49547,3539,22481,40037,3,7127,23039,30269,599,78509,5,1006703,59441,58229,60257,111269,14561])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_115_ok :
    blocks7_115.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_115_transition :
    StageTransition 255255 19 survivors7 (blocks7_115.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_115_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_116 : List Block :=
  [(43988, [0,11939,5849,1012541,1001621,3539,5519,10007,3,2549,1949,11,4799,1002713,31721,1006703,21839,19379,1037657])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_116_ok :
    blocks7_116.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_116_transition :
    StageTransition 255255 19 survivors7 (blocks7_116.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_116_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_117 : List Block :=
  [(104048, [60761,7949,1025183,43649,5849,1042181,1001621,3539,70979,1004987,3,2339,809,8969,96797,1002713,599,1006703,28547])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_117_ok :
    blocks7_117.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_117_transition :
    StageTransition 255255 19 survivors7 (blocks7_117.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_117_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_118 : List Block :=
  [(17528, [13931,4649,3329,3,59,9431,19961,4799,1028591,6089,71,6791,74099,179,17207,4049,149,3539,2237])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_118_ok :
    blocks7_118.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_118_transition :
    StageTransition 255255 19 survivors7 (blocks7_118.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_118_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_119 : List Block :=
  [(232358, [2129,599,4271,16691,14249,1301,1015817,179,25799,4547,9629,20981,2237,4337,9419,2027,3,3251,22697])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_119_ok :
    blocks7_119.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_119_transition :
    StageTransition 255255 19 survivors7 (blocks7_119.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_119_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_120 : List Block :=
  [(8288, [0,179,9629,4547,9629,191,2237,9629,9419,9629,3,8837,9629,4481,1001033,9629,7211,9629,1049])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_120_ok :
    blocks7_120.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_120_transition :
    StageTransition 255255 19 survivors7 (blocks7_120.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_120_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_121 : List Block :=
  [(308, [0,100517,5279,84347,4157,33749,69497,87119,4421,27059,3,857,15971,9767,599,1008641,1013723,6269,11351])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_121_ok :
    blocks7_121.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_121_transition :
    StageTransition 255255 19 survivors7 (blocks7_121.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_121_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_122 : List Block :=
  [(135443, [2969,1038671,87119,4421,10529,3,857,15971,38609,1140773,2022963,7457,6269,11351,1119557,3389,9041,4091,10427])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_122_ok :
    blocks7_122.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_122_transition :
    StageTransition 255255 19 survivors7 (blocks7_122.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_122_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_123 : List Block :=
  [(7238, [3,2111,2729,5279,599,4157,1008641,6269,10889,9437,179,1007717,857,5849,5477,10889,3329,4421,10889])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_123_ok :
    blocks7_123.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_123_transition :
    StageTransition 255255 19 survivors7 (blocks7_123.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_123_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_124 : List Block :=
  [(37268, [27059,3,2111,2729,7877,599,38609,7457,6269,11351,2003709,3389,9041,857,5849,2969,19889,3329,431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_124_ok :
    blocks7_124.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_124_transition :
    StageTransition 255255 19 survivors7 (blocks7_124.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_124_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_125 : List Block :=
  [(9548, [0,659,10889,3,2111,1451,10889,10889,10889,10889,6269,179,3167,5741,9041,857,2999,9239,2309])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_125_ok :
    blocks7_125.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_125_transition :
    StageTransition 255255 19 survivors7 (blocks7_125.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_125_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_126 : List Block :=
  [(32858, [7127,809,1000733,20549,3467,21317,6269,7589,78539,7949,9041,1033403,9629,3767,1025603,19379,3,27059,11])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_126_ok :
    blocks7_126.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_126_transition :
    StageTransition 255255 19 survivors7 (blocks7_126.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_126_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_127 : List Block :=
  [(5138, [0,11,6689,25409,25409,5519,1015913,7457,6269,1319,25409,1005683,10067,1005113,9419,1619,1229,10529,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_127_ok :
    blocks7_127.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_127_transition :
    StageTransition 255255 19 survivors7 (blocks7_127.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_127_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_128 : List Block :=
  [(9758, [0,5639,27479,17189,3119,3,27059,11,10889,1011953,27689,10859,27689,1009733,6269,179,5849,27689,3929])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_128_ok :
    blocks7_128.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_128_transition :
    StageTransition 255255 19 survivors7 (blocks7_128.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_128_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_129 : List Block :=
  [(14378, [0,6269,179,34649,1018223,1289,1000073,5477,34649,17489,26699,3,4259,11,2111,4799,1027793,5,1000271])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_129_ok :
    blocks7_129.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_129_transition :
    StageTransition 255255 19 survivors7 (blocks7_129.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_129_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_130 : List Block :=
  [(44408, [1003691,16139,6269,73361,34649,23909,1289,10427,6569,2969,1010853,431,3,1015313,11,2111,4799,1027793,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_130_ok :
    blocks7_130.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_130_transition :
    StageTransition 255255 19 survivors7 (blocks7_130.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_130_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_131 : List Block :=
  [(6398, [2801,2711,7949,149,5231,1003313,347,5,19751,8597,137,3,17,809,4637,4229,19751,599,71])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_131_ok :
    blocks7_131.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_131_transition :
    StageTransition 255255 19 survivors7 (blocks7_131.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_131_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_132 : List Block :=
  [(93128, [3917,3,1012823,1607,6689,599,1080803,1871,9461,67211,1303013,1018433,1007213,8537,4271,27479,32561,1002713,3851])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_132_ok :
    blocks7_132.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_132_transition :
    StageTransition 255255 19 survivors7 (blocks7_132.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_132_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_133 : List Block :=
  [(5348, [1001747,3,6689,1607,6689,2267,6689,6689,6689,6689,6689,6449,6689,6689,5639,6689,4271,6689,6689])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_133_ok :
    blocks7_133.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_133_transition :
    StageTransition 255255 19 survivors7 (blocks7_133.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_133_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_134 : List Block :=
  [(20468, [1481,179,4649,7949,2999,2591,1877,2129,4337,3329,2141,21017,3,3119,13217,7487,809,1026953,1006361])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_134_ok :
    blocks7_134.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_134_transition :
    StageTransition 255255 19 survivors7 (blocks7_134.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_134_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_135 : List Block :=
  [(6608, [0,1481,7949,4649,5441,3527,7949,5639,7949,2789,347,7949,227,3,3119,1151,59,809,281])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_135_ok :
    blocks7_135.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_135_transition :
    StageTransition 255255 19 survivors7 (blocks7_135.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_135_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_136 : List Block :=
  [(8918, [7487,29,15329,5,1481,821,11351,17,18047,5099,2657,1009397,9719,3329,1667,227,3,3119,2591])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_136_ok :
    blocks7_136.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_136_transition :
    StageTransition 255255 19 survivors7 (blocks7_136.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_136_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_137 : List Block :=
  [(60998, [0,2729,22859,599,6689,1010987,6569,16139,11717,7949,10067,4049,21599,1487,5,3557,431,4259,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_137_ok :
    blocks7_137.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_137_transition :
    StageTransition 255255 19 survivors7 (blocks7_137.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_137_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks7_138 : List Block :=
  [(5558, [4127,431,1049,3,18911,8999,1006961,7877,6689,7757,10331,1006037,6359,18911,5849,101,4481,1012043,5639])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_138_ok :
    blocks7_138.all (blockOK 255255 19 survivors7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks7_138_transition :
    StageTransition 255255 19 survivors7 (blocks7_138.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks7_138_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents7 : List ℕ :=
  ((((((((blocks7_0.map Prod.fst) ++ (blocks7_1.map Prod.fst)) ++ ((blocks7_2.map Prod.fst) ++ (blocks7_3.map Prod.fst))) ++ (((blocks7_4.map Prod.fst) ++ (blocks7_5.map Prod.fst)) ++ ((blocks7_6.map Prod.fst) ++ (blocks7_7.map Prod.fst)))) ++ ((((blocks7_8.map Prod.fst) ++ (blocks7_9.map Prod.fst)) ++ ((blocks7_10.map Prod.fst) ++ (blocks7_11.map Prod.fst))) ++ (((blocks7_12.map Prod.fst) ++ (blocks7_13.map Prod.fst)) ++ ((blocks7_14.map Prod.fst) ++ ((blocks7_15.map Prod.fst) ++ (blocks7_16.map Prod.fst)))))) ++ (((((blocks7_17.map Prod.fst) ++ (blocks7_18.map Prod.fst)) ++ ((blocks7_19.map Prod.fst) ++ (blocks7_20.map Prod.fst))) ++ (((blocks7_21.map Prod.fst) ++ (blocks7_22.map Prod.fst)) ++ ((blocks7_23.map Prod.fst) ++ (blocks7_24.map Prod.fst)))) ++ ((((blocks7_25.map Prod.fst) ++ (blocks7_26.map Prod.fst)) ++ ((blocks7_27.map Prod.fst) ++ (blocks7_28.map Prod.fst))) ++ (((blocks7_29.map Prod.fst) ++ (blocks7_30.map Prod.fst)) ++ ((blocks7_31.map Prod.fst) ++ ((blocks7_32.map Prod.fst) ++ (blocks7_33.map Prod.fst))))))) ++ ((((((blocks7_34.map Prod.fst) ++ (blocks7_35.map Prod.fst)) ++ ((blocks7_36.map Prod.fst) ++ (blocks7_37.map Prod.fst))) ++ (((blocks7_38.map Prod.fst) ++ (blocks7_39.map Prod.fst)) ++ ((blocks7_40.map Prod.fst) ++ (blocks7_41.map Prod.fst)))) ++ ((((blocks7_42.map Prod.fst) ++ (blocks7_43.map Prod.fst)) ++ ((blocks7_44.map Prod.fst) ++ (blocks7_45.map Prod.fst))) ++ (((blocks7_46.map Prod.fst) ++ (blocks7_47.map Prod.fst)) ++ ((blocks7_48.map Prod.fst) ++ ((blocks7_49.map Prod.fst) ++ (blocks7_50.map Prod.fst)))))) ++ (((((blocks7_51.map Prod.fst) ++ (blocks7_52.map Prod.fst)) ++ ((blocks7_53.map Prod.fst) ++ (blocks7_54.map Prod.fst))) ++ (((blocks7_55.map Prod.fst) ++ (blocks7_56.map Prod.fst)) ++ ((blocks7_57.map Prod.fst) ++ ((blocks7_58.map Prod.fst) ++ (blocks7_59.map Prod.fst))))) ++ ((((blocks7_60.map Prod.fst) ++ (blocks7_61.map Prod.fst)) ++ ((blocks7_62.map Prod.fst) ++ (blocks7_63.map Prod.fst))) ++ (((blocks7_64.map Prod.fst) ++ (blocks7_65.map Prod.fst)) ++ ((blocks7_66.map Prod.fst) ++ ((blocks7_67.map Prod.fst) ++ (blocks7_68.map Prod.fst)))))))) ++ (((((((blocks7_69.map Prod.fst) ++ (blocks7_70.map Prod.fst)) ++ ((blocks7_71.map Prod.fst) ++ (blocks7_72.map Prod.fst))) ++ (((blocks7_73.map Prod.fst) ++ (blocks7_74.map Prod.fst)) ++ ((blocks7_75.map Prod.fst) ++ (blocks7_76.map Prod.fst)))) ++ ((((blocks7_77.map Prod.fst) ++ (blocks7_78.map Prod.fst)) ++ ((blocks7_79.map Prod.fst) ++ (blocks7_80.map Prod.fst))) ++ (((blocks7_81.map Prod.fst) ++ (blocks7_82.map Prod.fst)) ++ ((blocks7_83.map Prod.fst) ++ ((blocks7_84.map Prod.fst) ++ (blocks7_85.map Prod.fst)))))) ++ (((((blocks7_86.map Prod.fst) ++ (blocks7_87.map Prod.fst)) ++ ((blocks7_88.map Prod.fst) ++ (blocks7_89.map Prod.fst))) ++ (((blocks7_90.map Prod.fst) ++ (blocks7_91.map Prod.fst)) ++ ((blocks7_92.map Prod.fst) ++ ((blocks7_93.map Prod.fst) ++ (blocks7_94.map Prod.fst))))) ++ ((((blocks7_95.map Prod.fst) ++ (blocks7_96.map Prod.fst)) ++ ((blocks7_97.map Prod.fst) ++ (blocks7_98.map Prod.fst))) ++ (((blocks7_99.map Prod.fst) ++ (blocks7_100.map Prod.fst)) ++ ((blocks7_101.map Prod.fst) ++ ((blocks7_102.map Prod.fst) ++ (blocks7_103.map Prod.fst))))))) ++ ((((((blocks7_104.map Prod.fst) ++ (blocks7_105.map Prod.fst)) ++ ((blocks7_106.map Prod.fst) ++ (blocks7_107.map Prod.fst))) ++ (((blocks7_108.map Prod.fst) ++ (blocks7_109.map Prod.fst)) ++ ((blocks7_110.map Prod.fst) ++ (blocks7_111.map Prod.fst)))) ++ ((((blocks7_112.map Prod.fst) ++ (blocks7_113.map Prod.fst)) ++ ((blocks7_114.map Prod.fst) ++ (blocks7_115.map Prod.fst))) ++ (((blocks7_116.map Prod.fst) ++ (blocks7_117.map Prod.fst)) ++ ((blocks7_118.map Prod.fst) ++ ((blocks7_119.map Prod.fst) ++ (blocks7_120.map Prod.fst)))))) ++ (((((blocks7_121.map Prod.fst) ++ (blocks7_122.map Prod.fst)) ++ ((blocks7_123.map Prod.fst) ++ (blocks7_124.map Prod.fst))) ++ (((blocks7_125.map Prod.fst) ++ (blocks7_126.map Prod.fst)) ++ ((blocks7_127.map Prod.fst) ++ ((blocks7_128.map Prod.fst) ++ (blocks7_129.map Prod.fst))))) ++ ((((blocks7_130.map Prod.fst) ++ (blocks7_131.map Prod.fst)) ++ ((blocks7_132.map Prod.fst) ++ (blocks7_133.map Prod.fst))) ++ (((blocks7_134.map Prod.fst) ++ (blocks7_135.map Prod.fst)) ++ ((blocks7_136.map Prod.fst) ++ ((blocks7_137.map Prod.fst) ++ (blocks7_138.map Prod.fst)))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents7_align : parents7 = survivors6 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents7_step :
    StageTransition 255255 19 survivors7 parents7 :=
  (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks7_0_transition blocks7_1_transition) (transitionAppend blocks7_2_transition blocks7_3_transition)) (transitionAppend (transitionAppend blocks7_4_transition blocks7_5_transition) (transitionAppend blocks7_6_transition blocks7_7_transition))) (transitionAppend (transitionAppend (transitionAppend blocks7_8_transition blocks7_9_transition) (transitionAppend blocks7_10_transition blocks7_11_transition)) (transitionAppend (transitionAppend blocks7_12_transition blocks7_13_transition) (transitionAppend blocks7_14_transition (transitionAppend blocks7_15_transition blocks7_16_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks7_17_transition blocks7_18_transition) (transitionAppend blocks7_19_transition blocks7_20_transition)) (transitionAppend (transitionAppend blocks7_21_transition blocks7_22_transition) (transitionAppend blocks7_23_transition blocks7_24_transition))) (transitionAppend (transitionAppend (transitionAppend blocks7_25_transition blocks7_26_transition) (transitionAppend blocks7_27_transition blocks7_28_transition)) (transitionAppend (transitionAppend blocks7_29_transition blocks7_30_transition) (transitionAppend blocks7_31_transition (transitionAppend blocks7_32_transition blocks7_33_transition)))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks7_34_transition blocks7_35_transition) (transitionAppend blocks7_36_transition blocks7_37_transition)) (transitionAppend (transitionAppend blocks7_38_transition blocks7_39_transition) (transitionAppend blocks7_40_transition blocks7_41_transition))) (transitionAppend (transitionAppend (transitionAppend blocks7_42_transition blocks7_43_transition) (transitionAppend blocks7_44_transition blocks7_45_transition)) (transitionAppend (transitionAppend blocks7_46_transition blocks7_47_transition) (transitionAppend blocks7_48_transition (transitionAppend blocks7_49_transition blocks7_50_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks7_51_transition blocks7_52_transition) (transitionAppend blocks7_53_transition blocks7_54_transition)) (transitionAppend (transitionAppend blocks7_55_transition blocks7_56_transition) (transitionAppend blocks7_57_transition (transitionAppend blocks7_58_transition blocks7_59_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks7_60_transition blocks7_61_transition) (transitionAppend blocks7_62_transition blocks7_63_transition)) (transitionAppend (transitionAppend blocks7_64_transition blocks7_65_transition) (transitionAppend blocks7_66_transition (transitionAppend blocks7_67_transition blocks7_68_transition))))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks7_69_transition blocks7_70_transition) (transitionAppend blocks7_71_transition blocks7_72_transition)) (transitionAppend (transitionAppend blocks7_73_transition blocks7_74_transition) (transitionAppend blocks7_75_transition blocks7_76_transition))) (transitionAppend (transitionAppend (transitionAppend blocks7_77_transition blocks7_78_transition) (transitionAppend blocks7_79_transition blocks7_80_transition)) (transitionAppend (transitionAppend blocks7_81_transition blocks7_82_transition) (transitionAppend blocks7_83_transition (transitionAppend blocks7_84_transition blocks7_85_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks7_86_transition blocks7_87_transition) (transitionAppend blocks7_88_transition blocks7_89_transition)) (transitionAppend (transitionAppend blocks7_90_transition blocks7_91_transition) (transitionAppend blocks7_92_transition (transitionAppend blocks7_93_transition blocks7_94_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks7_95_transition blocks7_96_transition) (transitionAppend blocks7_97_transition blocks7_98_transition)) (transitionAppend (transitionAppend blocks7_99_transition blocks7_100_transition) (transitionAppend blocks7_101_transition (transitionAppend blocks7_102_transition blocks7_103_transition)))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks7_104_transition blocks7_105_transition) (transitionAppend blocks7_106_transition blocks7_107_transition)) (transitionAppend (transitionAppend blocks7_108_transition blocks7_109_transition) (transitionAppend blocks7_110_transition blocks7_111_transition))) (transitionAppend (transitionAppend (transitionAppend blocks7_112_transition blocks7_113_transition) (transitionAppend blocks7_114_transition blocks7_115_transition)) (transitionAppend (transitionAppend blocks7_116_transition blocks7_117_transition) (transitionAppend blocks7_118_transition (transitionAppend blocks7_119_transition blocks7_120_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks7_121_transition blocks7_122_transition) (transitionAppend blocks7_123_transition blocks7_124_transition)) (transitionAppend (transitionAppend blocks7_125_transition blocks7_126_transition) (transitionAppend blocks7_127_transition (transitionAppend blocks7_128_transition blocks7_129_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks7_130_transition blocks7_131_transition) (transitionAppend blocks7_132_transition blocks7_133_transition)) (transitionAppend (transitionAppend blocks7_134_transition blocks7_135_transition) (transitionAppend blocks7_136_transition (transitionAppend blocks7_137_transition blocks7_138_transition))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors8 : List ℕ := [6160,5650,100,8290,310,11860,8500,17950,6400,5350,9970,5560,8,6248,98,8288,308]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_0 : List Block :=
  [(2771374, [599,3539,269,5279,1319,809,2006949,2549,3,11,1019,4649,827,179,1049,1229,29,2969,2015139,569,59,239,419])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_0_ok :
    blocks8_0.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_0_transition :
    StageTransition 4849845 23 survivors8 (blocks8_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_1 : List Block :=
  [(34, [11,2549,3,149,1019,1061,827,179,1049,1091,29,2969,1011981,569,59,239,419,461,3539,269,1277,1319,809])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_1_ok :
    blocks8_1.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_1_transition :
    StageTransition 4849845 23 survivors8 (blocks8_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_2 : List Block :=
  [(2238424, [1019,4649,5519,179,1049,1229,29,2969,1624977,569,59,239,419,461,3539,269,1277,1319,809,1323243,2549,3,149])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_2_ok :
    blocks8_2.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_2_transition :
    StageTransition 4849845 23 survivors8 (blocks8_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_3 : List Block :=
  [(614074, [239,419,599,1000251,269,5279,1319,809,11,2549,3,149,1019,4649,5519,179,1049,1229,29,2969,1500363,569,59])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_3_ok :
    blocks8_3.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_3_transition :
    StageTransition 4849845 23 survivors8 (blocks8_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_4 : List Block :=
  [(5080, [4091,5,1006421,3251,1000131,1006421,101,1004651,1002441,1002207,3,311,1006421,1006421,1006421,1002411,1006421,197,1004441,1001291,1004391,1000271,1006421])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_4_ok :
    blocks8_4.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_4_transition :
    StageTransition 4849845 23 survivors8 (blocks8_4.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_4_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_5 : List Block :=
  [(14320, [1013331,1451,857,3257,5441,1003181,1001291,101,2087,11777,1000331,5,1004441,1000941,3167,2004201,2000241,1006421,1151,227,3,1007451,1002011])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_5_ok :
    blocks8_5.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_5_transition :
    StageTransition 4849845 23 survivors8 (blocks8_5.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_5_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_6 : List Block :=
  [(6340, [1004651,3461,1002131,3,2002521,1007451,1001361,1091,1007451,431,1000941,1007451,1003061,2004231,1002341,3671,1000331,5,311,1002551,269,1007451,101])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_6_ok :
    blocks8_6.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_6_transition :
    StageTransition 4849845 23 survivors8 (blocks8_6.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_6_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_7 : List Block :=
  [(8020, [5,1000353,1012911,6779,1003511,1002411,2001801,11777,2001471,3,149,3251,6569,1010651,2001171,1014731,1002011,1014731,2008101,101,1949,1151,3851])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_7_ok :
    blocks8_7.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_7_transition :
    StageTransition 4849845 23 survivors8 (blocks8_7.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_7_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_8 : List Block :=
  [(15280, [1607,269,14321,2000241,10331,1021221,1003511,3,1008731,1003181,1001291,1018211,1000571,1000061,4127,431,2141,1006311,1000151,1011491,4091,5,1003761])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_8_ok :
    blocks8_8.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_8_transition :
    StageTransition 4849845 23 survivors8 (blocks8_8.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_8_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_9 : List Block :=
  [(6250, [1004561,3371,4001,4421,1301,641,5,1005821,1871,431,1000151,1481,4799,1000977,1005471,3,2000241,1091,1009901,1009901,179,1949,11])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_9_ok :
    blocks8_9.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_9_transition :
    StageTransition 4849845 23 survivors8 (blocks8_9.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_9_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_10 : List Block :=
  [(7510, [1005821,3539,1003301,6269,2003001,1001901,1000571,6299,3,1001601,2111,2011161,1012491,2237,1003511,1013451,1009391,1002351,1481,1000271,1008641,227,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_10_ok :
    blocks8_10.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_10_transition :
    StageTransition 4849845 23 survivors8 (blocks8_10.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_10_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_11 : List Block :=
  [(5410, [4421,821,227,5,461,2005701,431,1009181,1031,1003181,11,641,3,137,2111,1009181,1009181,1000251,1001901,1001621,4721,1000601,1008831])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_11_ok :
    blocks8_11.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_11_transition :
    StageTransition 4849845 23 survivors8 (blocks8_11.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_11_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_12 : List Block :=
  [(9310, [1001181,1002671,4127,1007481,431,1010651,2237,1010651,4931,1010651,1001601,641,5,1010651,1010651,3581,1003301,1010651,1005801,1005521,1010651,3,1010651])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_12_ok :
    blocks8_12.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_12_transition :
    StageTransition 4849845 23 survivors8 (blocks8_12.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_12_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_13 : List Block :=
  [(8260, [3,1000593,1004051,1002671,1004441,1009371,1001321,1000151,1009371,1002351,1009371,1009371,1009371,1009371,5,1009371,1009371,2006781,1009371,2001021,1009371,1008741,1000061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_13_ok :
    blocks8_13.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_13_transition :
    StageTransition 4849845 23 survivors8 (blocks8_13.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_13_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_14 : List Block :=
  [(6160, [0,1009811,1002671,1000571,3,1008831,1001181,1009811,1009811,1000251,1000061,1009811,1009811,1004051,1481,431,1000151,1277,5,1002371,1005471,1005861,1009811])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_14_ok :
    blocks8_14.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_14_transition :
    StageTransition 4849845 23 survivors8 (blocks8_14.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_14_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_15 : List Block :=
  [(8680, [1006991,1000271,1012451,1012451,5,1008461,1607,1000571,1002131,1001621,809,11,1012451,3,4001,1012451,1002671,1003797,1012451,1012451,1009811,1012451,1002441])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_15_ok :
    blocks8_15.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_15_transition :
    StageTransition 4849845 23 survivors8 (blocks8_15.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_15_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_16 : List Block :=
  [(15100, [2000181,1008461,1013451,1000061,13901,1002351,1008161,881,3,2007321,1004871,10331,1002371,1000271,1011801,1000251,2001021,6131,1931,41,1003911,8231,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_16_ok :
    blocks8_16.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_16_transition :
    StageTransition 4849845 23 survivors8 (blocks8_16.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_16_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_17 : List Block :=
  [(5860, [1004871,1006971,1002371,1000271,1006971,1000251,881,4649,1481,41,461,1091,5,1000587,1001181,1000131,1000061,1000977,1002351,1006971,1006971,3,1006971])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_17_ok :
    blocks8_17.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_17_transition :
    StageTransition 4849845 23 survivors8 (blocks8_17.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_17_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_18 : List Block :=
  [(11320, [10331,7349,1019081,1009491,1002441,1005711,3,1001231,1015601,1003541,827,6551,16631,1001321,881,1000601,2000691,1002351,461,1019081,5,1004451,1005081])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_18_ok :
    blocks8_18.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_18_transition :
    StageTransition 4849845 23 survivors8 (blocks8_18.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_18_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_19 : List Block :=
  [(5650, [0,1061,4001,3,1001231,41,2004261,6761,6551,2004201,1000251,569,1002371,1003541,1000971,6761,6761,5,2141,1001861,1001741,2129,1481])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_19_ok :
    blocks8_19.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_19_transition :
    StageTransition 4849845 23 survivors8 (blocks8_19.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_19_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_20 : List Block :=
  [(7960, [1006271,1001321,1005711,1002371,1003541,1002351,1000151,2711,5,2000181,1000251,17,13901,2687,13901,2013711,13901,3,1931,41,2000811,827,1721])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_20_ok :
    blocks8_20.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_20_transition :
    StageTransition 4849845 23 survivors8 (blocks8_20.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_20_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_21 : List Block :=
  [(100, [0,1008161,1049741,1110641,1004561,1014401,1003541,3,1089231,111491,2039451,1042391,1001861,2002731,1029867,1005851,2047431,461,2000181,2012781,1001231,5,2021601])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_21_ok :
    blocks8_21.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_21_transition :
    StageTransition 4849845 23 survivors8 (blocks8_21.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_21_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_22 : List Block :=
  [(20890, [2006691,1000061,1301,2309,19139,23561,3467,7307,1001231,5,5501,22571,821,9281,2081,2010771,2015091,1003541,3,1030631,1016981,1000601,1005381])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_22_ok :
    blocks8_22.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_22_transition :
    StageTransition 4849845 23 survivors8 (blocks8_22.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_22_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_23 : List Block :=
  [(41680, [1008161,1003511,2000241,881,9431,1003541,3,11351,1016981,1013331,17387,1000251,21611,4127,1005851,1013411,2001471,1019501,461,1000587,5,4049,1026171])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_23_ok :
    blocks8_23.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_23_transition :
    StageTransition 4849845 23 survivors8 (blocks8_23.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_23_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_24 : List Block :=
  [(19840, [1005641,1006971,1000251,1029581,5231,1029581,1018451,1001861,2000181,10271,4241,5,1008741,8231,1031,1002791,4217,1002281,1029581,1997,3,2002887,1009851])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_24_ok :
    blocks8_24.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_24_transition :
    StageTransition 4849845 23 survivors8 (blocks8_24.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_24_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_25 : List Block :=
  [(8290, [0,1005861,7331,1056821,37361,14009,19421,2000181,1001741,1001231,5,347,27689,1051421,6869,51827,1002281,1003407,1019381,3,2009421,1004903,21059])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_25_ok :
    blocks8_25.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_25_transition :
    StageTransition 4849845 23 survivors8 (blocks8_25.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_25_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_26 : List Block :=
  [(10600, [1002011,5,5417,13877,1721,1001231,1002791,1020341,1004051,1031,3,1931,1019,1000601,1020341,1004871,1004591,5441,2001021,2141,1015271,2000181,1020341])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_26_ok :
    blocks8_26.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_26_transition :
    StageTransition 4849845 23 survivors8 (blocks8_26.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_26_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_27 : List Block :=
  [(310, [0,30011,3,81017,58151,1000601,15731,1011311,1004591,1021101,1076481,21737,1001861,19889,2267,6449,5,111827,56531,1022441,1014341,11,1002281])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_27_ok :
    blocks8_27.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_27_transition :
    StageTransition 4849845 23 survivors8 (blocks8_27.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_27_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_28 : List Block :=
  [(11860, [0,9431,1042293,3,1006911,2000421,1004051,1037561,1007481,3257,1001367,3917,1012893,1000251,2005011,1001741,1001231,5,1002281,15269,11171,7349,1871])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_28_ok :
    blocks8_28.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_28_transition :
    StageTransition 4849845 23 survivors8 (blocks8_28.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_28_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_29 : List Block :=
  [(15430, [1001231,5,1019081,1019081,821,1019081,11117,2007321,1019081,1005861,3,6761,5849,1000601,14009,1019081,2009421,8819,1005851,1006971,4241,2005011,1003911])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_29_ok :
    blocks8_29.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_29_transition :
    StageTransition 4849845 23 survivors8 (blocks8_29.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_29_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_30 : List Block :=
  [(6190, [3,1001601,5231,1000601,1002371,2006481,1877,1000941,13691,281,1014051,2005011,11171,2008821,5,461,2000181,1031,1006271,33749,1002281,2028201,1008161])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_30_ok :
    blocks8_30.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_30_transition :
    StageTransition 4849845 23 survivors8 (blocks8_30.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_30_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_31 : List Block :=
  [(8500, [0,1001861,2005011,11777,1026431,5,1427,3251,1005861,2591,16361,1000557,1009533,1016741,3,17387,1015601,1000601,14627,41,1004591,1003691,1026431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_31_ok :
    blocks8_31.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_31_transition :
    StageTransition 4849845 23 survivors8 (blocks8_31.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_31_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_32 : List Block :=
  [(17950, [0,1031,1023911,1027691,13001,23669,1016561,2000181,821,1005851,5,1427,1019501,2002731,1027691,1027691,1004561,1000601,1027691,3,6761,1871,1002441])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_32_ok :
    blocks8_32.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_32_transition :
    StageTransition 4849845 23 survivors8 (blocks8_32.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_32_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_33 : List Block :=
  [(6400, [0,3257,5441,9677,1451,2006691,2000181,1151,1003761,5,1002281,1319,5501,1009491,1721,12539,1000601,6761,3,1019081,1005711,1005431,9041])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_33_ok :
    blocks8_33.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_33_transition :
    StageTransition 4849845 23 survivors8 (blocks8_33.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_33_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_34 : List Block :=
  [(5350, [0,2006691,1001861,2006691,2006691,1005641,4337,101,1000971,2006691,1001231,5,1004451,2006691,3929,2006691,2687,191,1005431,2006691,3,1000541,1001181])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_34_ok :
    blocks8_34.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_34_transition :
    StageTransition 4849845 23 survivors8 (blocks8_34.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_34_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_35 : List Block :=
  [(9970, [0,1005381,3,1011311,1091,1000601,5657,1001861,7331,1008521,1005851,1301,1011311,1011311,1011311,4241,5,3359,1011311,2002731,9281,2687,1005801])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_35_ok :
    blocks8_35.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_35_transition :
    StageTransition 4849845 23 survivors8 (blocks8_35.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_35_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_36 : List Block :=
  [(20470, [1006271,1004937,881,1005431,1005861,3,13397,2041131,2000811,1013411,1004871,1011801,1002011,191,1015791,1014741,7331,20897,1042181,5,1002281,2000181,1008161])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_36_ok :
    blocks8_36.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_36_transition :
    StageTransition 4849845 23 survivors8 (blocks8_36.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_36_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_37 : List Block :=
  [(8920, [1000331,1002281,1005431,1012197,3,1023911,1030631,2000811,1002371,1001861,1049,1000251,1005641,13721,4241,1030631,1026717,2001021,5,461,8231,1787,1030631])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_37_ok :
    blocks8_37.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_37_transition :
    StageTransition 4849845 23 survivors8 (blocks8_37.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_37_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_38 : List Block :=
  [(13540, [5,2021601,1019501,1024971,1035251,2013831,2007321,1005431,1006991,3,2009421,1004871,2000811,1931,2006691,569,1000151,1005641,1035251,1005081,1002351,4547,1001231])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_38_ok :
    blocks8_38.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_38_transition :
    StageTransition 4849845 23 survivors8 (blocks8_38.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_38_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_39 : List Block :=
  [(17110, [1008521,191,1015461,1018451,8231,1018451,10037,5,1018451,1007541,1721,1018451,1018143,1002281,1018217,1000061,3,149,1018451,1049,1016421,1000157,1001601])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_39_ok :
    blocks8_39.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_39_transition :
    StageTransition 4849845 23 survivors8 (blocks8_39.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_39_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_40 : List Block :=
  [(5560, [0,1000971,1003911,8837,2001051,1005851,5,311,1001181,2687,7211,2013831,1002281,2015091,881,3,1021401,1000677,1005641,1003541,1004871,1000751,1027061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_40_ok :
    blocks8_40.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_40_transition :
    StageTransition 4849845 23 survivors8 (blocks8_40.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_40_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_41 : List Block :=
  [(67930, [37547,2022861,3,1029297,4217,1015271,1027691,1001861,2002731,21377,2001021,347,2006301,2000181,1015791,1020341,5,3359,16649,9239,1001231,1006911,1002281])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_41_ok :
    blocks8_41.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_41_transition :
    StageTransition 4849845 23 survivors8 (blocks8_41.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_41_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_42 : List Block :=
  [(8, [0,6089,1000331,1000373,419,3359,6299,2339,7349,3527,3,1041603,1025867,2729,10499,1021991,11549,1931,1038953,1049,8819,1013043,2141])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_42_ok :
    blocks8_42.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_42_transition :
    StageTransition 4849845 23 survivors8 (blocks8_42.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_42_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_43 : List Block :=
  [(6248, [0,7589,1006571,659,11,7589,3,827,3929,1001321,149,191,1001033,1000607,1000151,197,239,419,1451,1607,1000173,1001621,1619])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_43_ok :
    blocks8_43.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_43_transition :
    StageTransition 4849845 23 survivors8 (blocks8_43.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_43_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_44 : List Block :=
  [(5618, [1997,1877,149,29,71,1931,4229,197,3299,3389,3359,6869,569,5441,1619,6869,1005563,617,821,3119,1019,3,6869])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_44_ok :
    blocks8_44.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_44_transition :
    StageTransition 4849845 23 survivors8 (blocks8_44.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_44_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_45 : List Block :=
  [(8678, [227,179,11,1319,3,1000271,3767,569,2129,1619,1007013,1427,3467,6569,101,857,8627,9929,1949,59,1871,1004051,4049])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_45_ok :
    blocks8_45.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_45_transition :
    StageTransition 4849845 23 survivors8 (blocks8_45.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_45_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_46 : List Block :=
  [(98, [0,569,49739,21491,1035053,50969,3539,10067,7211,1000073,63599,1064327,10139,2729,8291,5849,132437,117989,179,11,1229,3,21599])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_46_ok :
    blocks8_46.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_46_transition :
    StageTransition 4849845 23 survivors8 (blocks8_46.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_46_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_47 : List Block :=
  [(30128, [28277,8999,1035053,33809,431,269,23909,1040093,1000733,1011953,2549,9629,10427,5849,56039,5519,521,11,1229,3,1001033,179,569])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_47_ok :
    blocks8_47.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_47_transition :
    StageTransition 4849845 23 survivors8 (blocks8_47.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_47_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_48 : List Block :=
  [(18578, [17489,2969,19181,3539,3581,4931,5,599,1000571,1001117,2657,239,5849,3359,1721,1487,7949,1019,3,26111,2111,12251,6269])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_48_ok :
    blocks8_48.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_48_transition :
    StageTransition 4849845 23 survivors8 (blocks8_48.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_48_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_49 : List Block :=
  [(43988, [1004597,22859,2549,4799,1040231,5849,44381,1007237,44381,11,1229,3,11939,5009,1001621,1012541,1019483,10007,5519,1949,1000607,311,28571])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_49_ok :
    blocks8_49.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_49_transition :
    StageTransition 4849845 23 survivors8 (blocks8_49.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_49_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_50 : List Block :=
  [(8288, [0,3581,659,9461,9629,2027,9629,179,11,1229,3,1001033,4481,9629,3371,191,9629,9629,569,1049,1481,8837,6947])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_50_ok :
    blocks8_50.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_50_transition :
    StageTransition 4849845 23 survivors8 (blocks8_50.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_50_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_51 : List Block :=
  [(308, [0,4157,6269,1481,4421,599,1008641,3167,1002791,9461,23027,1067777,1005443,659,19469,9437,3,15731,2111,1002011,10889,857,9041])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_51_ok :
    blocks8_51.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_51_transition :
    StageTransition 4849845 23 survivors8 (blocks8_51.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_51_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_52 : List Block :=
  [(9548, [659,1049,881,3,4001,179,3329,3299,2999,347,7589,10889,4337,10889,857,1451,3539,4547,9629,2309,5639,7547,10889])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_52_ok :
    blocks8_52.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_52_transition :
    StageTransition 4849845 23 survivors8 (blocks8_52.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_52_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_53 : List Block :=
  [(5138, [4049,431,5741,1619,1319,1451,227,16139,59,1005113,1019,1015913,6689,1013627,11,3917,3,137,10529,3119,1229,1005683,7457])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_53_ok :
    blocks8_53.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_53_transition :
    StageTransition 4849845 23 survivors8 (blocks8_53.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_53_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_54 : List Block :=
  [(9758, [1002383,3119,1091,857,16979,17291,1949,4337,101,1009733,5639,17291,1787,7487,1000073,1002671,10859,3929,179,11,5849,3,8969])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_54_ok :
    blocks8_54.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_54_transition :
    StageTransition 4849845 23 survivors8 (blocks8_54.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_54_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_55 : List Block :=
  [(14378, [179,11,1000073,3,1019213,1000727,6569,6269,4721,1019213,1289,3467,3371,12107,1005683,4259,641,3581,4799,1009733,5,12377,1016693])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_55_ok :
    blocks8_55.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_55_transition :
    StageTransition 4849845 23 survivors8 (blocks8_55.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_55_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_56 : List Block :=
  [(6608, [227,7949,3119,1019,3,347,1697,7949,59,7949,4649,7949,2801,4337,1481,5,599,1607,6689,7487,4517,281,7949])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_56_ok :
    blocks8_56.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_56_transition :
    StageTransition 4849845 23 survivors8 (blocks8_56.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_56_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks8_57 : List Block :=
  [(60998, [3119,59,1005683,9041,24977,431,6569,11717,5,599,10301,3581,2729,22157,4259,4049,1721,1487,1015901,191,3,5867,617])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_57_ok :
    blocks8_57.all (blockOK 4849845 23 survivors8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks8_57_transition :
    StageTransition 4849845 23 survivors8 (blocks8_57.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks8_57_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents8 : List ℕ :=
  ((((((blocks8_0.map Prod.fst) ++ ((blocks8_1.map Prod.fst) ++ (blocks8_2.map Prod.fst))) ++ (((blocks8_3.map Prod.fst) ++ (blocks8_4.map Prod.fst)) ++ ((blocks8_5.map Prod.fst) ++ (blocks8_6.map Prod.fst)))) ++ (((blocks8_7.map Prod.fst) ++ ((blocks8_8.map Prod.fst) ++ (blocks8_9.map Prod.fst))) ++ (((blocks8_10.map Prod.fst) ++ (blocks8_11.map Prod.fst)) ++ ((blocks8_12.map Prod.fst) ++ (blocks8_13.map Prod.fst))))) ++ ((((blocks8_14.map Prod.fst) ++ ((blocks8_15.map Prod.fst) ++ (blocks8_16.map Prod.fst))) ++ (((blocks8_17.map Prod.fst) ++ (blocks8_18.map Prod.fst)) ++ ((blocks8_19.map Prod.fst) ++ (blocks8_20.map Prod.fst)))) ++ ((((blocks8_21.map Prod.fst) ++ (blocks8_22.map Prod.fst)) ++ ((blocks8_23.map Prod.fst) ++ (blocks8_24.map Prod.fst))) ++ (((blocks8_25.map Prod.fst) ++ (blocks8_26.map Prod.fst)) ++ ((blocks8_27.map Prod.fst) ++ (blocks8_28.map Prod.fst)))))) ++ (((((blocks8_29.map Prod.fst) ++ ((blocks8_30.map Prod.fst) ++ (blocks8_31.map Prod.fst))) ++ (((blocks8_32.map Prod.fst) ++ (blocks8_33.map Prod.fst)) ++ ((blocks8_34.map Prod.fst) ++ (blocks8_35.map Prod.fst)))) ++ (((blocks8_36.map Prod.fst) ++ ((blocks8_37.map Prod.fst) ++ (blocks8_38.map Prod.fst))) ++ (((blocks8_39.map Prod.fst) ++ (blocks8_40.map Prod.fst)) ++ ((blocks8_41.map Prod.fst) ++ (blocks8_42.map Prod.fst))))) ++ ((((blocks8_43.map Prod.fst) ++ ((blocks8_44.map Prod.fst) ++ (blocks8_45.map Prod.fst))) ++ (((blocks8_46.map Prod.fst) ++ (blocks8_47.map Prod.fst)) ++ ((blocks8_48.map Prod.fst) ++ (blocks8_49.map Prod.fst)))) ++ ((((blocks8_50.map Prod.fst) ++ (blocks8_51.map Prod.fst)) ++ ((blocks8_52.map Prod.fst) ++ (blocks8_53.map Prod.fst))) ++ (((blocks8_54.map Prod.fst) ++ (blocks8_55.map Prod.fst)) ++ ((blocks8_56.map Prod.fst) ++ (blocks8_57.map Prod.fst)))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents8_align : parents8 = survivors7 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents8_step :
    StageTransition 4849845 23 survivors8 parents8 :=
  (transitionAppend (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks8_0_transition (transitionAppend blocks8_1_transition blocks8_2_transition)) (transitionAppend (transitionAppend blocks8_3_transition blocks8_4_transition) (transitionAppend blocks8_5_transition blocks8_6_transition))) (transitionAppend (transitionAppend blocks8_7_transition (transitionAppend blocks8_8_transition blocks8_9_transition)) (transitionAppend (transitionAppend blocks8_10_transition blocks8_11_transition) (transitionAppend blocks8_12_transition blocks8_13_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks8_14_transition (transitionAppend blocks8_15_transition blocks8_16_transition)) (transitionAppend (transitionAppend blocks8_17_transition blocks8_18_transition) (transitionAppend blocks8_19_transition blocks8_20_transition))) (transitionAppend (transitionAppend (transitionAppend blocks8_21_transition blocks8_22_transition) (transitionAppend blocks8_23_transition blocks8_24_transition)) (transitionAppend (transitionAppend blocks8_25_transition blocks8_26_transition) (transitionAppend blocks8_27_transition blocks8_28_transition))))) (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks8_29_transition (transitionAppend blocks8_30_transition blocks8_31_transition)) (transitionAppend (transitionAppend blocks8_32_transition blocks8_33_transition) (transitionAppend blocks8_34_transition blocks8_35_transition))) (transitionAppend (transitionAppend blocks8_36_transition (transitionAppend blocks8_37_transition blocks8_38_transition)) (transitionAppend (transitionAppend blocks8_39_transition blocks8_40_transition) (transitionAppend blocks8_41_transition blocks8_42_transition)))) (transitionAppend (transitionAppend (transitionAppend blocks8_43_transition (transitionAppend blocks8_44_transition blocks8_45_transition)) (transitionAppend (transitionAppend blocks8_46_transition blocks8_47_transition) (transitionAppend blocks8_48_transition blocks8_49_transition))) (transitionAppend (transitionAppend (transitionAppend blocks8_50_transition blocks8_51_transition) (transitionAppend blocks8_52_transition blocks8_53_transition)) (transitionAppend (transitionAppend blocks8_54_transition blocks8_55_transition) (transitionAppend blocks8_56_transition blocks8_57_transition))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors9 : List ℕ := [6160,100,310,98,8288,308]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_0 : List Block :=
  [(6160, [0,1003911,1009811,1009811,1001621,1000571,1000353,1007481,1006563,431,5,1009811,4241,1009811,1000131,3389,3,1000151,1005521,1277,1009811,11,1001321,1009811,1000061,9461,1004051,1009811,1003691])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_0_ok :
    blocks9_0.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_0_transition :
    StageTransition 111546435 29 survivors9 (blocks9_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_1 : List Block :=
  [(5650, [1004451,569,41,2004201,6761,1000061,1004561,281,2141,6761,2129,6761,5,6761,6761,881,1001861,1004871,3,1003631,6761,1000971,4229,1002351,6761,1000251,1002371,6551,1061])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_1_ok :
    blocks9_1.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_1_transition :
    StageTransition 111546435 29 survivors9 (blocks9_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_2 : List Block :=
  [(100, [0,71711,1014401,129119,1001861,1002551,1005851,1065701,1000503,29207,2013831,2026701,1014051,2086371,1003541,5,143831,2013441,1004561,166781,1052051,3,1001231,26861,2155731,2192961,1045751,1008161,1005081])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_2_ok :
    blocks9_2.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_2_transition :
    StageTransition 111546435 29 survivors9 (blocks9_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_3 : List Block :=
  [(8290, [1003911,1002851,1005861,5417,8969,8969,8969,1006991,1008693,8969,8969,2001051,8969,8969,8969,5519,2381,5,419,1003407,8969,2141,347,3,1001231,8969,1001741,8969,1005821])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_3_ok :
    blocks9_3.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_3_transition :
    StageTransition 111546435 29 survivors9 (blocks9_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_4 : List Block :=
  [(310, [0,62141,1070951,2015091,1001861,1033581,33749,1007411,1037217,11,1001013,1000601,1014341,1004591,22739,2027,1062921,1061291,1005431,4787,1019571,5,15731,1006271,1011311,19889,1021101,3,58151])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_4_ok :
    blocks9_4.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_4_transition :
    StageTransition 111546435 29 survivors9 (blocks9_4.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_4_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_5 : List Block :=
  [(11860, [1005641,1006421,9431,5,419,1006271,2010771,6701,1001367,3,1001231,5501,1001741,12539,2005011,1001861,12539,1005851,12539,1006977,7457,1005711,659,2000421,3257,2001801,12539,1004051,1009391])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_5_ok :
    blocks9_5.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_5_transition :
    StageTransition 111546435 29 survivors9 (blocks9_5.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_5_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_6 : List Block :=
  [(8500, [3,1003061,1006271,1007541,10457,13757,1001861,13757,419,13757,1009203,2141,1003691,1000601,11171,1004591,2591,13757,13757,1003617,13757,1002351,1000557,5,13757,1011801,2007321,1013171,1003911])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_6_ok :
    blocks9_6.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_6_transition :
    StageTransition 111546435 29 survivors9 (blocks9_6.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_6_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_7 : List Block :=
  [(17950, [1005431,821,1003541,5,6761,2013441,1451,2002731,4001,3,1031,1016421,1002417,1027691,1091,1871,1005081,1005851,1016981,9281,2141,1011801,1002341,5651,13001,8819,1027691,107,1000601])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_7_ok :
    blocks9_7.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_7_transition :
    StageTransition 111546435 29 survivors9 (blocks9_7.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_7_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_8 : List Block :=
  [(6400, [1151,1319,8861,3527,1001861,2087,1000593,1031,8861,8861,1005711,41,4481,8861,8861,6761,8861,1000601,1005431,8861,1997,5,1003761,8861,1451,8861,8861,3,8861])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_8_ok :
    blocks9_8.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_8_transition :
    StageTransition 111546435 29 survivors9 (blocks9_8.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_8_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_9 : List Block :=
  [(5350, [101,269,1001181,1004391,2000811,2006691,2004261,191,2006691,1049,2006691,3821,1000541,2006691,5021,1005711,1000601,4547,1002851,1002671,5,4721,2711,1005431,2006691,2006691,3,1001231,2006691])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_9_ok :
    blocks9_9.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_9_transition :
    StageTransition 111546435 29 survivors9 (blocks9_9.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_9_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_10 : List Block :=
  [(9970, [4721,1008011,1005801,1008521,1005431,5657,1011311,5,1011311,4241,6449,2002731,1005393,3,1011311,10331,1011311,1011311,1091,1301,2687,3821,2027,1011311,5021,1001861,1000601,1005851,1005381])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_10_ok :
    blocks9_10.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_10_transition :
    StageTransition 111546435 29 survivors9 (blocks9_10.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_10_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_11 : List Block :=
  [(5560, [311,14009,1003911,3,2001021,2001051,1001741,191,1027271,1049,1004871,1005851,1000751,13901,5231,2789,2000811,1027271,1003061,1000677,12071,881,2006691,1005641,1016561,8861,5,1019501,1000971])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_11_ok :
    blocks9_11.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_11_transition :
    StageTransition 111546435 29 survivors9 (blocks9_11.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_11_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_12 : List Block :=
  [(8, [3,5879,1004013,19961,2729,809,31079,31247,10709,21839,26879,2339,419,4241,10499,227,2309,7349,6299,1000373,7331,1931,9929,1049,6089,22091,1000331,11117,6761])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_12_ok :
    blocks9_12.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_12_transition :
    StageTransition 111546435 29 survivors9 (blocks9_12.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_12_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_13 : List Block :=
  [(6248, [29,809,4019,1019,5,659,6869,1005003,2729,1000061,1451,1619,569,4091,881,1001117,419,191,3467,4229,7457,1607,1001433,827,149,3,2969,1001321,5741])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_13_ok :
    blocks9_13.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_13_transition :
    StageTransition 111546435 29 survivors9 (blocks9_13.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_13_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_14 : List Block :=
  [(98, [0,5009,4481,1002383,2729,2549,5849,10889,33329,21491,13829,1000073,32609,86369,3539,3,569,32057,60761,1116953,2111,17417,1229,179,41759,13217,26261,62969,10067])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_14_ok :
    blocks9_14.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_14_transition :
    StageTransition 111546435 29 survivors9 (blocks9_14.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_14_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_15 : List Block :=
  [(8288, [0,9629,9629,227,9629,1481,641,2027,9629,191,9629,1049,569,6131,9629,3371,3539,3,9629,1607,9629,9629,1006863,6197,1229,179,4091,1001033,9629])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_15_ok :
    blocks9_15.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_15_transition :
    StageTransition 111546435 29 survivors9 (blocks9_15.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_15_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks9_16 : List Block :=
  [(308, [0,659,61379,32141,1008641,48311,7589,10889,18539,1481,1043753,599,4421,1034513,5279,1005443,4049,9437,3167,1230227,2111,3,22109,2003709,99527,9041,857,4157,51479])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_16_ok :
    blocks9_16.all (blockOK 111546435 29 survivors9) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks9_16_transition :
    StageTransition 111546435 29 survivors9 (blocks9_16.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks9_16_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents9 : List ℕ :=
  (((((blocks9_0.map Prod.fst) ++ (blocks9_1.map Prod.fst)) ++ ((blocks9_2.map Prod.fst) ++ (blocks9_3.map Prod.fst))) ++ (((blocks9_4.map Prod.fst) ++ (blocks9_5.map Prod.fst)) ++ ((blocks9_6.map Prod.fst) ++ (blocks9_7.map Prod.fst)))) ++ ((((blocks9_8.map Prod.fst) ++ (blocks9_9.map Prod.fst)) ++ ((blocks9_10.map Prod.fst) ++ (blocks9_11.map Prod.fst))) ++ (((blocks9_12.map Prod.fst) ++ (blocks9_13.map Prod.fst)) ++ ((blocks9_14.map Prod.fst) ++ ((blocks9_15.map Prod.fst) ++ (blocks9_16.map Prod.fst))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents9_align : parents9 = survivors8 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents9_step :
    StageTransition 111546435 29 survivors9 parents9 :=
  (transitionAppend (transitionAppend (transitionAppend (transitionAppend blocks9_0_transition blocks9_1_transition) (transitionAppend blocks9_2_transition blocks9_3_transition)) (transitionAppend (transitionAppend blocks9_4_transition blocks9_5_transition) (transitionAppend blocks9_6_transition blocks9_7_transition))) (transitionAppend (transitionAppend (transitionAppend blocks9_8_transition blocks9_9_transition) (transitionAppend blocks9_10_transition blocks9_11_transition)) (transitionAppend (transitionAppend blocks9_12_transition blocks9_13_transition) (transitionAppend blocks9_14_transition (transitionAppend blocks9_15_transition blocks9_16_transition)))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors10 : List ℕ := [6160,100,310,98,308]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks10_0 : List Block :=
  [(6160, [0,1006991,1000251,2081,1004951,1002341,3389,11,2001021,4091,1481,1006991,1000353,1006991,1004051,521,4421,1000571,1000031,1006991,1001321,1006991,2711,5,4001,1000151,1006991,1001741,1000061,3,431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_0_ok :
    blocks10_0.all (blockOK 3234846615 31 survivors10) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_0_transition :
    StageTransition 3234846615 31 survivors10 (blocks10_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks10_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks10_1 : List Block :=
  [(100, [0,2004861,2031081,1000571,1000503,5,1028081,1032911,1029867,1008161,1005861,3,1044351,26861,1002551,2002731,1005081,1001231,2043261,2026701,2081,1008461,1005851,1014401,1032251,2013831,1064231,1123001,2013441,1016411,1009151])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_1_ok :
    blocks10_1.all (blockOK 3234846615 31 survivors10) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_1_transition :
    StageTransition 3234846615 31 survivors10 (blocks10_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks10_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks10_2 : List Block :=
  [(310, [0,4241,4049,881,26729,1001861,2000181,13691,5501,5,7349,1011311,1001013,25931,1006271,3,1022441,1016421,419,41,2267,1005981,26249,15641,8009,25301,1008741,17291,11,1000601,1005431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_2_ok :
    blocks10_2.all (blockOK 3234846615 31 survivors10) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_2_transition :
    StageTransition 3234846615 31 survivors10 (blocks10_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks10_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks10_3 : List Block :=
  [(98, [0,10067,4481,569,3539,3,179,5009,9281,22109,1002383,7589,7211,23201,2549,1427,17417,1229,8291,10889,10139,20549,5849,1000073,5279,2111,25169,1024043,3767,1029983,11939])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_3_ok :
    blocks10_3.all (blockOK 3234846615 31 survivors10) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_3_transition :
    StageTransition 3234846615 31 survivors10 (blocks10_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks10_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks10_4 : List Block :=
  [(8288, [569,1049,3371,1481,2591,3539,3,179,9629,2027,9629,6197,4799,7211,227,1009613,9629,1607,1229,1001033,191,4091,4157,641,9629,419,1006571,9629,2657,1006863,9629])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_4_ok :
    blocks10_4.all (blockOK 3234846615 31 survivors10) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_4_transition :
    StageTransition 3234846615 31 survivors10 (blocks10_4.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks10_4_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks10_5 : List Block :=
  [(308, [0,1015271,99527,8009,3167,29759,179,62297,43319,3,1207541,7589,4049,9437,6269,18539,1006067,857,15731,659,9767,1008641,33749,67409,5279,2111,2003709,1005443,1004507,599,22541])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_5_ok :
    blocks10_5.all (blockOK 3234846615 31 survivors10) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks10_5_transition :
    StageTransition 3234846615 31 survivors10 (blocks10_5.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks10_5_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents10 : List ℕ :=
  (((blocks10_0.map Prod.fst) ++ ((blocks10_1.map Prod.fst) ++ (blocks10_2.map Prod.fst))) ++ ((blocks10_3.map Prod.fst) ++ ((blocks10_4.map Prod.fst) ++ (blocks10_5.map Prod.fst))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents10_align : parents10 = survivors9 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents10_step :
    StageTransition 3234846615 31 survivors10 parents10 :=
  (transitionAppend (transitionAppend blocks10_0_transition (transitionAppend blocks10_1_transition blocks10_2_transition)) (transitionAppend blocks10_3_transition (transitionAppend blocks10_4_transition blocks10_5_transition)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors11 : List ℕ := [100,310,98,308]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks11_0 : List Block :=
  [(6160, [1000251,1006991,1006991,1006991,3,1001321,1006991,431,11,1001741,1002341,1006991,1006991,1000061,1006991,1277,1006863,4001,239,1000571,1000151,1005861,1004051,1006991,5,1005381,1002371,1003797,1006991,3389,1006991,1003301,4217,1002671,1000131,1001181,1006991])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_0_ok :
    blocks11_0.all (blockOK 100280245065 37 survivors11) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_0_transition :
    StageTransition 100280245065 37 survivors11 (blocks11_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks11_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks11_1 : List Block :=
  [(100, [0,1013751,1001861,1002551,1000503,2081,82469,1013451,1095911,70997,1029581,1005851,23561,1098251,58907,1176591,3,1026641,1029921,1005081,16649,1157051,1001231,57791,1008161,1014401,64301,1045751,1046811,2002731,461,38447,1014051,2001051,1019501,1003541,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_1_ok :
    blocks11_1.all (blockOK 100280245065 37 survivors11) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_1_transition :
    StageTransition 100280245065 37 survivors11 (blocks11_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks11_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks11_2 : List Block :=
  [(310, [0,2001171,1001861,1016981,1007681,1000601,2000181,2129,171761,64781,1006271,33749,2027,4271,1003407,145511,1001013,1042181,5,1040823,1084137,11,2267,1037441,1011491,10331,2015091,1022441,15731,20639,1063361,20021,43577,1008081,19427,3,1026431])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_2_ok :
    blocks11_2.all (blockOK 100280245065 37 survivors11) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_2_transition :
    StageTransition 100280245065 37 survivors11 (blocks11_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks11_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks11_3 : List Block :=
  [(98, [0,22481,9629,2549,22109,60761,179,16187,4001,33329,1002713,1000073,17417,569,10139,5279,32609,31079,41759,18917,1024043,1427,1229,62969,1002383,46589,3767,1029983,4481,2729,32057,2111,18119,1049,1116953,3539,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_3_ok :
    blocks11_3.all (blockOK 100280245065 37 survivors11) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_3_transition :
    StageTransition 100280245065 37 survivors11 (blocks11_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks11_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks11_4 : List Block :=
  [(308, [0,3167,3017609,16979,14561,599,179,4421,1009103,11351,4049,1006067,47387,1079153,1481,5279,27059,9767,3,1009811,1004507,35837,1005443,29669,11489,857,659,2003709,7589,58229,60917,2111,48311,4157,1013723,1008641,1008887])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_4_ok :
    blocks11_4.all (blockOK 100280245065 37 survivors11) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks11_4_transition :
    StageTransition 100280245065 37 survivors11 (blocks11_4.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks11_4_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents11 : List ℕ :=
  (((blocks11_0.map Prod.fst) ++ (blocks11_1.map Prod.fst)) ++ ((blocks11_2.map Prod.fst) ++ ((blocks11_3.map Prod.fst) ++ (blocks11_4.map Prod.fst))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents11_align : parents11 = survivors10 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents11_step :
    StageTransition 100280245065 37 survivors11 parents11 :=
  (transitionAppend (transitionAppend blocks11_0_transition blocks11_1_transition) (transitionAppend blocks11_2_transition (transitionAppend blocks11_3_transition blocks11_4_transition)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors12 : List ℕ := [100,310,98,308]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks12_0 : List Block :=
  [(100, [0,1013451,26861,1002551,1005711,1003541,14081,5,113717,23561,38447,1060631,1038453,1005861,1001231,1087293,55931,461,1026171,1001861,1029867,6131,2002731,22619,2081,2013441,21521,1005821,1008161,1053633,1607,1000503,2013831,108011,1029581,1041351,3,1005851,1026641,251939,1005081])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks12_0_ok :
    blocks12_0.all (blockOK 3710369067405 41 survivors12) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks12_0_transition :
    StageTransition 3710369067405 41 survivors12 (blocks12_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks12_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks12_1 : List Block :=
  [(310, [0,2015091,11,39041,2267,23057,2027,3,192191,1000601,32297,1042181,1011311,1006271,1018451,1003407,4271,48677,1012641,5,1005431,1949,12161,15731,4787,19427,1019553,1004591,1033581,1063391,1037441,1011491,1007681,2000181,1029581,2001171,1002281,1001013,9011,43577,2129])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks12_1_ok :
    blocks12_1.all (blockOK 3710369067405 41 survivors12) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks12_1_transition :
    StageTransition 3710369067405 41 survivors12 (blocks12_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks12_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks12_2 : List Block :=
  [(98, [0,31079,7589,2549,22109,3539,18917,3,10067,35531,1074521,5279,1061981,27917,1229,1035053,67409,11939,1002713,1013171,48479,2111,2729,35081,36929,117989,9629,1004093,1067933,44201,1001601,1002383,4481,179,1049993,1024043,1049,5849,24917,1427,1000073])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks12_2_ok :
    blocks12_2.all (blockOK 3710369067405 41 survivors12) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks12_2_transition :
    StageTransition 3710369067405 41 survivors12 (blocks12_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks12_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks12_3 : List Block :=
  [(308, [0,1004507,7589,4271,3167,1007717,4157,70949,14249,599,15731,4049,4421,857,1012541,39239,1481,24977,28547,3,79229,2111,1015271,21059,1011833,22541,1005443,11969,1312703,659,14561,9767,14321,179,62297,9041,10889,2003709,47057,1013723,1015817])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks12_3_ok :
    blocks12_3.all (blockOK 3710369067405 41 survivors12) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks12_3_transition :
    StageTransition 3710369067405 41 survivors12 (blocks12_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks12_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents12 : List ℕ :=
  (((blocks12_0.map Prod.fst) ++ (blocks12_1.map Prod.fst)) ++ ((blocks12_2.map Prod.fst) ++ (blocks12_3.map Prod.fst)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents12_align : parents12 = survivors11 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents12_step :
    StageTransition 3710369067405 41 survivors12 parents12 :=
  (transitionAppend (transitionAppend blocks12_0_transition blocks12_1_transition) (transitionAppend blocks12_2_transition blocks12_3_transition))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors13 : List ℕ := [100,310,98,308]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks13_0 : List Block :=
  [(100, [0,1005861,26729,1014401,1001987,2002731,1005711,38447,2041341,461,22619,1002551,1001231,23561,29207,2023071,1029147,1016561,2001051,3,1000131,1003541,2013831,2026701,1038453,23201,2235591,1005081,14081,1008461,1004561,1607,2018691,1045751,1001861,5,64151,16649,21521,1008161,1063601,2081,1000503])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks13_0_ok :
    blocks13_0.all (blockOK 152125131763605 43 survivors13) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks13_0_transition :
    StageTransition 152125131763605 43 survivors13 (blocks13_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks13_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks13_1 : List Block :=
  [(310, [0,1005431,20021,1016981,2000181,2129,12161,1027611,43577,2267,48677,1949,1007681,5501,2001171,19889,1006271,2027,1047491,41,1002281,1007411,67409,2015091,10331,1001013,3,1137177,2729,1004591,8861,11,1026431,1000601,1001861,1037951,1022441,2041761,11717,19427,1018451,78191,5])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks13_1_ok :
    blocks13_1.all (blockOK 152125131763605 43 survivors13) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks13_1_transition :
    StageTransition 152125131763605 43 survivors13 (blocks13_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks13_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks13_2 : List Block :=
  [(98, [0,49031,23201,62129,179,2729,5279,1064327,3929,4931,25799,2549,1229,20549,1427,5009,1000073,2111,1049,7211,3274457,3539,3767,26699,4481,1002383,8291,10067,1015193,26261,2237,1001601,3467,9629,569,3,9281,41759,16187,2999,4001,32609,11939])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks13_2_ok :
    blocks13_2.all (blockOK 152125131763605 43 survivors13) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks13_2_transition :
    StageTransition 152125131763605 43 survivors13 (blocks13_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks13_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks13_3 : List Block :=
  [(308, [0,8009,1007717,1003301,179,1002467,5279,29759,14249,4157,11351,1011833,16451,28547,1002713,7589,6269,2111,25301,1057173,1423847,1016693,37307,1004507,1015313,7547,4421,1004903,15971,1034513,1015907,659,14561,599,10889,3119,15731,9767,1481,1012541,1008641,11969,3])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks13_3_ok :
    blocks13_3.all (blockOK 152125131763605 43 survivors13) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks13_3_transition :
    StageTransition 152125131763605 43 survivors13 (blocks13_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks13_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents13 : List ℕ :=
  (((blocks13_0.map Prod.fst) ++ (blocks13_1.map Prod.fst)) ++ ((blocks13_2.map Prod.fst) ++ (blocks13_3.map Prod.fst)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents13_align : parents13 = survivors12 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents13_step :
    StageTransition 152125131763605 43 survivors13 parents13 :=
  (transitionAppend (transitionAppend blocks13_0_transition blocks13_1_transition) (transitionAppend blocks13_2_transition blocks13_3_transition))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors14 : List ℕ := [100,310,308]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks14_0 : List Block :=
  [(100, [0,15269,1022031,3010463,1005851,2001051,16649,2002731,2013441,1005821,1048491,1001861,1949,1003541,1042451,1123661,1014051,1026171,5,1013751,6131,1049741,1001231,1061291,3,461,2018691,1090971,1004391,23561,1075161,1004561,1019501,1000131,2004261,80489,1014401,2081,1029147,1008461,21521,13337,1008161,1005711,1029581,22619,33329])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks14_0_ok :
    blocks14_0.all (blockOK 6541380665835015 47 survivors14) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks14_0_transition :
    StageTransition 6541380665835015 47 survivors14 (blocks14_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks14_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks14_1 : List Block :=
  [(310, [0,4271,12161,1037441,1003407,1026431,5,1009781,20021,2000181,9011,1001861,3,1013411,1148201,2015091,1012641,1026171,15731,1018451,1047491,1005843,1050581,2729,1008081,10331,1004591,1001013,1006271,2129,19889,5501,2001171,1000601,1011311,1002281,1019571,41,62141,17579,52541,11,1040591,1045191,1029581,1028541,2027])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks14_1_ok :
    blocks14_1.all (blockOK 6541380665835015 47 survivors14) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks14_1_transition :
    StageTransition 6541380665835015 47 survivors14 (blocks14_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks14_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks14_2 : List Block :=
  [(98, [41,7559,32369,5009,5849,1049,10067,2729,84221,179,10889,21599,7211,3539,2687,39341,2111,1002383,3,8861,8291,107,1229,11939,1025183,3467,1000073,18119,41519,21491,4001,1026833,9629,26261,4259,18917,1427,2549,569,27917,2056479,10139,2237,7589,4481,13217,159569])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks14_2_ok :
    blocks14_2.all (blockOK 6541380665835015 47 survivors14) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks14_2_transition :
    StageTransition 6541380665835015 47 survivors14 (blocks14_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks14_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks14_3 : List Block :=
  [(308, [0,1006991,14321,1002467,4157,1003301,3,4421,1008641,179,10889,1031183,24977,23561,1006067,17909,2111,9437,11969,1015907,1004903,1007717,4049,659,1005443,1009103,67757,1481,3167,11057,25997,1015271,4271,599,1003691,6791,3119,857,1051607,1004507,10427,27059,22541,7307,53549,47057,2003709])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks14_3_ok :
    blocks14_3.all (blockOK 6541380665835015 47 survivors14) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks14_3_transition :
    StageTransition 6541380665835015 47 survivors14 (blocks14_3.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks14_3_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents14 : List ℕ :=
  (((blocks14_0.map Prod.fst) ++ (blocks14_1.map Prod.fst)) ++ ((blocks14_2.map Prod.fst) ++ (blocks14_3.map Prod.fst)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents14_align : parents14 = survivors13 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents14_step :
    StageTransition 6541380665835015 47 survivors14 parents14 :=
  (transitionAppend (transitionAppend blocks14_0_transition blocks14_1_transition) (transitionAppend blocks14_2_transition blocks14_3_transition))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors15 : List ℕ := [310,308]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks15_0 : List Block :=
  [(100, [5,8231,74717,21521,2013831,1098251,25169,1003083,1069691,3,1607,38447,2023071,1000131,1005861,1045751,1949,1041351,1002551,1004133,1019501,1005711,461,1016561,1005821,2037171,1005081,2001051,1022031,102059,1026171,1064231,55931,14081,2002731,1008461,1005407,32609,1001861,1130811,1027961,15269,1000503,1001231,2081,1003541,1004391,1005851,2004261,1008161,2026701,1059393,2043651,3010463,1174061,1002281,1090971,56807,14591,2091813,1044351])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks15_0_ok :
    blocks15_0.all (blockOK 307444891294245705 61 survivors15) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks15_0_transition :
    StageTransition 307444891294245705 61 survivors15 (blocks15_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks15_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks15_1 : List Block :=
  [(310, [0,1029581,48731,1006271,11,1067751,1001013,1019553,4787,1102871,1009781,1146051,20021,2015991,11717,4271,1949,15731,78191,1002791,106121,1027061,5,1007411,1011311,10331,1026431,2027,2267,1014341,1005431,3,2129,1008713,22739,29567,1027611,16139,1001861,85427,1011491,38327,1065651,5501,1037217,19889,23057,1007681,1000601,1005843,9011,1042923,41,132707,1020341,1002281,52541,1004591,2001171,1070951,1058991])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks15_1_ok :
    blocks15_1.all (blockOK 307444891294245705 61 survivors15) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks15_1_transition :
    StageTransition 307444891294245705 61 survivors15 (blocks15_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks15_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks15_2 : List Block :=
  [(308, [0,1009811,1015907,6269,9437,32369,1003691,1002467,1004903,4049,51869,23561,1003301,2006709,857,28547,3167,23537,7307,2789,1012541,14249,3,24977,1153313,6791,11057,1035083,3119,46181,1301153,179,21647,659,74099,1006991,2111,1002713,4421,7589,11489,1481,7211,4157,11351,4271,1004507,15731,599,1008887,16451,121367,1011437,35837,47057,1015817,1005443,21059,19469,1015313,1013723])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks15_2_ok :
    blocks15_2.all (blockOK 307444891294245705 61 survivors15) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks15_2_transition :
    StageTransition 307444891294245705 61 survivors15 (blocks15_2.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks15_2_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents15 : List ℕ :=
  ((blocks15_0.map Prod.fst) ++ ((blocks15_1.map Prod.fst) ++ (blocks15_2.map Prod.fst)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents15_align : parents15 = survivors14 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents15_step :
    StageTransition 307444891294245705 61 survivors15 parents15 :=
  (transitionAppend blocks15_0_transition (transitionAppend blocks15_1_transition blocks15_2_transition))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def survivors16 : List ℕ := []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks16_0 : List Block :=
  [(310, [2000181,11717,2001171,210359,1018451,26729,1160621,1042923,142787,20021,2015991,152417,1016981,1069061,91457,1287251,20771,1011311,1063391,62981,39041,1029581,16139,11,2142381,1060521,85451,1012641,1052051,355721,1042181,1258971,41,221951,1022441,28547,1050581,12161,1344791,1445741,5501,1019571,121607,1001013,19427,1150061,2039241,153947,1090911,1005431,113621,255839,1123661,1007411,1085193,592307,1141931,19889,1037217,29567,1160201,1003407,250967,225941,1019553,2129,105251,1014341,150767,1196331,1007681,1021751,64781,87539,2015091,155861,1084137,1021101,1067751,2009421,9011,1037561,1109913,1116381,2041761,33749,2221941,145511,1098041,1048761,93239,1060611,1002281,175631,2106441,30011,1040823,58151,1099371,1075431,195929,1004021,79631,1028541,1002791,182657,1199261,1061291,202061,1013411,111827,111779,1113903,1359291,1949,5,2149911,85427,103841,124427,208001,15731,1006271,1020341,2251611,1108211,151241,1000601,128339,39239,2267,1040591,1038371,1019861,1071941,2027,48677,88811,1193381,1008713,66947,2550531,1159161,2729,2158341,1027611,1001861,1091951,38327,1011491,2134161,8861,283571,1051481,1065551,1065141,22739,1004591,1064997,2217351,1274861,3,1009781,1175891,1027061,1155161,268781,11351,4787,1262121,1058991,1049531,23057,17579,1037441,1026171,56531,1044537,49919,1033581,1062131])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks16_0_ok :
    blocks16_0.all (blockOK 18754138368948988005 181 survivors16) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks16_0_transition :
    StageTransition 18754138368948988005 181 survivors16 (blocks16_0.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks16_0_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def blocks16_1 : List Block :=
  [(308, [179,14249,33749,118409,7589,2111,1011833,60659,1170293,7349,153911,124541,16979,1006067,102677,1002713,111269,38459,63389,9041,99131,216371,1084913,16451,1015313,1098887,1005443,111827,19469,47657,42179,1021493,45341,15971,1073477,1028541,32117,1290533,15731,1006991,12377,37307,1035083,3384719,1030643,120737,39239,324809,1003301,24977,55337,91127,91079,121439,97499,57269,9437,99527,10427,1028837,200381,89561,119921,80777,132857,1043753,269,23027,1102253,284657,4421,10889,1057173,25997,129119,1070423,32369,51869,1031183,9419,463319,1087511,82037,16829,11351,14561,1481,29669,1002467,70841,1008887,1143503,1170243,1111913,1103177,1094441,1075931,80231,1621007,857,58367,4019,56099,115781,2789,46181,81971,555419,21059,78569,1106753,54581,133811,115301,85931,3,1009811,9767,7547,70487,5279,26951,6269,4049,251609,7211,32141,599,155849,148199,186161,8009,47057,28547,2101977,42569,1004507,1007717,1015271,1008707,104231,4271,43319,1051593,1061681,2003709,113717,51767,113621,11489,1011437,17909,116687,1003691,22109,414107,1444463,650759,11057,122867,60917,42407,1069143,1008641,3167,3119,4157,1034513,121349,23561,1015907,659,356819,1004903,122147,1086257,1009103,1281641,1010093,6791,62129])]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks16_1_ok :
    blocks16_1.all (blockOK 18754138368948988005 181 survivors16) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem blocks16_1_transition :
    StageTransition 18754138368948988005 181 survivors16 (blocks16_1.map Prod.fst) :=
  transitionOfBlocks (by decide) (by decide) blocks16_1_ok

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def parents16 : List ℕ :=
  ((blocks16_0.map Prod.fst) ++ (blocks16_1.map Prod.fst))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents16_align : parents16 = survivors15 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem parents16_step :
    StageTransition 18754138368948988005 181 survivors16 parents16 :=
  (transitionAppend blocks16_0_transition blocks16_1_transition)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom16 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 18754138368948988005 ∈ survivors15) : Covered m := by
  rw [← parents16_align] at hm
  rcases parents16_step m he hc hm with h | h
  · exact h
  · simp [survivors16] at h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom15 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 307444891294245705 ∈ survivors14) : Covered m := by
  rw [← parents15_align] at hm
  rcases parents15_step m he hc hm with h | h
  · exact h
  · exact coveredFrom16 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom14 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 6541380665835015 ∈ survivors13) : Covered m := by
  rw [← parents14_align] at hm
  rcases parents14_step m he hc hm with h | h
  · exact h
  · exact coveredFrom15 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom13 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 152125131763605 ∈ survivors12) : Covered m := by
  rw [← parents13_align] at hm
  rcases parents13_step m he hc hm with h | h
  · exact h
  · exact coveredFrom14 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom12 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 3710369067405 ∈ survivors11) : Covered m := by
  rw [← parents12_align] at hm
  rcases parents12_step m he hc hm with h | h
  · exact h
  · exact coveredFrom13 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom11 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 100280245065 ∈ survivors10) : Covered m := by
  rw [← parents11_align] at hm
  rcases parents11_step m he hc hm with h | h
  · exact h
  · exact coveredFrom12 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom10 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 3234846615 ∈ survivors9) : Covered m := by
  rw [← parents10_align] at hm
  rcases parents10_step m he hc hm with h | h
  · exact h
  · exact coveredFrom11 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom9 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 111546435 ∈ survivors8) : Covered m := by
  rw [← parents9_align] at hm
  rcases parents9_step m he hc hm with h | h
  · exact h
  · exact coveredFrom10 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom8 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 4849845 ∈ survivors7) : Covered m := by
  rw [← parents8_align] at hm
  rcases parents8_step m he hc hm with h | h
  · exact h
  · exact coveredFrom9 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom7 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 255255 ∈ survivors6) : Covered m := by
  rw [← parents7_align] at hm
  rcases parents7_step m he hc hm with h | h
  · exact h
  · exact coveredFrom8 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom6 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 15015 ∈ survivors5) : Covered m := by
  rw [← parents6_align] at hm
  rcases parents6_step m he hc hm with h | h
  · exact h
  · exact coveredFrom7 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom5 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 1155 ∈ survivors4) : Covered m := by
  rw [← parents5_align] at hm
  rcases parents5_step m he hc hm with h | h
  · exact h
  · exact coveredFrom6 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom4 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 105 ∈ survivors3) : Covered m := by
  rw [← parents4_align] at hm
  rcases parents4_step m he hc hm with h | h
  · exact h
  · exact coveredFrom5 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom3 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 15 ∈ survivors2) : Covered m := by
  rw [← parents3_align] at hm
  rcases parents3_step m he hc hm with h | h
  · exact h
  · exact coveredFrom4 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom2 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 3 ∈ survivors1) : Covered m := by
  rw [← parents2_align] at hm
  rcases parents2_step m he hc hm with h | h
  · exact h
  · exact coveredFrom3 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coveredFrom1 (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m)
    (hm : m % 1 ∈ survivors0) : Covered m := by
  rw [← parents1_align] at hm
  rcases parents1_step m he hc hm with h | h
  · exact h
  · exact coveredFrom2 m he hc h

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cover (m : ℕ) (he : m % 2 = 0) (hc : 5000 < m) :
    ∃ p n : ℕ, p.Prime ∧ (p + 4*n + 2).Prime ∧ p % 2 = 1 ∧ p + 4*n + 2 + 491 < m ∧
      ∀ j ≤ n, ∀ e ∈ ([0,10,34,100,310] : List ℕ),
        ∃ d : ℕ, d.Prime ∧ d ≤ 181 ∧ m % d = (p + 4*j + e) % d :=
  coveredFrom1 m he hc (by simp [survivors0, Nat.mod_one])

end A025043CoverSmall

theorem OMA.solution : type_of% @OMA.S_oeis_a025043.main := by
  apply OMA.S_oeis_a025043.finish_from_certificates 5000
  · intro T hT m hmb he hm
    exact OMA.S_oeis_a025043.prefix_even hT
      (fun n hn hnt hne => OMA.S_oeis_a025043.small_even hT hn hne hnt)
      (OMA.S_oeis_a025043.small_known_evens hT) hm he (by omega)
  · exact A025043CoverSmall.cover
