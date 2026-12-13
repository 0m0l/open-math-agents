import OMAStatements.S_oeis_a364678

/-!
# Finite search windows and fixed prime patterns between multiples

Fixing a value of the maximal admissible size gives an explicit finite
search interval for the modulus: iteratively omitting its sparsest residue
class at each small modulus and using the square-root bound for the totient
gives the uniform cutoff `2(m+1)^4`.

For any fixed modulus, infinitely many extremal prime intervals are
equivalent to infinitely many realizations of one fixed maximizing
admissible pattern. At all positive starting indices the full prime
offset set is admissible, so a realizing interval contains no extra primes.
-/
namespace OMA.R_oeis_a364678_R2
open Finset OMA.S_oeis_a364678

private def Good (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Ioo 0 n ∧ (∀ x ∈ S, Nat.Coprime x n) ∧ Admissible S

private def primeOffsets (n k : ℕ) : Finset ℕ :=
  (Ioo 0 n).filter (fun x => (n*k+x).Prime)

private theorem offsets_equiv (n k : ℕ) :
    (primeOffsets n k).card = ((Ioo (n*k) (n*(k+1))).filter Nat.Prime).card := by
  classical
  apply card_nbij' (fun x => n*k+x) (fun x => x-n*k)
  · intro x hx
    obtain ⟨hi,hp⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_Ioo.mp hi
    change n*k+x ∈ (Ioo (n*k) (n*(k+1))).filter Nat.Prime
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by rw [mul_add, mul_one]; omega⟩, hp⟩
  · intro x hx
    obtain ⟨hi,hp⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_Ioo.mp hi
    rw [mul_add,mul_one] at h2
    change x-n*k ∈ (Ioo 0 n).filter (fun y => (n*k+y).Prime)
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
      by rwa [show n*k+(x-n*k)=x by omega]⟩
  · intro x _
    change n*k+x-n*k=x
    omega
  · intro x hx
    have h := (mem_Ioo.mp (mem_filter.mp hx).1).1
    change n*k+(x-n*k)=x
    omega

private theorem good_offsets {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Good n (primeOffsets n k) := by
  have hspan : n ≤ n*k := by simpa only [mul_one] using Nat.mul_le_mul_left n hk
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨hi,hp⟩ := mem_filter.mp hx
    have h2 := (mem_Ioo.mp hi).2
    by_contra hnc
    obtain ⟨q,hq,hqx,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hqd : q ∣ n*k+x := dvd_add (dvd_mul_of_dvd_left hqn _) hqx
    rcases hp.eq_one_or_self_of_dvd q hqd with h | h
    · exact hq.ne_one h
    · have hle := Nat.le_of_dvd (by omega : 0<n) hqn
      have hpos := (mem_Ioo.mp hi).1
      omega
  · intro p hp
    by_cases h : p < n
    · let r := (p-(n*k)%p)%p
      refine ⟨r,Nat.mod_lt _ hp.pos,?_⟩
      intro x hx he
      have hp' := (mem_filter.mp hx).2
      have hxpos := (mem_Ioo.mp (filter_subset _ _ hx)).1
      have hmod : (n*k+x)%p=0 := by
        rw [Nat.add_mod,he]
        dsimp [r]
        have ht := Nat.mod_lt (n*k) hp.pos
        by_cases hz : (n*k)%p=0
        · simp [hz]
        · rw [Nat.mod_eq_of_lt (show p-(n*k)%p<p by omega),
            show (n*k)%p+(p-(n*k)%p)=p by omega, Nat.mod_self]
      rcases hp'.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with hh | hh
      · exact hp.ne_one hh
      · omega
    · refine ⟨0,hp.pos,?_⟩
      intro x hx
      have hi := mem_Ioo.mp (filter_subset _ _ hx)
      rw [Nat.mod_eq_of_lt (show x<p by omega)]
      omega

private theorem good_size_le {n : ℕ} {S : Finset ℕ} (hS : Good n S) : S.card ≤ a n := by
  unfold a
  apply le_csSup
  · refine ⟨(Ioo 0 n).card, ?_⟩
    rintro m ⟨T,ht,_,_,rfl⟩
    exact card_le_card ht
  · exact ⟨S,hS.1,hS.2.1,hS.2.2,rfl⟩

private theorem exists_maximizer (n : ℕ) : ∃ S, Good n S ∧ S.card = a n := by
  let U : Set ℕ := {m | ∃ T : Finset ℕ, T ⊆ Ioo 0 n ∧
    (∀ x ∈ T, Nat.Coprime x n) ∧ Admissible T ∧ T.card=m}
  have hne : U.Nonempty := by
    refine ⟨0,∅,empty_subset _,by simp,?_,card_empty⟩
    intro p hp
    exact ⟨0,hp.pos,by simp⟩
  have hbdd : BddAbove U := ⟨(Ioo 0 n).card,by
    rintro m ⟨T,ht,_,_,rfl⟩
    exact card_le_card ht⟩
  have hmem : sSup U ∈ U := Nat.sSup_mem hne hbdd
  obtain ⟨S,hs,hc,ha,hcard⟩ := hmem
  exact ⟨S,⟨hs,hc,ha⟩,hcard⟩

/-- A fixed maximizing pattern of prime offsets is enough; beyond the initial
interval it can never be accompanied by additional primes. -/
theorem max_pattern_suffices {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hS : Good n S) (hc : S.card = a n)
    (hi : Set.Infinite {k : ℕ | ∀ x ∈ S, (n*k+x).Prime}) :
    {k : ℕ | ((Ioo (n*k) (n*(k+1))).filter Nat.Prime).card = a n}.Infinite := by
  have hinf : Set.Infinite ({k : ℕ | ∀ x ∈ S, (n*k+x).Prime} \ {0}) :=
    hi.sdiff (Set.finite_singleton 0)
  refine hinf.mono ?_
  intro k hk
  have hk1 : 1 ≤ k := by
    have hh := hk.2
    simp only [Set.mem_singleton_iff] at hh
    omega
  have hsub : S ⊆ primeOffsets n k := fun x hx => mem_filter.mpr ⟨hS.1 hx,hk.1 x hx⟩
  have hlow := card_le_card hsub
  rw [hc] at hlow
  have hab := good_size_le (good_offsets hn hk1)
  have heq := offsets_equiv n k
  exact heq.symm.trans (le_antisymm hab hlow)

/-- An elementary square-root lower bound for the totient, with the factor
two needed only in the even case. -/
private theorem sq_totient (n : ℕ) : n ≤ (if 2 ∣ n then 2 else 1)*n.totient^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> decide
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    obtain ⟨m,hm⟩ := hpd
    have hm0 : 0 < m := by
      by_contra! h
      have : m=0 := by omega
      simp [this] at hm
      omega
    have hml : m < n := by
      rw [hm]
      nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ p-2 by have := hp.two_le; omega),
        Nat.sub_add_cancel hp.two_le]
    have hi := ih m hml
    rw [hm]
    by_cases hpm : p ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpm]
      have hd : (2 ∣ p*m) ↔ (2 ∣ m) := by
        rw [Nat.prime_two.dvd_mul]
        constructor
        · rintro (hp2 | hm2)
          · exact hp2.trans hpm
          · exact hm2
        · exact Or.inr
      simp only [hd]
      have hPP : p ≤ p*p := by nlinarith [hp.two_le]
      have hmul := Nat.mul_le_mul hPP hi
      simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpm]
      by_cases hp2 : p=2
      · rw [hp2] at hpm ⊢
        simp [hpm] at hi
        rw [if_pos (dvd_mul_right 2 m)]
        norm_num
        exact hi
      · have hn2 : ¬ 2 ∣ p := by
          intro hd
          exact hp2 ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
        have hd : (2 ∣ p*m) ↔ (2 ∣ m) := by rw [Nat.prime_two.dvd_mul]; simp [hn2]
        simp only [hd]
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hPP : p ≤ (p-1)*(p-1) := by
          have hh : 2 ≤ p-1 := by omega
          exact (by omega : p ≤ (p-1)*2).trans (Nat.mul_le_mul_left (p-1) hh)
        have hmul := Nat.mul_le_mul hPP hi
        simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Repeatedly omit a least-populated residue class. Even sieving at
every integer modulus up to t loses at most a factor t altogether. -/
private theorem thin (C : Finset ℕ) (t : ℕ) (ht : 1 ≤ t) :
    ∃ S ⊆ C, C.card ≤ t*S.card ∧
      ∀ q : ℕ, 2 ≤ q → q ≤ t → ∃ r < q, ∀ x ∈ S, x%q ≠ r := by
  classical
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases he : t=0
    · subst t
      exact ⟨C,Subset.rfl,by simp, fun q hq hqt => by omega⟩
    obtain ⟨T,hT,hTc,hTout⟩ := ih (by omega)
    let p := t+1
    have hp : 0<p := by dsimp [p]; omega
    have hh : T.card < (range p).card*(T.card/p+1) := by
      rw [card_range,mul_add,mul_one]
      have h := Nat.mod_add_div T.card p
      have hlt := Nat.mod_lt T.card hp
      omega
    obtain ⟨r,hr,hsmall⟩ := exists_card_fiber_lt_of_card_lt_mul
      (f := fun x : ℕ => x%p) hh
    let E := T.filter fun x => x%p=r
    let S := T \ E
    have hES : E ⊆ T := filter_subset _ _
    have hST : S ⊆ T := sdiff_subset
    have hpart : S.card+E.card=T.card := card_sdiff_add_card_eq_card hES
    have hE : p*E.card ≤ T.card := by
      exact (Nat.mul_le_mul_left p (show E.card≤T.card/p by
        change E.card < T.card/p+1 at hsmall
        omega)).trans (Nat.mul_div_le _ _)
    have hm : p*S.card+p*E.card=p*T.card := by rw [← mul_add,hpart]
    have hpT : p*T.card=t*T.card+T.card := by dsimp [p]; ring
    refine ⟨S,hST.trans hT,?_,?_⟩
    · change C.card ≤ p*S.card
      exact hTc.trans (by omega)
    · intro q hq hqt
      by_cases hhq : q ≤ t
      · obtain ⟨r',hr',hmiss⟩ := hTout q hq hhq
        exact ⟨r',hr',fun x hx => hmiss x (hST hx)⟩
      · have hqp : q=p := by dsimp [p]; omega
        subst q
        exact ⟨r,mem_range.mp hr,fun x hx heq =>
          (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hST hx,heq⟩)⟩

/-- The square of the desired size is enough in the totient. -/
theorem admissible_lower_square {m n : ℕ} (hm : 1 ≤ m) (hn : 1 < n)
    (hphi : m^2 ≤ n.totient) : m ≤ a n := by
  classical
  let C := (range n).filter (fun x => n.Coprime x)
  obtain ⟨T,hTC,ht,haw⟩ := thin C m hm
  have hmT : m ≤ T.card := by
    have hh : m*m ≤ m*T.card := by
      rw [pow_two, Nat.totient_eq_card_coprime] at hphi
      exact hphi.trans ht
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  obtain ⟨S,hST,hcard⟩ := exists_subset_card_eq hmT
  have hSC := hST.trans hTC
  rw [← hcard]
  apply good_size_le
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hi := mem_filter.mp (hSC hx)
    have h0 : 0 < x := by
      by_contra! h
      have hz : x=0 := by omega
      simpa [hz, hn.ne'] using hi.2
    exact mem_Ioo.mpr ⟨h0,mem_range.mp hi.1⟩
  · intro x hx
    exact (mem_filter.mp (hSC hx)).2.symm
  · intro p hp
    by_cases hpM : p ≤ m
    · obtain ⟨r,hr,hno⟩ := haw p hp.two_le hpM
      exact ⟨r,hr,fun x hx => hno x (hST hx)⟩
    · let rs := S.image fun x => x%p
      have hsub : rs ⊆ range p := by
        intro j hj
        obtain ⟨x,_,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (Nat.mod_lt _ hp.pos)
      have hlt : rs.card < (range p).card := by
        rw [card_range]
        exact card_image_le.trans_lt (by omega)
      have hs : rs ⊂ range p := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun he => (ne_of_lt hlt) (congrArg card he)⟩
      obtain ⟨j,hj,hno⟩ := exists_of_ssubset hs
      exact ⟨j,mem_range.mp hj, fun x hx he => hno (mem_image.mpr ⟨x,hx,he⟩)⟩

/-- If a(n) is not greater than m, then n is at most 2(m+1)^4. -/
theorem bounded_value {n m : ℕ} (h : a n ≤ m) : n ≤ 2*(m+1)^4 := by
  by_cases hn : n≤1
  · have hp : 1 ≤ (m+1)^4 := Nat.one_le_pow _ _ (by omega)
    omega
  · have hphi : n.totient < (m+1)^2 := by
      by_contra! hh
      have := admissible_lower_square (show 1 ≤ m+1 by omega) (show 1 < n by omega) hh
      omega
    have htot := sq_totient n
    have hp : (if 2 ∣ n then 2 else 1) ≤ 2 := by split_ifs <;> decide
    calc
      _ ≤ 2*((m+1)^2)^2 := htot.trans (Nat.mul_le_mul hp (Nat.pow_le_pow_left hphi.le 2))
      _ = _ := by ring

/-- Conversely, a finite family of candidate tuples cannot cover infinitely
many extremal intervals unless one fixed tuple occurs infinitely often. -/
theorem max_pattern_necessary {n : ℕ} (hn : 1 ≤ n)
    (hi : {k : ℕ | ((Ioo (n*k) (n*(k+1))).filter Nat.Prime).card = a n}.Infinite) :
    ∃ S, Good n S ∧ S.card = a n ∧
      {k : ℕ | ∀ x ∈ S, (n*k+x).Prime}.Infinite := by
  classical
  let patterns := (Ioo 0 n).powerset.filter (fun S => Good n S ∧ S.card=a n)
  let placements (S : Finset ℕ) : Set ℕ := {k | ∀ x ∈ S, (n*k+x).Prime}
  let all : Set ℕ := ⋃ S ∈ (patterns : Set (Finset ℕ)), placements S
  have hinf : all.Infinite := by
    refine (hi.sdiff (Set.finite_singleton 0)).mono ?_
    intro k hk
    have hkn : k≠0 := hk.2
    have hS := good_offsets hn (show 1≤k by omega)
    have hcard : (primeOffsets n k).card = a n := (offsets_equiv n k).trans hk.1
    refine Set.mem_iUnion.mpr ⟨primeOffsets n k, Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
    · exact mem_filter.mpr ⟨mem_powerset.mpr hS.1,hS,hcard⟩
    · intro x hx
      exact (mem_filter.mp hx).2
  by_contra! fail
  apply hinf
  refine patterns.finite_toSet.biUnion ?_
  intro S hS
  obtain ⟨_,hg,hc⟩ := mem_filter.mp hS
  exact fail S hg hc



/-- This modulus bound is proved for every putative occurrence. The residual
is finding at least one witness in the finite search window for each value. -/
def H1 : Prop := ∀ m : ℕ, ∃ n : ℕ, 1 ≤ n ∧
  n ≤ 2*(m+1)^4 ∧ a n = m

/-- A single maximizing tuple at each modulus has infinitely many simultaneous
prime realizations in that arithmetic progression. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ S, Good n S ∧ S.card = a n ∧
  {k : ℕ | ∀ x ∈ S, (n*k+x).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364678.main := by
  intro h₁ h₂
  constructor
  · intro m
    obtain ⟨n,hn,_,he⟩ := h₁ m
    exact ⟨n,hn,he⟩
  · intro n hn
    obtain ⟨S,hS,hc,hi⟩ := h₂ n hn
    exact max_pattern_suffices hn hS hc hi

/-- Both new formulations are exact, not merely sufficient conditions. -/
theorem exact_reduction : (H1 ∧ H2) ↔ (type_of% @OMA.S_oeis_a364678.main) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact main h₁ h₂
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro m
      obtain ⟨n,hn,he⟩ := h₁ m
      exact ⟨n,hn,bounded_value he.le,he⟩
    · intro n hn
      exact max_pattern_necessary hn (h₂ n hn)

/-- An admissible coprime pattern remains locally unobstructed after
placing it in intervals of multiples of the fixed modulus. -/
theorem affine_unobstructed {n : ℕ} {S : Finset ℕ} (hS : Good n S) :
    ∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ x ∈ S, ¬ p ∣ n*k+x := by
  intro p hp
  by_cases hpn : p ∣ n
  · refine ⟨0,?_⟩
    intro x hx hd
    apply Nat.Prime.not_coprime_iff_dvd.mpr (⟨p,hp,by simpa using hd,hpn⟩) (hS.2.1 x hx)
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨r,hrr,hr⟩ := hS.2.2 p hp
    let t : ZMod p := -((r : ℕ) : ZMod p) / (n : ZMod p)
    have hnz : (n : ZMod p) ≠ 0 := fun hz => hpn ((ZMod.natCast_eq_zero_iff n p).mp hz)
    refine ⟨t.val,?_⟩
    intro x hx hd
    have hz : ((n*t.val+x : ℕ) : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at hz
    have ht : (n : ZMod p)*t = -(r : ZMod p) := by
      unfold t
      field_simp
    rw [ht] at hz
    have hxr : (x : ZMod p)=(r : ZMod p) := by simpa using (eq_neg_of_add_eq_zero_right hz)
    exact hr x hx (by simpa only [Nat.mod_eq_of_lt hrr] using (ZMod.natCast_eq_natCast_iff' x r p).mp hxr)

/-- The usual simultaneous-prime prediction for unobstructed affine patterns
with a common step would imply the entire second component. -/
theorem pattern_from_affine_conjecture
    (assumeAffine : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ,
      (∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ x ∈ S, ¬ p ∣ n*k+x) →
      {k : ℕ | ∀ x ∈ S, (n*k+x).Prime}.Infinite) : H2 := by
  intro n hn
  obtain ⟨S,hS,hc⟩ := exists_maximizer n
  exact ⟨S,hS,hc,assumeAffine n hn S (affine_unobstructed hS)⟩

end OMA.R_oeis_a364678_R2
