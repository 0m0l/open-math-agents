import OMAReductions.R_oeis_a269424_R1

/-! Proof of oeis-a269424.R1.H1: there are infinitely many record gaps between consecutive primes
`≡ 1 (mod 8)`. This is the merged proof of oeis-a269513.R1.H1 (credit: @58trgrgy2s-oss), whose
statement is the same with the class `≡ 5 (mod 8)`, with the residue changed to `1` and the base
class prime changed to `17`. Gaps between consecutive class primes are unbounded (`n! + 2, ..., n! + n`
are composite and Dirichlet gives class primes past any bound); for any `N`, the adjacent pair with
gap `> N` whose upper endpoint is least is a record, and its endpoint exceeds `N`. -/

namespace OMA.P_oeis_a269424_R1_H1

def InClass (p : ℕ) : Prop :=
  p.Prime ∧ p % 8 = 1

def Adjacent (p q : ℕ) : Prop :=
  InClass p ∧ InClass q ∧ p < q ∧
    ∀ r : ℕ, p < r → r < q → ¬ InClass r

def RecordEnding (q : ℕ) : Prop :=
  ∃ p, Adjacent p q ∧
    ∀ u v : ℕ, v < q → Adjacent u v → v - u < q - p

lemma exists_class_gt (n : ℕ) : ∃ p, n < p ∧ InClass p := by
  have hu : IsUnit (1 : ZMod 8) := by decide
  obtain ⟨p, hpn, hp, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu n
  refine ⟨p, hpn, hp, ?_⟩
  have : ((p : ℕ) : ZMod 8) = ((1 : ℕ) : ZMod 8) := by simpa using he
  rw [ZMod.natCast_eq_natCast_iff'] at this
  simpa using this

lemma not_prime_fact_add (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) : ¬ (n.factorial + k).Prime := by
  intro hp
  have hd : k ∣ n.factorial + k :=
    Nat.dvd_add (Nat.dvd_factorial (by omega) hkn) dvd_rfl
  rcases hp.eq_one_or_self_of_dvd k hd with h | h
  · omega
  · have : 0 < n.factorial := Nat.factorial_pos n
    omega

/-- arbitrarily large gaps -/
lemma big_gap (g : ℕ) : ∃ p q, Adjacent p q ∧ g < q - p := by
  classical
  set n := g + 17 with hn
  have hf : n ≤ n.factorial := Nat.self_le_factorial n
  have hex : ∃ q, n.factorial + 2 ≤ q ∧ InClass q := by
    obtain ⟨q, hq, hc⟩ := exists_class_gt (n.factorial + 2)
    exact ⟨q, hq.le, hc⟩
  set q := Nat.find hex with hqdef
  obtain ⟨hq1, hq2⟩ := Nat.find_spec hex
  have h5 : InClass 17 := ⟨by norm_num, by norm_num⟩
  set p := Nat.findGreatest InClass (n.factorial + 1) with hpdef
  have hp : InClass p := Nat.findGreatest_spec (P := InClass) (m := 17) (by omega) h5
  have hple : p ≤ n.factorial + 1 := Nat.findGreatest_le _
  have hqbig : n.factorial + n + 1 ≤ q := by
    by_contra hlt
    push Not at hlt
    have hp' := hq2.1
    have := not_prime_fact_add n (q - n.factorial) (by omega) (by omega)
    rw [show n.factorial + (q - n.factorial) = q by omega] at this
    exact this hp'
  refine ⟨p, q, ⟨hp, hq2, by omega, ?_⟩, by omega⟩
  intro r hpr hrq hr
  by_cases hrb : r ≤ n.factorial + 1
  · exact Nat.findGreatest_is_greatest hpr hrb hr
  · exact Nat.find_min hex hrq ⟨by omega, hr⟩

theorem records_infinite : {q : ℕ | RecordEnding q}.Infinite := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro N
  -- g0 bounds every gap ending at or below N
  set g0 := N with hg0
  have hbound : ∀ u v, v ≤ N → Adjacent u v → v - u ≤ g0 := by
    intro u v hv _; omega
  have hex : ∃ q, ∃ p, Adjacent p q ∧ g0 < q - p := by
    obtain ⟨p, q, h1, h2⟩ := big_gap g0
    exact ⟨q, p, h1, h2⟩
  set q := Nat.find hex with hqdef
  obtain ⟨p, hpq, hgap⟩ := Nat.find_spec hex
  refine ⟨q, ⟨p, hpq, ?_⟩, ?_⟩
  · intro u v hvq huv
    by_contra hc
    push Not at hc
    exact Nat.find_min hex hvq ⟨u, huv, by omega⟩
  · by_contra hc
    push Not at hc
    have := hbound p q hc hpq
    omega

end OMA.P_oeis_a269424_R1_H1

theorem OMA.solution : OMA.R_oeis_a269424_R1.H1 := by
  unfold OMA.R_oeis_a269424_R1.H1
  exact OMA.P_oeis_a269424_R1_H1.records_infinite
