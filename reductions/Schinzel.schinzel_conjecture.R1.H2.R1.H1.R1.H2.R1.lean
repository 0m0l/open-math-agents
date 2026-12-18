import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1

/-!
# A single prime value for polynomials with rapidly decreasing coefficients

Translation by a large integer makes every coefficient below the leading
one exceed twice its successor. Indeed, as polynomials in the shift, two
successive coefficients have degrees differing by one. Independently, a
finite system of congruences makes the constant term avoid all primes up
to the degree. Larger primes need no condition in the normalized problem:
a primitive polynomial of smaller degree cannot vanish on the entire field.

The shift can exceed any prescribed threshold, so a single prime value
in the normalized class suffices.
-/

namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1

open Polynomial Filter

private lemma separated (h : ∀ g : ℤ[X], 0 < g.natDegree → 0 < g.leadingCoeff →
    ∀ᶠ a : ℕ in atTop, 0 < g.eval (a : ℤ)) (f : ℤ[X]) (hl : 0 < f.leadingCoeff) :
    ∀ᶠ a : ℕ in atTop, ∀ i ∈ Finset.range f.natDegree,
      2 * (taylor (a : ℤ) f).coeff (i + 1) < (taylor (a : ℤ) f).coeff i := by
  rw [eventually_all_finset]
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hlt : (C (2 : ℤ) * hasseDeriv (i + 1) f).natDegree < (hasseDeriv i f).natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [natDegree_hasseDeriv, natDegree_hasseDeriv]
    omega
  have hpos : 0 < (hasseDeriv i f).leadingCoeff := by
    rw [leadingCoeff, natDegree_hasseDeriv, hasseDeriv_coeff, Nat.sub_add_cancel hi'.le]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hi'.le) hl
  have hev := h (hasseDeriv i f - C (2 : ℤ) * hasseDeriv (i + 1) f)
    (by rw [natDegree_sub_eq_left_of_natDegree_lt hlt]; exact Nat.zero_lt_of_lt hlt)
    (by rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)]; exact hpos)
  filter_upwards [hev] with a ha
  simpa only [eval_sub, eval_mul, eval_C, sub_pos, taylor_coeff] using ha

private lemma avoid (f : ℤ[X]) (N : ℕ)
    (hadm : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) :
    ∃ a : ℕ, N ≤ a ∧ ∀ p : ℕ, p.Prime → p ≤ f.natDegree → ¬ (p : ℤ) ∣ f.eval (a : ℤ) := by
  let S := Nat.primesBelow (f.natDegree + 1)
  have hp : ∀ p ∈ S, Nat.Prime p := fun _ h => (Nat.mem_primesBelow.mp h).2
  choose! r hr using hadm
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r id S
    (fun p h => (hp p h).ne_zero)
    (fun p h q k hne => (Nat.coprime_primes (hp p h) (hp q k)).mpr hne)
  let D := ∏ p ∈ S, p
  have hD : 0 < D := Finset.prod_pos fun p h => (hp p h).pos
  refine ⟨b + N * D, (Nat.le_mul_of_pos_right N hD).trans (Nat.le_add_left _ _), ?_⟩
  intro p hprime hle hdvd
  have hmem : p ∈ S := Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hle, hprime⟩
  have hd : p ∣ D := Finset.dvd_prod_of_mem (fun x => x) hmem
  have he : b + N * D ≡ r p [MOD p] := by
    have hzero : N * D ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd N)
    simpa only [id_eq, add_zero] using (hb p hmem).add hzero
  have heval := dvd_trans he.dvd (sub_dvd_eval_sub (r p : ℤ) ((b + N * D : ℕ) : ℤ) f)
  exact hr p hprime (by simpa using dvd_add heval hdvd)

/-- Eventual positivity on the natural numbers. -/
def H1 : Prop :=
  ∀ g : ℤ[X], 0 < g.natDegree → 0 < g.leadingCoeff →
    ∀ᶠ a : ℕ in atTop, 0 < g.eval (a : ℤ)

/-- One prime value with a finite condition only on the constant term. -/
def H2 : Prop :=
  ∀ g : ℤ[X], 2 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
    (∀ i < g.natDegree, 2 * g.coeff (i + 1) < g.coeff i) →
    (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
    ∃ m q : ℕ, q.Prime ∧ g.eval (m : ℤ) = (q : ℤ)

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro hpos hone f hdeg hirr hl _ hadm N
  obtain ⟨M, hM⟩ := eventually_atTop.mp (separated hpos f hl)
  obtain ⟨a, ha, havoid⟩ := avoid f (max M N) hadm
  have ht : Irreducible (taylor (a : ℤ) f) :=
    (MulEquiv.irreducible_iff (taylorEquiv (a : ℤ))).mpr hirr
  obtain ⟨m, q, hq, he⟩ := hone (taylor (a : ℤ) f) (by rwa [natDegree_taylor]) ht
    (by rwa [leadingCoeff_taylor])
    (by
      rw [natDegree_taylor]
      exact fun i hi => hM a (le_of_max_le_left ha) i (Finset.mem_range.mpr hi))
    (by rwa [natDegree_taylor, taylor_coeff_zero])
  refine ⟨m + a, (le_of_max_le_right ha).trans (Nat.le_add_left _ _), q, hq, ?_⟩
  rw [taylor_eval] at he
  rwa [Nat.cast_add]

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1_H2_R1
