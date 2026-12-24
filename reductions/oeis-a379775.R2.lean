import OMAStatements.S_oeis_a379775

/-!
# A379775 and reciprocal density

A permanently missed prime p forces all but finitely many primes q with
p dividing 2q-1 to be missed. These q have divergent reciprocal sum. Each
such q in turn removes a residue class from the primes that can occur late
in the sequence. A finite sieve thus reduces coverage to positive upper
relative density with reciprocal weights.

The periodicity construction and the first-candidate observation were
suggested in the A379775 team notes by @vovakirdan.
-/

namespace OMA.R_oeis_a379775_R2

open Finset Filter OMA.S_oeis_a379775

/-- A finite sieve estimate independent of the sequence. For each odd
prime q in S we exclude one reduced residue class modulo q. The bound
allows an additive constant depending on the entire finite set S. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 2 < q) → ∃ C : ℝ, ∀ n : ℕ,
    (∑ x ∈ (range n).filter (fun x => x.Prime ∧ ∀ q ∈ S, ¬q ∣ 2*x-1), 1 / (x : ℝ)) ≤
      C + (∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1))) *
        ∑ x ∈ (range n).filter Nat.Prime, 1 / (x : ℝ)

/-- Some positive proportion of the reciprocal mass of primes can be
captured by finite runs, with arbitrarily large additive surplus. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, ∃ n k : ℕ,
    C + δ * (∑ x ∈ (range n).filter Nat.Prime, 1 / (x : ℝ)) <
      ∑ x ∈ (range n).filter (fun x => x ∈ terms k), 1 / (x : ℝ)

/-- Euler's theorem produces a candidate with a cofactor congruent
to one modulo all the used odd primes. -/
lemma available (S : Finset ℕ) (x : ℕ) (hx : x.Prime) :
    ∃ k q : ℕ, q.Prime ∧ q ∣ 2 ^ k * (2*x-2) + 1 ∧ q ∉ S := by
  let m := 2*x-2
  let A := ∏ p ∈ S.filter (fun p => p.Prime ∧ p ≠ 2), p
  let M := (m+1)*A
  have hm : 0 < m := by have := hx.two_le; unfold m; omega
  have hA : 0 < A := prod_pos fun p h => (mem_filter.mp h).2.1.pos
  have hM : 0 < M := by unfold M; positivity
  have cp : Nat.Coprime 2 M := by
    apply Nat.Coprime.mul_right
    · apply Nat.prime_two.coprime_iff_not_dvd.mpr
      unfold m
      omega
    · refine Nat.Coprime.prod_right ?_
      intro p h
      obtain ⟨_,hp,ne⟩ := mem_filter.mp h
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun d =>
        ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm)
  let k := M.totient
  have hk : 0 < k := Nat.totient_pos.mpr hM
  have he : 1 < 2 ^ k := one_lt_pow₀ (by decide) hk.ne'
  have gt : m+1 < 2^k*m+1 := by nlinarith
  have h : m+1 ≡ 2^k*m+1 [MOD M] := by
    simpa only [one_mul] using (((Nat.ModEq.pow_totient cp).symm.mul_right m).add_right 1)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' gt.le).mp h
  have hu' : 0 < u := by
    by_contra! h0
    rw [show u = 0 by omega, mul_zero] at hu
    omega
  have fac : 2^k*m+1 = (m+1)*(A*u+1) := by
    rw [mul_add, mul_one, ← mul_assoc, ← show M = (m+1)*A from rfl, ← hu]
    omega
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show A*u+1 ≠ 1 by
    have : 0 < A*u := by positivity
    omega)
  have dvd : q ∣ 2^k*m+1 := by rw [fac]; exact dvd_mul_of_dvd_right dq _
  refine ⟨k,q,hq,dvd,?_⟩
  intro used
  have ne : q ≠ 2 := by
    intro eq
    have even : 2 ∣ 2^k*m := dvd_mul_of_dvd_left (dvd_pow (dvd_refl 2) hk.ne') _
    subst q
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right even).mp dvd)
  have da : q ∣ A := dvd_prod_of_mem (fun p : ℕ => p) (mem_filter.mpr ⟨used,hq,ne⟩)
  have dd : q ∣ A*u := dvd_mul_of_dvd_left da _
  exact hq.not_dvd_one ((Nat.dvd_add_right dd).mp dq)

lemma fresh (S : Finset ℕ) (x : ℕ) (hx : x.Prime) :
    (OMA.S_oeis_a379775.next S x).Prime ∧ OMA.S_oeis_a379775.next S x ∉ S := by
  let T := {k : ℕ | ∃ q, Nat.Prime q ∧ q ∣ 2^k*(2*x-2)+1 ∧ q ∉ S}
  have ne : T.Nonempty := available S x hx
  have ready : {p : ℕ | p.Prime ∧ p ∣ 2^(sInf T)*(2*x-2)+1 ∧ p ∉ S}.Nonempty :=
    Nat.sInf_mem ne
  exact ⟨(Nat.sInf_mem ready).1, (Nat.sInf_mem ready).2.2⟩

lemma step_eq (k : ℕ) : a (k+2) = OMA.S_oeis_a379775.next (terms k).toFinset (a (k+1)) := by
  change (terms (k+1)).getLastD 0 = _
  rw [terms, List.getLastD_concat]
  rfl

lemma in_terms (x k : ℕ) : x ∈ terms k ↔ ∃ j ≤ k, a (j+1) = x := by
  induction k with
  | zero => simp [terms, a, eq_comm]
  | succ k ih =>
    rw [terms, List.mem_append, ih, List.mem_singleton]
    change (∃ j ≤ k, a (j+1) = x) ∨ x = OMA.S_oeis_a379775.next (terms k).toFinset (a (k+1)) ↔ _
    rw [← step_eq]
    constructor
    · rintro (⟨j,hj,rfl⟩|rfl)
      · exact ⟨j,by omega,rfl⟩
      · exact ⟨k+1,le_rfl,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | lt
      · exact Or.inr rfl
      · exact Or.inl ⟨j,by omega,rfl⟩

lemma is_prime (k : ℕ) : (a (k+1)).Prime := by
  induction k with
  | zero => exact Nat.prime_two
  | succ k ih => rw [step_eq]; exact (fresh _ _ ih).1

lemma distinct : Function.Injective (fun k => a (k+1)) := by
  have h (i j : ℕ) (lt : i < j) (e : a (i+1) = a (j+1)) : False := by
    cases j with
    | zero => omega
    | succ j =>
      rw [step_eq] at e
      exact (fresh (terms j).toFinset _ (is_prime j)).2
        (List.mem_toFinset.mpr ((in_terms _ _).mpr ⟨i,by omega,e⟩))
  intro i j eq
  exact le_antisymm (le_of_not_gt fun g => h j i g eq.symm) (le_of_not_gt fun g => h i j g eq)

lemma successor_le (k p : ℕ) (hp : p.Prime) (hu : p ∉ Set.range (fun j => a (j+1)))
    (hd : p ∣ 2*a (k+1)-1) : a (k+2) ≤ p := by
  let x := a (k+1)
  let T := {j : ℕ | ∃ q, Nat.Prime q ∧ q ∣ 2^j*(2*x-2)+1 ∧ q ∉ (terms k).toFinset}
  have miss : p ∉ (terms k).toFinset := by
    intro h
    obtain ⟨j,_,hj⟩ := (in_terms _ _).mp (List.mem_toFinset.mp h)
    exact hu ⟨j,hj⟩
  have div : p ∣ 2^0*(2*x-2)+1 := by
    have hx : 2 ≤ x := (is_prime k).two_le
    rw [pow_zero, one_mul, show 2*x-2+1 = 2*x-1 by omega]
    exact hd
  have zero : sInf T = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈ T from ⟨p,hp,div,miss⟩))
  rw [step_eq]
  apply Nat.sInf_le (s := {q : ℕ | q.Prime ∧ q ∣ 2^(sInf T)*(2*x-2)+1 ∧ q ∉ (terms k).toFinset})
  exact ⟨hp, by rw [zero]; exact div, miss⟩

lemma avoidance (p : ℕ) (hp : p.Prime) (hu : p ∉ Set.range (fun j => a (j+1))) :
    ∀ᶠ x : ℕ in atTop, x ∈ Set.range (fun j => a (j+1)) → ¬p ∣ 2*x-1 := by
  have tend : Tendsto (fun k => a (k+1)) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using distinct.tendsto_cofinite
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tend.eventually (eventually_gt_atTop p))
  filter_upwards [eventually_gt_atTop ((range N).sup fun j => a (j+1))] with x hx
  rintro ⟨j,rfl⟩ hd
  have hj : N ≤ j := by
    by_contra! lt
    exact (not_lt.mpr (le_sup (f := fun i => a (i+1)) (mem_range.mpr lt))) hx
  exact (not_lt.mpr (successor_le j p hp hu hd)) (hN (j+1) (by omega))

lemma recip_union (S V : Finset ℕ) : (∑ x ∈ S ∪ V, 1 / (x : ℝ)) ≤
    (∑ x ∈ S, 1 / (x : ℝ)) + ∑ x ∈ V, 1 / (x : ℝ) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

/-- A bounded initial segment accounts for all exceptions. -/
lemma bound_sum (B : ℕ) (U V : Finset ℕ) (h : ∀ x ∈ U, B ≤ x → x ∈ V) :
    (∑ x ∈ U, 1 / (x : ℝ)) ≤
      (∑ x ∈ range B, 1 / (x : ℝ)) + ∑ x ∈ V, 1 / (x : ℝ) := by
  have sub : U ⊆ range B ∪ V := by
    intro x hx
    by_cases hb : x < B
    · exact mem_union_left _ (mem_range.mpr hb)
    · exact mem_union_right _ (h x hx (by omega))
  refine (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans ?_
  exact recip_union _ _

/-- Divergence of the reciprocal sum on primes. -/
lemma large_mass (C : ℝ) : ∃ n : ℕ, C < ∑ x ∈ (range n).filter Nat.Prime, 1 / (x : ℝ) := by
  by_contra! small
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := C) ?_ ?_
  · intro x
    exact Set.indicator_apply_nonneg fun _ => by positivity
  · intro n
    simpa only [sum_filter, Set.indicator, Set.mem_ofPred_eq] using small n

/-- A single missed prime yields finite sets of missed primes of arbitrarily
large reciprocal mass. Only the singleton case of the sieve is needed here. -/
lemma many_missing (sieve : H1) (p : ℕ) (hp : p.Prime) (hu : p ∉ Set.range (fun j => a (j+1)))
    (L : ℝ) : ∃ S : Finset ℕ, (∀ q ∈ S, (q.Prime ∧ 2 < q) ∧ q ∉ Set.range (fun j => a (j+1))) ∧
      L < ∑ q ∈ S, 1 / (q : ℝ) := by
  have h2 : p ≠ 2 := fun e => hu ⟨0,e.symm⟩
  have gt : 2 < p := by have := hp.two_le; omega
  obtain ⟨B,hB⟩ := eventually_atTop.mp (avoidance p hp hu)
  obtain ⟨C,hC⟩ := sieve {p} (by simpa using And.intro hp gt)
  let E : ℝ := ∑ x ∈ range (B+3), 1 / (x : ℝ)
  have pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) < p := by exact_mod_cast gt
    linarith
  obtain ⟨n,hn⟩ := large_mass ((L+E+C)/(1/((p : ℝ)-1)))
  rw [div_lt_iff₀ (by positivity)] at hn
  let U := (range n).filter Nat.Prime
  let S := U.filter fun q => B+3 ≤ q ∧ p ∣ 2*q-1
  refine ⟨S, ?_, ?_⟩
  · intro q hq
    obtain ⟨hm,ge,hd⟩ := mem_filter.mp hq
    exact ⟨⟨(mem_filter.mp hm).2,by omega⟩,fun h => hB q (by omega) h hd⟩
  let V := U.filter fun q => ¬p ∣ 2*q-1
  have h : (∑ x ∈ U, 1 / (x : ℝ)) ≤ E + ∑ x ∈ S ∪ V, 1 / (x : ℝ) := by
    apply bound_sum
    intro x hx ge
    by_cases he : p ∣ 2*x-1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ge,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,he⟩)
  have huv : (∑ x ∈ S ∪ V, 1 / (x : ℝ)) ≤
      (∑ x ∈ S, 1 / (x : ℝ)) + ∑ x ∈ V, 1 / (x : ℝ) :=
    recip_union _ _
  have hv : (∑ x ∈ V, 1 / (x : ℝ)) ≤ C + (1 - 1 / ((p : ℝ)-1)) *
      ∑ x ∈ U, 1 / (x : ℝ) := by
    simpa [V,U,filter_filter] using hC n
  change L + E + C < (∑ x ∈ U, 1 / (x : ℝ)) * _ at hn
  linarith only [h,huv,hv,hn]

lemma small_product (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q ∧ 2 < q) (δ : ℝ) (hd : 0 < δ)
    (mass : -Real.log δ < ∑ q ∈ S, 1 / (q : ℝ)) :
    (∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1))) < δ := by
  have bound : (∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1))) ≤ ∏ q ∈ S, Real.exp (-(1 / (q : ℝ))) := by
    apply Finset.prod_le_prod
    · intro q hq
      have gt : (2 : ℝ) < q := by exact_mod_cast (hs q hq).2
      exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
    · intro q hq
      have gt : (2 : ℝ) < q := by exact_mod_cast (hs q hq).2
      have he : 1 / (q : ℝ) ≤ 1 / ((q : ℝ)-1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      exact (show 1 - 1 / ((q : ℝ) - 1) ≤ -(1 / (q : ℝ)) + 1 by linarith).trans
        (Real.add_one_le_exp _)
  apply lt_of_le_of_lt bound
  rw [← Real.exp_sum, sum_neg_distrib]
  apply lt_of_lt_of_eq _ (Real.exp_log hd)
  apply Real.exp_lt_exp.mpr
  linarith

lemma covers (sieve : H1) (density : H2) (p : ℕ) (hp : p.Prime) :
    p ∈ Set.range (fun i => a (i+1)) := by
  by_contra hu
  obtain ⟨δ,hd,hdense⟩ := density
  obtain ⟨S,hs,mass⟩ := many_missing sieve p hp hu (-Real.log δ)
  have hq : ∀ q ∈ S, Nat.Prime q ∧ 2 < q := fun q h => (hs q h).1
  have shrink := small_product S hq δ hd mass
  obtain ⟨C,hC⟩ := sieve S hq
  have eventual : ∀ᶠ x : ℕ in atTop, ∀ q ∈ S,
      x ∈ Set.range (fun j => a (j+1)) → ¬q ∣ 2*x-1 := by
    rw [eventually_all_finset]
    exact fun q h => avoidance q (hq q h).1 (hs q h).2
  obtain ⟨B,hB⟩ := eventually_atTop.mp eventual
  obtain ⟨n,k,hk⟩ := hdense ((∑ x ∈ range B, 1 / (x : ℝ)) + C)
  have h := hC n
  have le := mul_le_mul_of_nonneg_right shrink.le (show 0 ≤
      ∑ x ∈ (range n).filter Nat.Prime, 1 / (x : ℝ) from sum_nonneg fun _ _ => by positivity)
  apply (not_le_of_gt hk)
  rw [add_assoc]
  refine le_trans (bound_sum B _ ((range n).filter (fun x => x.Prime ∧ ∀ q ∈ S, ¬q ∣ 2*x-1)) ?_)
    (add_le_add_right (h.trans (add_le_add_right le _)) _)
  intro x hx ge
  obtain ⟨lt,hm⟩ := mem_filter.mp hx
  obtain ⟨j,_,rfl⟩ := (in_terms x k).mp hm
  exact mem_filter.mpr ⟨lt,is_prime j,fun q hq' => hB _ ge q hq' ⟨j,rfl⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379775.main := by
  intro sieve density
  refine ⟨?_,?_,?_⟩
  · rintro (_ | n) hn
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact is_prime n
  · rintro (_ | n) hn (_ | m) hm eq
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact False.elim (Nat.not_succ_le_zero _ hm)
    · exact congrArg Nat.succ (distinct eq)
  · intro p hp
    obtain ⟨j,hj⟩ := covers sieve density p hp
    exact ⟨j+1,Nat.succ_pos _,hj⟩

end OMA.R_oeis_a379775_R2
