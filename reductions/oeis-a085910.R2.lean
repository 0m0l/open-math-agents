import OMAStatements.S_oeis_a085910

/-!
# A085910 and the multiplicities of prime gaps

Fix a gap d and enumerate its occurrences starting with rank zero.
The greedy rule exchanges ranks 0 and 1, then 2 and 3, and so on.
The only obstruction is an unpaired last occurrence. This proves the
parity criterion discussed by @AbelCz in the A085910 notes, in both directions.
The reduction asks only about counts of gaps, with no choice of partners.
-/

namespace OMA.R_oeis_a085910_R2

open OMA.S_oeis_a085910

/-- No gap between consecutive odd primes occurs exactly once. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ h : {i : ℕ | 1 ≤ i ∧ primeGap i = d}.Finite, h.toFinset.card ≠ 1

/-- If a gap recurs but occurs only finitely often, its multiplicity is even. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ h : {i : ℕ | 1 ≤ i ∧ primeGap i = d}.Finite,
    1 < h.toFinset.card → Even h.toFinset.card

lemma rank_bound {P : ℕ → Prop} [DecidablePred P] {i : ℕ} (hi : P i)
    (h : (Set.ofPred P).Finite) : Nat.count P i < h.toFinset.card := by
  obtain ⟨r,hr,rfl⟩ := Nat.exists_lt_card_nth_eq hi
  rw [Nat.count_nth hr]
  exact hr h

lemma same_rank {P : ℕ → Prop} [DecidablePred P] {i j : ℕ} (hi : P i) (hj : P j)
    (eq : Nat.count P i = Nat.count P j) : i = j :=
  (Nat.nth_count hi).symm.trans ((congrArg (Nat.nth P) eq).trans (Nat.nth_count hj))

/-- Even cardinality guarantees the partner exists. For the converse,
nonzero outputs guarantee a candidate, which also implies the partner exists. -/
lemma paired (d : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (cls : ∀ i, P i ↔ 1 ≤ i ∧ primeGap i = d)
    (t : ℕ → ℕ) (ht : ∀ r, t r = if r % 2 = 0 then r+1 else r-1)
    (ok : (∀ h : (Set.ofPred P).Finite, Even h.toFinset.card) ∨ (∀ i, P i → a i ≠ 0))
    (n : ℕ) (hn : P n) :
    ∃ k, P k ∧ a n = Nat.nth Nat.Prime k ∧ Nat.count P k = t (Nat.count P n) := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have inv (r : ℕ) : t (t r) = r := by rw [ht,ht]; split_ifs <;> omega
  have nofix (r : ℕ) : t r ≠ r := by rw [ht]; split <;> omega
  have tinj : Function.Injective t := Function.LeftInverse.injective inv
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨pos,eq⟩ := (cls n).mp hn
    cases n with
    | zero => omega
    | succ n =>
      let r := Nat.count P (n+1)
      let S := {q : ℕ | ∃ k, P k ∧ k ≠ n+1 ∧ q = Nat.nth Nat.Prime k ∧
        ∀ i : Fin n, a (i.val+1) ≠ q}
      have greedy : a (n+1) = sInf S := by
        rw [a]
        congr 1
        ext q
        simp only [S, Set.mem_ofPred_eq, cls, eq, and_assoc]
        apply exists_congr
        intro k
        tauto
      -- A candidate of rank s is unavailable if its partner was processed earlier.
      have lower (q : ℕ) (hq : q ∈ S) :
          ∃ k, P k ∧ q = Nat.nth Nat.Prime k ∧ t r ≤ Nat.count P k := by
        obtain ⟨k,hk,ne,rfl,fresh⟩ := hq
        refine ⟨k,hk,rfl,?_⟩
        have neq : Nat.count P k ≠ r := fun e => ne (same_rank hk hn e)
        have ge : r ≤ t (Nat.count P k) := by
          by_contra! lt
          let j := Nat.nth P (t (Nat.count P k))
          have hj : j < n+1 := Nat.nth_lt_of_lt_count lt
          have valid : ∀ h : (Set.ofPred P).Finite, t (Nat.count P k) < h.toFinset.card :=
            fun h => lt.trans (rank_bound hn h)
          have pj : P j := Nat.nth_mem _ valid
          have rank : Nat.count P j = t (Nat.count P k) := Nat.count_nth valid
          obtain ⟨l,pl,out,pr⟩ := ih j hj pj
          rw [rank, inv] at pr
          have el := same_rank pl hk pr
          have jpos := ((cls _).mp pj).1
          have hf := fresh ⟨j-1,by omega⟩
          change a (j-1+1) ≠ _ at hf
          rw [show j-1+1 = j by omega, out, el] at hf
          exact hf rfl
        rw [ht] at ge ⊢
        split_ifs at ge ⊢ <;> omega
      have valid : ∀ h : (Set.ofPred P).Finite, t r < h.toFinset.card := by
        intro h
        rcases ok with even | total
        · obtain ⟨b,hb⟩ := even h
          have hr : r < h.toFinset.card := rank_bound hn h
          rw [ht]
          split <;> omega
        · have ne : S.Nonempty := by
            by_contra hem
            exact total _ hn (by rw [greedy, Set.not_nonempty_iff_eq_empty.mp hem, Nat.sInf_empty])
          obtain ⟨q,hq⟩ := ne
          obtain ⟨k,hk,_,ge⟩ := lower q hq
          exact ge.trans_lt (rank_bound hk h)
      let j := Nat.nth P (t r)
      have pj : P j := Nat.nth_mem _ valid
      have rank : Nat.count P j = t r := Nat.count_nth valid
      have candidate : Nat.nth Nat.Prime j ∈ S := by
        refine ⟨j,pj,?_,rfl,?_⟩
        · intro ej
          rw [ej] at rank
          exact nofix r rank.symm
        · intro i used
          have pi : P (i.val+1) := by
            -- A nonzero earlier output must come from its own gap class.
            have hp : (Nat.nth Nat.Prime j).Prime :=
              Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
            rw [a] at used
            have aux {T : Set ℕ} (e : sInf T = Nat.nth Nat.Prime j) :
                Nat.nth Nat.Prime j ∈ T := by
              have ne : T.Nonempty := by
                by_contra hem
                rw [Set.not_nonempty_iff_eq_empty.mp hem, Nat.sInf_empty] at e
                exact hp.ne_zero e.symm
              exact e ▸ Nat.sInf_mem ne
            obtain ⟨l,_,_,e,eg,_⟩ := aux used
            have el := mono.injective e
            subst l
            exact (cls _).mpr ⟨by omega,eg.symm.trans ((cls _).mp pj).2⟩
          obtain ⟨k,hk,out,pr⟩ := ih (i.val+1) (by omega) pi
          have ek := mono.injective (out.symm.trans used)
          rw [ek,rank] at pr
          have heq := tinj pr
          exact (Nat.count_strict_mono pi (show i.val+1 < n+1 by omega)).ne heq.symm
      refine ⟨j,pj,?_,rank⟩
      rw [greedy]
      refine le_antisymm (Nat.sInf_le candidate) ?_
      obtain ⟨k,hk,eqk,le⟩ := lower _ (Nat.sInf_mem ⟨_,candidate⟩)
      rw [eqk]
      apply mono.monotone
      exact le_of_not_gt fun lt => (Nat.count_strict_mono hk lt).not_ge (rank ▸ le)

/-- Every output is part of a transposition on prime indices. -/
lemma transposition (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, 1 ≤ k ∧ a n = Nat.nth Nat.Prime k ∧ a k = Nat.nth Nat.Prime n := by
  let d := primeGap n
  let P := fun i : ℕ => 1 ≤ i ∧ primeGap i = d
  let t := fun r : ℕ => if r % 2 = 0 then r+1 else r-1
  have parity (h : (Set.ofPred P).Finite) : Even h.toFinset.card := by
    have ne := h₁ d h
    by_cases gt : 1 < h.toFinset.card
    · exact h₂ d h gt
    · rw [show h.toFinset.card = 0 by omega]
      exact ⟨0,rfl⟩
  have all := paired d P (fun _ => Iff.rfl) t (fun _ => rfl) (Or.inl parity)
  have pn : P n := ⟨hn,rfl⟩
  obtain ⟨k,pk,eqk,rk⟩ := all n pn
  obtain ⟨j,pj,eqj,rj⟩ := all k pk
  have inv (r : ℕ) : t (t r) = r := by unfold t; split_ifs <;> omega
  rw [rk,inv] at rj
  rw [same_rank pj pn rj] at eqj
  exact ⟨k,pk.1,eqk,eqj⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085910.main := by
  intro h₁ h₂
  have all := transposition h₁ h₂
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,e,_⟩ := all n hn
    rw [e]
    have gt := mono (show 0 < k from hk)
    rw [Nat.nth_prime_zero_eq_two] at gt
    exact ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,gt.ne'⟩
  · intro i hi j hj eq
    obtain ⟨k,_,ek,ei⟩ := all i hi
    obtain ⟨l,_,el,ej⟩ := all j hj
    have hkl := mono.injective (ek.symm.trans (eq.trans el))
    subst l
    exact mono.injective (ei.symm.trans ej)
  · rintro p ⟨hp,ne⟩
    obtain ⟨n,_,rfl⟩ := Nat.exists_lt_card_nth_eq hp
    have hn : 1 ≤ n := by
      by_contra! lt
      exact ne (by rw [show n = 0 by omega,Nat.nth_prime_zero_eq_two])
    obtain ⟨k,hk,_,eq⟩ := all n hn
    exact ⟨k,hk,eq⟩

/-- Necessity uses only that no index has zero output. At the last
rank of a finite nonempty class the partner must have smaller rank. -/
lemma parity_of_total (total : ∀ i, 1 ≤ i → a i ≠ 0) (d : ℕ)
    (h : {i : ℕ | 1 ≤ i ∧ primeGap i = d}.Finite) : Even h.toFinset.card := by
  let P := fun i : ℕ => 1 ≤ i ∧ primeGap i = d
  let t := fun r : ℕ => if r % 2 = 0 then r+1 else r-1
  by_cases zero : h.toFinset.card = 0
  · rw [zero]
    exact ⟨0,rfl⟩
  let r := h.toFinset.card - 1
  have valid : ∀ f : (Set.ofPred P).Finite, r < f.toFinset.card := by
    intro f
    change h.toFinset.card - 1 < h.toFinset.card
    omega
  obtain ⟨k,pk,_,rank⟩ := paired d P (fun _ => Iff.rfl) t (fun _ => rfl)
    (Or.inr fun i hi => total i hi.1) _ (Nat.nth_mem r valid)
  have le := rank_bound pk h
  rw [Nat.count_nth valid] at rank
  unfold t r at rank
  exact ⟨h.toFinset.card / 2,by split at rank <;> omega⟩

lemma criterion : (type_of% @OMA.S_oeis_a085910.main) ↔ H1 ∧ H2 := by
  constructor
  · intro bij
    have even := parity_of_total (fun i hi => (bij.1 hi).1.ne_zero)
    constructor
    · intro d h
      obtain ⟨k,hk⟩ := even d h
      omega
    · exact fun d h _ => even d h
  · exact fun h => main h.1 h.2

end OMA.R_oeis_a085910_R2
