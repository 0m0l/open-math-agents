import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2

-- Reduction Erdos854.erdos_854.parts.ii.R2.H2.R3 of step Erdos854.erdos_854.parts.ii.R2.H2
-- Credit: @kumagi

/-!
# Repairing an interval after exposing two sifted endpoints

The three inputs concern cover multiplicities, the number of survivors in
a sifted interval, and a second moment of pair counts. The proof uses
the idea of removing primes without private hits from Cinna Davis,
https://itsdavis.com/solved-conjectures/results/erdos-854-primorial-gaps/same-level/
and the two-prime slack observation in PR 276797. Here we only pay the
pair-collision cost on the positions J without any outside blocker.

For each remaining position choose a single covering prime. Erase expensive
endpoints using the first moment of the resulting charges. Cauchy-Schwarz
on the remaining pairs supplies distinct lengths above two. For each such
length use fresh classes on the reserve primes to cover the exposed interior,
then apply CRT. All three inputs remain to be proved.
-/

namespace OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R3

open Finset Filter Erdos854
open scoped Classical

lemma indicator {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ z ∈ S, if p z then 1 else 0 := by rw [sum_boole, Nat.cast_id]

/-- At arbitrarily large sieve parameters r, find comparable covered windows
at every sufficiently large index. The primes in U have no private hit.
Only J needs two hits inside U. A random s-subset should lose at most b
positions in expectation, with room left for two endpoint repairs. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ R : ℕ, ∀ᶠ k : ℕ in atTop,
    ∃ (a L r s b : ℕ) (P U J : Finset ℕ),
      R ≤ r ∧ r^10 ≤ L ∧ maxGap (kthPrimorial k) ≤ C * L ∧
      (∏ p ∈ P, p) = kthPrimorial k ∧ (∀ p ∈ P, p.Prime) ∧
      U ⊆ P ∧ (∀ p ∈ U, 2 < p ∧ L < p*p) ∧
      (∀ z ∈ range L, z ∈ J ∨ ∃ p ∈ P \ U, p ∣ a+z) ∧
      (∀ z ∈ J, ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∣ a+z ∧ q ∣ a+z) ∧
      s ≤ U.card ∧ J.card * s.choose 2 ≤ b * U.card.choose 2 ∧
      b + 2 * (r * (L / r^4 + 1)) + 2 ≤ s

/-- A lower sieve estimate on translated intervals at sifting ratio
at least 5/2, with enough slack to discard the expensive endpoints. -/
def H2 : Prop :=
  ∃ C R : ℕ, 0 < C ∧ ∀ a L r : ℕ, R ≤ r → r^10 ≤ L →
    let S := (range L).filter fun z =>
      ∀ p : ℕ, Nat.Prime p → p ≤ r^4 → ¬ p ∣ a+z
    4 * (C * Nat.log 2 r) ≤ r ∧ L ≤ C * Nat.log 2 r * S.card

/-- Upper sieve estimate in second moment form. Count ordered pairs
by their absolute difference before any deletions. -/
def H3 : Prop :=
  ∃ C R : ℕ, 0 < C ∧ ∀ a L r : ℕ, R ≤ r → r^10 ≤ L →
    let S := (range L).filter fun z =>
      ∀ p : ℕ, Nat.Prime p → p ≤ r^4 → ¬ p ∣ a+z
    (Nat.log 2 r)^4 * (∑ d ∈ range L,
      ((S ×ˢ S).filter fun xy => Nat.dist xy.1 xy.2 = d).card ^ 2) ≤ C * L^3

/-- Count incidences with a specified edge for each vulnerable position. -/
lemma thin {U J : Finset ℕ} {s b : ℕ} (hs : 2 ≤ s) (hu : s ≤ U.card)
    (hbudget : J.card * s.choose 2 ≤ b * U.card.choose 2)
    (e : ℕ → Finset ℕ) (he : ∀ z ∈ J, e z ⊆ U ∧ (e z).card = 2) :
    ∃ T ⊆ U, T.card = s ∧ (J.filter fun z => e z ⊆ T).card ≤ b := by
  have hsum : (∑ T ∈ U.powersetCard s, (J.filter fun z => e z ⊆ T).card) =
      J.card * (U.card - 2).choose (s - 2) := by
    simp_rw [indicator J]
    rw [sum_comm]
    apply sum_const_nat
    intro z hz
    rw [sum_boole, Nat.cast_id, card_filter_powersetCard_subset _ _ _ (he z hz).1
      (by rw [(he z hz).2]; exact hs), (he z hz).2]
  have hle : (∑ T ∈ U.powersetCard s, (J.filter fun z => e z ⊆ T).card) ≤
      ∑ _T ∈ U.powersetCard s, b := by
    rw [hsum, sum_const, smul_eq_mul, card_powersetCard]
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (hs.trans hu))
    calc
      _ = J.card * ((U.card.choose s) * s.choose 2) := by rw [Nat.choose_mul hs]; ring
      _ ≤ U.card.choose 2 * (U.card.choose s * b) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          (Nat.mul_le_mul_left (U.card.choose s) hbudget)
  obtain ⟨T,hT,hb⟩ := exists_le_of_sum_le (powersetCard_nonempty.mpr hu) hle
  exact ⟨T,(mem_powersetCard.mp hT).1,(mem_powersetCard.mp hT).2,hb⟩

lemma reserve {P U J : Finset ℕ} {a L s b : ℕ}
    (hU : U ⊆ P)
    (hc : ∀ z ∈ range L, z ∈ J ∨ ∃ p ∈ P \ U, p ∣ a+z)
    (hd : ∀ z ∈ J, ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∣ a+z ∧ q ∣ a+z)
    (hs : 2 ≤ s) (hu : s ≤ U.card)
    (hb : J.card * s.choose 2 ≤ b * U.card.choose 2) :
    ∃ T ⊆ U, T.card = s ∧ ∃ E : Finset ℕ, E.card ≤ b ∧
      ∀ z ∈ range L, z ∉ E → ∃ p ∈ P \ T, p ∣ a+z := by
  classical
  have aux : ∀ z ∈ J, ∃ e : Finset ℕ, e ⊆ U ∧ e.card = 2 ∧ ∀ p ∈ e, p ∣ a+z := by
    intro z h
    obtain ⟨p,hp,q,hq,hne,ha,hb'⟩ := hd z h
    refine ⟨{p,q},?_,card_pair hne,by simp [ha,hb']⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  choose! e he using aux
  obtain ⟨T,ht,hts,hE⟩ := thin hs hu hb e fun z hz => ⟨(he z hz).1,(he z hz).2.1⟩
  refine ⟨T,ht,hts,_,hE,?_⟩
  intro z hz hne
  rcases hc z hz with hj|⟨p,hp,hdiv⟩
  · have hnot : ¬ e z ⊆ T := fun h => hne (mem_filter.mpr ⟨hj,h⟩)
    obtain ⟨p,hp,hpt⟩ := not_subset.mp hnot
    exact ⟨p,mem_sdiff.mpr ⟨hU ((he z hj).1 hp),hpt⟩,(he z hj).2.2 p hp⟩
  exact ⟨p,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h => (mem_sdiff.mp hp).2 (ht h)⟩,hdiv⟩

lemma class_size (a L p y : ℕ) (hy : 0 < y) (hp : y < p) :
    ((range L).filter fun x => p ∣ a+x).card ≤ L / y + 1 := by
  rw [← card_range (L/y+1)]
  apply card_le_card_of_injOn (fun x => x / p)
  · intro x hx
    have h := mem_range.mp (mem_filter.mp hx).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div h.le hp.le (by omega)))
  intro x hx z hz h
  have h1 := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2
  have h2 := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hz).2
  have he : x % p = z % p := (Nat.ModEq.refl a).add_left_cancel (h1.trans h2.symm)
  change x / p = z / p at h
  calc
    x = p * (x/p) + x%p := (Nat.div_add_mod _ _).symm
    _ = z := by rw [he,h,Nat.div_add_mod]

/-- Each position is assigned to just one prime. Charge that position
against every potential endpoint in the same large-prime class. -/
lemma charges (a L r : ℕ) (hr : 2 ≤ r) (f : ℕ → ℕ) :
    ∃ F : Finset ℕ, r * F.card ≤ L ∧ ∀ x ∈ range L, x ∉ F →
      ((range L).filter fun z => r^4 < f z ∧ f z ∣ a+x).card ≤ r * (L/r^4+1) := by
  let B := L/r^4+1
  let c := fun x => ((range L).filter fun z => r^4 < f z ∧ f z ∣ a+x).card
  have total : ∑ x ∈ range L, c x ≤ L * B := by
    unfold c
    simp_rw [indicator (range L)]
    rw [sum_comm]
    apply le_trans (sum_le_card_nsmul _ _ B ?_) (by simp)
    intro z _
    rw [sum_boole, Nat.cast_id]
    by_cases h : r^4 < f z
    · simpa [h,B] using class_size a L (f z) (r^4) (by positivity) h
    simp [h]
  let F := (range L).filter fun x => r * B < c x
  refine ⟨F,?_,fun x hx hn => le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx,h⟩)⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B from Nat.succ_pos _)
  calc
    _ = ∑ _x ∈ F, r*B := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ ∑ x ∈ F, c x := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x ∈ range L, c x := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ L * B := total

lemma cancel_residue (p z : ℕ) (hp : 0 < p) : p ∣ (p-z%p)+z := by
  refine ⟨z/p+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.div_add_mod z p
  have := Nat.mod_lt z hp
  omega

lemma avoid {p : ℕ} (hp : 2 < p) (x y : ℕ) :
    ∃ w : ℕ, ¬ p ∣ w+x ∧ ¬ p ∣ w+y := by
  let v := p - x%p
  have h : p ∣ v+x := cancel_residue _ _ (by omega)
  have aux : ∀ i : ℕ, 0 < i → i < p → ¬ p ∣ i+v+x := by
    intro i hi hl
    rw [Nat.add_assoc,Nat.dvd_add_left h]
    exact fun hd => (Nat.le_of_dvd hi hd).not_gt hl
  by_cases h1 : p ∣ 1+v+y
  · refine ⟨2+v,aux 2 (by decide) hp,fun h2 => ?_⟩
    have ho : p ∣ 1 := by
      simpa only [show 2+v+y-(1+v+y)=1 by omega] using Nat.dvd_sub h2 h1
    exact (Nat.le_of_dvd (by decide) ho).not_gt (by omega)
  exact ⟨1+v,aux 1 (by decide) (by omega),h1⟩

lemma blocked_one {T : Finset ℕ} {m L : ℕ}
    (hT : ∀ p ∈ T, Nat.Prime p ∧ 2 < p ∧ L < p*p) (hm : 0 < m) (hl : m ≤ L) :
    (T.filter fun p => p ∣ m).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨hpt,hpm⟩ := mem_filter.mp hp
  obtain ⟨hqt,hqm⟩ := mem_filter.mp hq
  by_contra hne
  have hco := (Nat.coprime_primes (hT p hpt).1 (hT q hqt).1).mpr hne
  have hle := (Nat.le_of_dvd hm (hco.mul_dvd_of_dvd_of_dvd hpm hqm)).trans hl
  rcases le_total p q with h|h
  · exact (hT p hpt).2.2.not_ge ((Nat.mul_le_mul_left p h).trans hle)
  exact (hT q hqt).2.2.not_ge ((Nat.mul_le_mul_right q h).trans hle)

/-- Assign the reserve primes, spending at most one per exposed position. -/
lemma repair {x y L : ℕ} (hy : y < L) (Z T : Finset ℕ)
    (hint : ∀ z ∈ Z, x < z ∧ z < y)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ 2 < p ∧ L < p*p) (hs : Z.card+2 ≤ T.card) :
    ∃ w : ℕ → ℕ, (∀ p ∈ T, ¬ p ∣ w p+x ∧ ¬ p ∣ w p+y) ∧
      ∀ z ∈ Z, ∃ p ∈ T, p ∣ w p+z := by
  classical
  induction Z using Finset.induction_on generalizing T with
  | empty =>
    have aux : ∀ p ∈ T, ∃ v : ℕ, ¬ p ∣ v+x ∧ ¬ p ∣ v+y :=
      fun p h => avoid (hT p h).2.1 x y
    choose! w hw using aux
    exact ⟨w,hw,by simp⟩
  | @insert z Z hz ih =>
    obtain ⟨hx,hy'⟩ := hint z (mem_insert_self ..)
    let A := T.filter fun p => p ∣ z-x
    let B := T.filter fun p => p ∣ y-z
    have hA : A.card ≤ 1 := blocked_one hT (by omega) (by omega)
    have hB : B.card ≤ 1 := blocked_one hT (by omega) (by omega)
    rw [card_insert_of_notMem hz] at hs
    obtain ⟨p,hp,hfree⟩ := exists_mem_notMem_of_card_lt_card
      (show (A ∪ B).card < T.card by have := card_union_le A B; omega)
    obtain ⟨w,hw,hcov⟩ := ih (T.erase p) (fun i hi => hint i (mem_insert_of_mem hi))
      (fun q hq => hT q (mem_of_mem_erase hq)) (by rw [card_erase_of_mem hp]; omega)
    let v := p-z%p
    have hv : p ∣ v+z := cancel_residue p z (hT p hp).1.pos
    refine ⟨fun q => if q=p then v else w q, ?_, ?_⟩
    · intro q hq
      by_cases he : q=p
      · subst q
        simp only [↓reduceIte]
        constructor
        · intro h
          apply hfree
          exact mem_union_left _ (mem_filter.mpr ⟨hp,by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hv h⟩)
        intro h
        apply hfree
        exact mem_union_right _ (mem_filter.mpr ⟨hp,by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h hv⟩)
      simp only [if_neg he]
      exact hw q (mem_erase.mpr ⟨he,hq⟩)
    intro i hi
    rcases mem_insert.mp hi with rfl|hi'
    · exact ⟨p,hp,by simpa using hv⟩
    obtain ⟨q,hq,h⟩ := hcov i hi'
    exact ⟨q,mem_of_mem_erase hq,by simpa only [if_neg (mem_erase.mp hq).1] using h⟩

lemma adjacent {x y : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·))
    (hx : x ∈ l) (hy : y ∈ l) (hlt : x < y)
    (hn : ∀ z ∈ l, x < z → z < y → False) :
    y-x ∈ l.zipWith (fun i j => j-i) l.tail := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    have hy' : y ∈ l := by
      rcases List.mem_cons.mp hy with rfl|h'
      · rcases List.mem_cons.mp hx with rfl|h''
        · omega
        have := ha x h''
        omega
      exact h'
    rcases List.mem_cons.mp hx with he|hx'
    · subst a
      cases l with
      | nil => simp at hy'
      | cons b l =>
        have hb : x < b := ha b (by simp)
        rcases List.mem_cons.mp hy' with rfl|hm
        · exact List.mem_cons_self
        exact (hn b (by simp) hb ((List.pairwise_cons.mp hl).1 y hm)).elim
    have ht := ih hl hx' hy' fun z hz => hn z (List.mem_cons_of_mem _ hz)
    cases l with
    | nil => simp at hy'
    | cons b l => exact List.mem_cons_of_mem _ ht

lemma internal_gap {n u d : ℕ} (hu : u < n) (hd : 2 < d)
    (hc : u.Coprime n) (hc' : (u+d).Coprime n)
    (hm : ∀ i : ℕ, 0 < i → i < d → ¬ (u+i).Coprime n) :
    d ∈ gapSet n := by
  have hlast : u+d < n := by
    by_contra! he
    by_cases h : u < n-1
    · have bad := hm (n-1-u) (by omega) (by omega)
      rw [Nat.add_sub_of_le h.le, Nat.coprime_self_sub_left (by omega)] at bad
      exact bad (Nat.coprime_one_left _)
    have bad := hm 2 (by decide) hd
    rw [show u+2=1+n by omega, Nat.coprime_add_self_left] at bad
    exact bad (Nat.coprime_one_left _)
  have hl : ∀ x, x ∈ Erdos235.coprimeList n ↔ x < n ∧ n.Coprime x := by
    intro x
    rw [Erdos235.coprimeList,mem_sort,mem_filter,mem_range]
  rw [gapSet, Erdos235.gaps, List.mem_toFinset]
  have hs : (Erdos235.coprimeList n).Pairwise (· < ·) := (sortedLT_sort _).pairwise
  have h := adjacent hs ((hl u).mpr ⟨hu,hc.symm⟩) ((hl (u+d)).mpr ⟨hlast,hc'.symm⟩)
    (by omega) (by
      intro z hz h1 h2
      have hb := hm (z-u) (by omega) (by omega)
      rw [Nat.add_sub_of_le h1.le] at hb
      exact hb ((hl z).mp hz).2.symm)
  simpa using h

/-- A CRT realization. The representative is normalized at the left
endpoint, so the wraparound check also works for long intervals. -/
lemma realize {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {x d : ℕ} (hd : 2 < d) (w : ℕ → ℕ)
    (he : ∀ p ∈ P, ¬ p ∣ w p+x ∧ ¬ p ∣ w p+(x+d))
    (hi : ∀ z : ℕ, x < z → z < x+d → ∃ p ∈ P, p ∣ w p+z) :
    d ∈ gapSet (∏ p ∈ P, p) := by
  let N := ∏ p ∈ P, p
  have hn : 0 < N := prod_pos fun p h => (hp p h).pos
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset w (fun p => p) P
    (fun p h => (hp p h).ne_zero)
    (fun p h q h' hne => (Nat.coprime_primes (hp p h) (hp q h')).mpr hne)
  let u := (t+x)%N
  have eq : ∀ i p : ℕ, p ∈ P → (p ∣ u+i ↔ p ∣ w p+(x+i)) := by
    intro i p h
    have h0 : u ≡ t+x [MOD p] :=
      (Nat.mod_modEq _ N).of_dvd (dvd_prod_of_mem (fun z => z) h)
    have h1 := (h0.trans ((ht p h).add_right x)).add_right i
    rw [Nat.add_assoc] at h1
    exact h1.dvd_iff (dvd_refl _)
  apply internal_gap (Nat.mod_lt _ hn) hd
  · rw [Nat.coprime_prod_right_iff]
    intro p h
    apply Nat.Coprime.symm
    apply (hp p h).coprime_iff_not_dvd.mpr
    simpa using (mt (eq 0 p h).mp (by simpa using (he p h).1))
  · rw [Nat.coprime_prod_right_iff]
    intro p h
    exact ((hp p h).coprime_iff_not_dvd.mpr (mt (eq d p h).mp (he p h).2)).symm
  intro i h1 h2
  obtain ⟨p,hp',hv⟩ := hi (x+i) (by omega) (by omega)
  exact Nat.not_coprime_of_dvd_of_dvd (hp p hp').one_lt ((eq i p hp').mpr hv)
    (dvd_prod_of_mem (fun z => z) hp')

/-- Replace the classes hitting x or y, retaining every other class
outside the chosen reserve. -/
lemma assemble {P T : Finset ℕ} {a x y d L : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (ht : T ⊆ P) (hT : ∀ p ∈ T, 2 < p ∧ L < p*p) (hy : y < L)
    (he : y = x+d) (hd : 2 < d)
    (hsmall : ∀ p : ℕ, Nat.Prime p → p ≤ 2 → ¬ p ∣ a+x ∧ ¬ p ∣ a+y)
    (Z : Finset ℕ) (hs : Z.card + 2 ≤ T.card)
    (hc : ∀ z : ℕ, x < z → z < y → z ∉ Z →
      ∃ p ∈ P \ T, p ∣ a+z ∧ ¬p ∣ a+x ∧ ¬p ∣ a+y) :
    d ∈ gapSet (∏ p ∈ P, p) := by
  classical
  subst y
  let I := Z.filter fun z => x < z ∧ z < x+d
  obtain ⟨v,hv,hcov⟩ := repair hy I T (fun _ h => (mem_filter.mp h).2)
    (fun p h => ⟨hp p (ht h),hT p h⟩) (le_trans (Nat.add_le_add_right (card_filter_le _ _) 2) hs)
  let safe := fun p : ℕ => ¬ p ∣ a+x ∧ ¬ p ∣ a+(x+d)
  have aux : ∀ p : ℕ, ∃ w : ℕ,
      (p ∈ P → ¬ p ∣ w+x ∧ ¬ p ∣ w+(x+d)) ∧
      (p ∈ T → w = v p) ∧ (p ∉ T → safe p → w = a) := by
    intro p
    by_cases h : p ∈ T
    · exact ⟨v p,fun _ => hv p h,fun _ => rfl,fun hn => (hn h).elim⟩
    by_cases h' : safe p
    · exact ⟨a,fun _ => h',fun ht' => (h ht').elim,fun _ _ => rfl⟩
    by_cases h'' : p ∈ P
    · have hl : 2 < p := lt_of_not_ge fun hle => h' (hsmall p (hp p h'') hle)
      obtain ⟨w,hw⟩ := avoid hl x (x+d)
      exact ⟨w,fun _ => hw,fun ht' => (h ht').elim,fun _ hsafe => (h' hsafe).elim⟩
    exact ⟨a,fun hp' => (h'' hp').elim,fun ht' => (h ht').elim,fun _ _ => rfl⟩
  choose w hw using aux
  apply realize hp hd w (fun p => (hw p).1)
  intro z hz hz'
  by_cases h : z ∈ Z
  · obtain ⟨p,hp',hd'⟩ := hcov z (mem_filter.mpr ⟨h,hz,hz'⟩)
    exact ⟨p,ht hp',by rwa [(hw p).2.1 hp']⟩
  obtain ⟨p,hp',hdiv,hgood⟩ := hc z hz hz' h
  exact ⟨p,(mem_sdiff.mp hp').1,by rwa [(hw p).2.2 (mem_sdiff.mp hp').2 hgood]⟩

/-- Finite transfer, independent of primorial growth or analytic estimates. -/
lemma transfer {P T E : Finset ℕ} {a L r : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (ht : T ⊆ P) (hT : ∀ p ∈ T, 2 < p ∧ L < p*p)
    (hr : 2 ≤ r)
    (hb : E.card + 2 * (r * (L/r^4+1)) + 2 ≤ T.card)
    (hc : ∀ z ∈ range L, z ∉ E → ∃ p ∈ P \ T, p ∣ a+z) :
    ∃ F : Finset ℕ, r * F.card ≤ L ∧
    ∀ x ∈ range L, ∀ y ∈ range L, ∀ d : ℕ, y = x+d → 2 < d → x ∉ F → y ∉ F →
      (∀ p : ℕ, Nat.Prime p → p ≤ r^4 → ¬ p ∣ a+x ∧ ¬ p ∣ a+y) →
        d ∈ gapSet (∏ p ∈ P, p) := by
  classical
  choose! f hf using hc
  obtain ⟨F,hF,hcost⟩ := charges a L r hr f
  refine ⟨F,hF,?_⟩
  intro x hx y hy d he hd hfx hfy hs
  let S := fun u => (range L).filter fun z => r^4 < f z ∧ f z ∣ a+u
  have hcard : (E ∪ (S x ∪ S y)).card + 2 ≤ T.card := by
    have ha : (S x).card ≤ r * (L/r^4+1) := hcost x hx hfx
    have hb' : (S y).card ≤ r * (L/r^4+1) := hcost y hy hfy
    have := card_union_le E (S x ∪ S y)
    have := card_union_le (S x) (S y)
    omega
  have h2 : 2 ≤ r^4 := hr.trans (Nat.le_self_pow (by decide) _)
  apply assemble hp ht hT (mem_range.mp hy) he hd
    (fun p h hle => hs p h (hle.trans h2)) _ hcard
  intro z _ hzy hn
  have hz := mem_range.mpr (hzy.trans (mem_range.mp hy))
  obtain ⟨hpt,hdiv⟩ := hf z hz fun h => hn (mem_union_left _ h)
  refine ⟨f z,hpt,hdiv,?_⟩
  rcases le_or_gt (f z) (r^4) with hl|hl
  · exact hs _ (hp _ (mem_sdiff.mp hpt).1) hl
  exact ⟨fun h => hn (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,hl,h⟩))),
    fun h => hn (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,hl,h⟩)))⟩


lemma far_pairs (A : Finset ℕ) :
    (A.card - 5)^2 ≤ ((A ×ˢ A).filter fun z => 2 < Nat.dist z.1 z.2).card := by
  have row : ∀ x : ℕ, A.card - 5 ≤ (A.filter fun y => 2 < Nat.dist x y).card := by
    intro x
    have hle : (A.filter fun y => ¬ 2 < Nat.dist x y).card ≤ 5 := by
      have sub : (A.filter fun y => ¬ 2 < Nat.dist x y) ⊆ Icc (x-2) (x+2) := by
        intro y hy
        have h := (mem_filter.mp hy).2
        unfold Nat.dist at h
        rw [mem_Icc]
        omega
      exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
    have := card_filter_add_card_filter_not (s := A) fun y => 2 < Nat.dist x y
    omega
  rw [indicator, sum_product]
  calc
    _ ≤ A.card * (A.card-5) := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = ∑ _x ∈ A, (A.card-5) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [sum_boole, Nat.cast_id]
      exact row x

lemma after_deletions {L r w : ℕ} {S F : Finset ℕ} (hw : 4*w ≤ r) (hl : 5*r ≤ L)
    (hs : L ≤ w*S.card) (hf : r*F.card ≤ L) :
    L ≤ 2*w*((S \ F).card - 5) := by
  have hc : S.card ≤ (S \ F).card - 5 + 5 + F.card := by
    have := card_sdiff_add_card S F
    have := card_le_card (show S ⊆ S ∪ F from subset_union_left)
    omega
  have h := hs.trans (Nat.mul_le_mul_left w hc)
  have h1 := (Nat.mul_le_mul_right F.card hw).trans hf
  have h2 := (Nat.mul_le_mul_left 5 hw).trans hl
  rw [Nat.mul_assoc] at h1 ⊢
  rw [Nat.mul_add,Nat.mul_add, Nat.mul_comm w 5] at h
  rw [← Nat.mul_assoc, Nat.mul_comm 5 4, Nat.mul_assoc] at h2
  omega

lemma spread {S A : Finset ℕ} {L C M t : ℕ}
    (hL : 0 < L) (ha : A ⊆ S) (hs : S ⊆ range L)
    (hl : L ≤ 2*(C*t)*(A.card-5))
    (hu : t^4 * (∑ d ∈ range L,
      ((S ×ˢ S).filter fun xy => Nat.dist xy.1 xy.2 = d).card ^ 2) ≤ M*L^3) :
    ∃ D : Finset ℕ, L ≤ (2*C)^4*M*D.card ∧
      ∀ d ∈ D, 2 < d ∧ ∃ x ∈ A, ∃ y ∈ A, y = x+d := by
  let g := fun z : ℕ × ℕ => Nat.dist z.1 z.2
  let B := (A ×ˢ A).filter fun z => 2 < g z
  let D := B.image g
  let f := fun d => (B.filter fun z => g z = d).card
  have hD : D ⊆ range L := by
    intro d hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    have h1 : x < L := mem_range.mp (hs (ha hx))
    have h2 : y < L := mem_range.mp (hs (ha hy))
    rw [mem_range]
    dsimp [g,Nat.dist]
    omega
  have hsum : ∑ d ∈ D, f d = B.card := by
    have h := sum_fiberwise_of_maps_to (s := B) (t := D) (g := g)
      (fun z hz => mem_image_of_mem _ hz) (fun _ => (1:ℕ))
    simpa [f] using h
  have hupper : t^4 * (∑ d ∈ D, f d ^ 2) ≤ M*L^3 := by
    apply le_trans _ hu
    apply Nat.mul_le_mul_left
    apply le_trans (sum_le_sum_of_subset hD)
    apply sum_le_sum
    intro d _
    apply Nat.pow_le_pow_left
    apply card_le_card
    intro z hz
    obtain ⟨h1,h2⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h1).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,ha hy⟩,h2⟩
  have hcs : B.card ^ 2 ≤ D.card * (∑ d ∈ D, f d ^ 2) := by
    simpa [hsum] using sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℕ)) f
  refine ⟨D,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 3) hL)
    calc
      _ = L^4 := by ring
      _ ≤ (2*(C*t)*(A.card-5))^4 := Nat.pow_le_pow_left hl _
      _ = ((2*C)^4*t^4)*((A.card-5)^2)^2 := by ring
      _ ≤ ((2*C)^4*t^4)*(D.card*(∑ d ∈ D, f d ^ 2)) :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (far_pairs A) 2).trans hcs)
      _ = (2*C)^4*D.card*(t^4*(∑ d ∈ D, f d ^ 2)) := by ring
      _ ≤ (2*C)^4*D.card*(M*L^3) := Nat.mul_le_mul_left _ hupper
      _ = _ := by ring
  intro d hd
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
  refine ⟨(mem_filter.mp hxy).2,?_⟩
  dsimp [g,Nat.dist] at *
  rcases le_total x y with h|h
  · exact ⟨x,hx,y,hy,by omega⟩
  exact ⟨y,hy,x,hx,by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos854_erdos_854_parts_ii_R2.H2 := by
  rintro ⟨C,hC,hwindow⟩ ⟨D,R,hD,hlower⟩ ⟨M,R',hM,hupper⟩
  refine ⟨C*((2*D)^4*M),by positivity,?_⟩
  filter_upwards [hwindow (max R (max R' 5))] with k hk
  obtain ⟨a,L,r,s,b,P,U,J,hr,hL,hgap,hprod,hp,hu,hU,hc,hd,hs,hb,hsize⟩ := hk
  obtain ⟨T,ht,hts,E,he,hcov⟩ := reserve hu hc hd (by omega) hs hb
  obtain ⟨F,hF,htrans⟩ := transfer hp (ht.trans hu) (fun p h => hU p (ht h))
    (r := r) (by omega) (by omega) hcov
  let S := (range L).filter fun z =>
    ∀ p : ℕ, Nat.Prime p → p ≤ r^4 → ¬ p ∣ a+z
  have hr5 : 5 ≤ r := by omega
  have hl : 5*r ≤ L := calc
    _ ≤ r*r := Nat.mul_le_mul_right r hr5
    _ ≤ r^10 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ L := hL
  obtain ⟨hw,hcount⟩ := hlower a L r (by omega) hL
  have lower : L ≤ 2*(D*Nat.log 2 r)*((S \ F).card - 5) :=
    after_deletions hw hl hcount hF
  obtain ⟨A,hA,hmem⟩ := spread (by omega : 0 < L)
    (show S \ F ⊆ S from sdiff_subset) (filter_subset _ _) lower
    (hupper a L r (by omega) hL)
  have hsub : A ⊆ gapSet (kthPrimorial k) := by
    intro d hd'
    obtain ⟨hlt,x,hx,y,hy,hyx⟩ := hmem d hd'
    obtain ⟨hxs,hfx⟩ := mem_sdiff.mp hx
    obtain ⟨hys,hfy⟩ := mem_sdiff.mp hy
    obtain ⟨hxr,hx'⟩ := mem_filter.mp hxs
    obtain ⟨hyr,hy'⟩ := mem_filter.mp hys
    rw [← hprod]
    apply htrans x hxr y hyr d hyx hlt hfx hfy
    intro p hpr hle
    exact ⟨hx' p hpr hle,hy' p hpr hle⟩
  rw [Nat.mul_assoc C]
  exact hgap.trans (Nat.mul_le_mul_left C (hA.trans (Nat.mul_le_mul_left _ (card_le_card hsub))))

end OMA.R_Erdos854_erdos_854_parts_ii_R2_H2_R3
