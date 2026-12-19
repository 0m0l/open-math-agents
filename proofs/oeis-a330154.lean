import OMAStatements.S_oeis_a330154

open OMA.S_oeis_a330154
open Finset

namespace OMA.P_oeis_a330154

theorem feasible (n : ℕ) (p : Fin n → ℕ) : ∃ v, admissible p v := by
  obtain ⟨a, ha⟩ := (Set.finite_range p).bddAbove
  obtain ⟨b, hb⟩ := (Set.finite_range (fun i : Fin n => target i (p i))).bddAbove
  let v := 2 * (a + b + n + 2)
  have hv : ¬Nat.Prime v := Nat.not_prime_mul (by decide) (by omega)
  have ht : target n v = n + v := if_neg hv
  refine ⟨v, by omega, fun h => (hv h).elim, ?_, by omega, ?_, ?_⟩
  · intro i
    have := ha (Set.mem_range_self i)
    omega
  · intro i
    have := hb (Set.mem_range_self i)
    omega
  · intro h
    rcases h.cases_head with h | ⟨c, ⟨hi, _⟩, _⟩ <;> omega

theorem good (n : ℕ) : admissible (fun i : Fin n => OMA.S_oeis_a330154.sequence i) (OMA.S_oeis_a330154.sequence n) := by
  rw [OMA.S_oeis_a330154.sequence.eq_def n]
  exact Nat.sInf_mem (feasible n _)

theorem greedy {n v : ℕ} (h : admissible (fun i : Fin n => OMA.S_oeis_a330154.sequence i) v) :
    OMA.S_oeis_a330154.sequence n ≤ v := by
  rw [OMA.S_oeis_a330154.sequence.eq_def n]
  exact Nat.sInf_le h

theorem inj : Function.Injective OMA.S_oeis_a330154.sequence := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((good j).2.2.1 ⟨i, hij⟩ h).elim
  · exact hij
  · exact ((good i).2.2.1 ⟨j, hij⟩ h.symm).elim

theorem large (k : ℕ) : ∃ T : ℕ, ∀ n ≥ T, k < OMA.S_oeis_a330154.sequence n := by
  have hf := (Set.finite_Iic k).preimage (f := OMA.S_oeis_a330154.sequence) inj.injOn
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b+1, fun n hn => ?_⟩
  by_contra! h
  have : n ≤ b := hb h
  omega

theorem tgtinj : Function.Injective (fun i => target i (OMA.S_oeis_a330154.sequence i)) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((good j).2.2.2.2.1 ⟨i, hij⟩ h).elim
  · exact hij
  · exact ((good i).2.2.2.2.1 ⟨j, hij⟩ h.symm).elim

theorem dead {n x : ℕ} (hx : n < x) :
    ¬Relation.ReflTransGen (earlierEdge (fun i : Fin n => OMA.S_oeis_a330154.sequence i)) x n := by
  intro h
  rcases h.cases_head with h | ⟨c, ⟨hi, _⟩, _⟩ <;> omega

theorem rootbound (T : ℕ)
    (hr : ∀ m ≥ T, ¬(OMA.S_oeis_a330154.sequence m).Prime → ∃ i < m, ¬(OMA.S_oeis_a330154.sequence i).Prime ∧ i + OMA.S_oeis_a330154.sequence i = m)
    (n : ℕ) :
    ((range n).filter (fun i => ¬(OMA.S_oeis_a330154.sequence i).Prime ∧ n ≤ i + OMA.S_oeis_a330154.sequence i)).card ≤ T := by
  classical
  let F := (range n).filter (fun i => ¬(OMA.S_oeis_a330154.sequence i).Prime)
  have hs := card_filter_add_card_filter_not (s := F) (fun i => T ≤ i)
  have ht := card_filter_add_card_filter_not (s := F) (fun i => n ≤ i + OMA.S_oeis_a330154.sequence i)
  have he : (F.filter (fun i => ¬ T ≤ i)).card ≤ T := by
    calc
      _ ≤ (range T).card := by
        apply card_le_card
        intro i hi
        simp only [mem_filter, mem_range, F] at hi ⊢
        omega
      _ = T := card_range T
  have hp : (F.filter (fun i => T ≤ i)).card ≤ (F.filter (fun i => ¬ n ≤ i + OMA.S_oeis_a330154.sequence i)).card := by
    have hroot : ∀ m ∈ F.filter (fun i => T ≤ i), ∃ i, i < m ∧ ¬(OMA.S_oeis_a330154.sequence i).Prime ∧ i + OMA.S_oeis_a330154.sequence i = m := by
      intro m hm
      simp only [mem_filter, mem_range, F] at hm
      exact hr m hm.2 hm.1.2
    choose f hf using hroot
    apply card_le_card_of_injective (f := fun m => (⟨f m m.property, by
      have h := hf m m.property
      have hm := m.property
      simp only [mem_filter, mem_range, F] at hm ⊢
      exact ⟨⟨by omega, h.2.1⟩, by omega⟩⟩ : ↥(F.filter (fun i => ¬ n ≤ i + OMA.S_oeis_a330154.sequence i))))
    intro a b hab
    have hab' := congrArg Subtype.val hab
    change f a a.property = f b b.property at hab'
    have ha := hf a a.property
    have hb := hf b b.property
    apply Subtype.ext
    rw [hab'] at ha
    omega
  have hEq : (F.filter (fun i => n ≤ i + OMA.S_oeis_a330154.sequence i)) =
      (range n).filter (fun i => ¬(OMA.S_oeis_a330154.sequence i).Prime ∧ n ≤ i + OMA.S_oeis_a330154.sequence i) := by
    ext i
    simp [F, and_assoc]
  rw [← hEq]
  omega

theorem impossible (T : ℕ)
    (hr : ∀ m ≥ T, ¬(OMA.S_oeis_a330154.sequence m).Prime → ∃ i < m, ¬(OMA.S_oeis_a330154.sequence i).Prime ∧ i + OMA.S_oeis_a330154.sequence i = m) : False := by
  classical
  let L := 4*T+4
  obtain ⟨K, hK⟩ := large L
  let F := fun n => (range n).filter (fun i => ¬(OMA.S_oeis_a330154.sequence i).Prime)
  have hblock (a : ℕ) (ha : K ≤ a) : (F (a+L)).card ≤ (F a).card + T := by
    have hsplit := card_filter_add_card_filter_not (s := F (a+L)) (fun i => i < a)
    have h1 : ((F (a+L)).filter (fun i => i < a)) = F a := by
      ext i
      simp only [F, mem_filter, mem_range]
      constructor
      · rintro ⟨⟨_, hp⟩, hi⟩
        exact ⟨hi, hp⟩
      · rintro ⟨hi, hp⟩
        exact ⟨⟨by omega, hp⟩, hi⟩
    have h2 : ((F (a+L)).filter (fun i => ¬ i < a)).card ≤ T := by
      refine le_trans (card_le_card ?_) (rootbound T hr (a+L))
      intro i hi
      simp only [F, mem_filter, mem_range] at hi ⊢
      have h := hK i (by omega)
      exact ⟨hi.1.1, hi.1.2, by omega⟩
    rw [h1] at hsplit
    omega
  have hcount (k : ℕ) : (F (K+L*k)).card ≤ K+T*k := by
    induction k with
    | zero =>
      simp only [mul_zero, add_zero]
      exact (card_filter_le _ _).trans_eq (card_range K)
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.mul_succ]
      have h := hblock (K+L*k) (by omega)
      omega
  let n := K+L*(K+1)
  have hprime : ((range n).filter (fun i => (OMA.S_oeis_a330154.sequence i).Prime)).card ≤ (n+1)/2+1 := by
    rw [← card_range ((n+1)/2+1)]
    apply card_le_card_of_injOn (fun i => (OMA.S_oeis_a330154.sequence i+1)/2)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range] at hi ⊢
      have := (good i).2.1 hi.2
      omega
    · intro i hi j hj h
      simp only [mem_coe, mem_filter, mem_range] at hi hj
      have hi' : OMA.S_oeis_a330154.sequence i % 2 = 0 → OMA.S_oeis_a330154.sequence i = 2 := fun h =>
        hi.2.even_iff.mp (Nat.even_iff.mpr h)
      have hj' : OMA.S_oeis_a330154.sequence j % 2 = 0 → OMA.S_oeis_a330154.sequence j = 2 := fun h =>
        hj.2.even_iff.mp (Nat.even_iff.mpr h)
      have := hi.2.two_le
      have := hj.2.two_le
      apply inj
      change (OMA.S_oeis_a330154.sequence i+1)/2 = (OMA.S_oeis_a330154.sequence j+1)/2 at h
      omega
  have hsum := card_filter_add_card_filter_not (s := range n) (fun i => (OMA.S_oeis_a330154.sequence i).Prime)
  have hc := hcount (K+1)
  change (F n).card ≤ K+T*(K+1) at hc
  change _ + (F n).card = _ at hsum
  rw [card_range] at hsum
  have hn : n = K+(4*T+4)*(K+1) := rfl
  have hbad : n ≤ 2*(K+T*(K+1))+3 := by omega
  nlinarith

end OMA.P_oeis_a330154

open OMA.P_oeis_a330154

theorem OMA.solution : type_of% @OMA.S_oeis_a330154.main := by
  refine ⟨inj, ?_⟩
  intro v hv
  by_contra! hm
  obtain ⟨B, hB⟩ := large v
  apply impossible (B+v+1)
  intro m hm' hmp
  by_contra! hroot
  let n := if v.Prime then m+v else m-v
  have hn : B ≤ n := by unfold n; split <;> omega
  have ht : target n v = m := by unfold target n; split <;> omega
  have had : admissible (fun i : Fin n => OMA.S_oeis_a330154.sequence i) v := by
    refine ⟨hv, ?_, fun i => hm i, by omega, ?_, ?_⟩
    · intro hp
      simp [n, hp]
    · intro i hi
      rw [ht] at hi
      change target (i : ℕ) (OMA.S_oeis_a330154.sequence i) = m at hi
      by_cases hp : (OMA.S_oeis_a330154.sequence i).Prime
      · have h := (good i).2.1 hp
        have he : target i (OMA.S_oeis_a330154.sequence i) = i - OMA.S_oeis_a330154.sequence i := if_pos hp
        rw [he] at hi
        have hb : v < OMA.S_oeis_a330154.sequence i := hB i (by omega)
        have hil := i.isLt
        unfold n at hil
        split at hil <;> omega
      · have he : target i (OMA.S_oeis_a330154.sequence i) = i + OMA.S_oeis_a330154.sequence i := if_neg hp
        rw [he] at hi
        have hpos := (good i).1
        exact hroot i (by omega) hp (by omega)
    · rw [ht]
      intro h
      rcases h.cases_head with he | ⟨c, ⟨hmi, hc⟩, hh⟩
      · unfold n at he
        split at he <;> omega
      · have hmv := hB m (by omega)
        have hct : target m (OMA.S_oeis_a330154.sequence m) = m + OMA.S_oeis_a330154.sequence m := if_neg hmp
        change target m (OMA.S_oeis_a330154.sequence m) = c at hc
        have hcn : n < c := by unfold n; split <;> omega
        exact dead hcn hh
  have := greedy had
  have := hB n hn
  omega
