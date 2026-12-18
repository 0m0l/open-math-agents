import OMAStatements.S_mo_481936

namespace OMA.S_mo_481936

open Finset
open scoped BigOperators

private theorem unit_expansion {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) :
    (∑ i, z i • unitCoeff i) = z := by
  ext j
  rw [Finset.sum_apply]
  simp [unitCoeff, Pi.smul_apply]

private theorem corner_span {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : AddSubgroup (ι → ℤ)) (h : ∀ i, unitCoeff i ∈ H) (z : ι → ℤ) : z ∈ H := by
  rw [← unit_expansion z]
  exact H.sum_mem fun i _ => H.zsmul_mem (h i) (z i)

private theorem edgeLattice_is_stabilizer {ι X : Type} [Fintype ι] [DecidableEq ι]
    [AddAction (ι → ℤ) X] (base : X) (rep : X → ι → ℤ) (hbase : rep base = 0)
    (hrep : ∀ x, rep x +ᵥ base = x) (z : ι → ℤ) :
    z ∈ edgeLattice rep ↔ z +ᵥ base = base := by
  let K : AddSubgroup (ι → ℤ) :=
    { carrier := {u | u +ᵥ base = base}
      zero_mem' := zero_vadd _ _
      add_mem' := by
        intro x y hx hy
        change x +ᵥ base = base at hx
        change y +ᵥ base = base at hy
        change (x+y) +ᵥ base = base
        rw [add_vadd, hy, hx]
      neg_mem' := by
        intro x hx
        change x +ᵥ base = base at hx
        change -x +ᵥ base = base
        calc
          -x +ᵥ base = -x +ᵥ (x +ᵥ base) := by rw [hx]
          _ = base := by rw [← add_vadd, neg_add_cancel, zero_vadd] }
  have hle : edgeLattice rep ≤ K := by
    apply (AddSubgroup.closure_le K).2
    rintro _ ⟨i, x, rfl⟩
    change (rep x + unitCoeff i - rep (unitCoeff i +ᵥ x)) +ᵥ base = base
    rw [show rep x + unitCoeff i - rep (unitCoeff i +ᵥ x) =
      -rep (unitCoeff i +ᵥ x) + (unitCoeff i + rep x) by abel]
    rw [add_vadd, add_vadd, hrep]
    let y := unitCoeff i +ᵥ x
    change -rep y +ᵥ y = base
    calc
      -rep y +ᵥ y = -rep y +ᵥ (rep y +ᵥ base) :=
        congrArg (fun q : X => -rep y +ᵥ q) (hrep y).symm
      _ = base := by rw [← add_vadd, neg_add_cancel, zero_vadd]

  let H := edgeLattice rep
  let invariant : AddSubgroup (ι → ℤ) :=
    { carrier := {u | ∀ x, rep x + u - rep (u +ᵥ x) ∈ H}
      zero_mem' := by
        intro x
        simp
      add_mem' := by
        intro a b ha hb x
        have ha' : rep (b +ᵥ x) + a - rep (a +ᵥ (b +ᵥ x)) ∈ H := ha (b +ᵥ x)
        have hb' : rep x + b - rep (b +ᵥ x) ∈ H := hb x
        change rep x + (a+b) - rep ((a+b) +ᵥ x) ∈ H
        rw [add_vadd, show rep x+(a+b)-rep (a +ᵥ (b +ᵥ x)) =
          (rep x+b-rep (b +ᵥ x))+(rep (b +ᵥ x)+a-rep (a +ᵥ (b +ᵥ x))) by abel]
        exact H.add_mem hb' ha'
      neg_mem' := by
        intro a ha x
        have ha' : rep (-a +ᵥ x) + a - rep (a +ᵥ (-a +ᵥ x)) ∈ H := ha (-a +ᵥ x)
        rw [← add_vadd, add_neg_cancel, zero_vadd] at ha'
        change rep x + (-a) - rep (-a +ᵥ x) ∈ H
        rw [show rep x + (-a) - rep (-a +ᵥ x) =
          -(rep (-a +ᵥ x) + a - rep x) by abel]
        exact H.neg_mem ha' }
  have hunit (i : ι) : unitCoeff i ∈ invariant := by
    intro x
    exact AddSubgroup.subset_closure ⟨i, x, rfl⟩
  constructor
  · intro hz
    exact hle hz
  · intro hz
    have hinv : ∀ x, rep x + z - rep (z +ᵥ x) ∈ H := corner_span invariant hunit z
    simpa [hz, hbase] using hinv base

private theorem orbit_iff {ι X : Type} [Fintype ι] [DecidableEq ι]
    [AddAction (ι → ℤ) X] (base : X) (rep : X → ι → ℤ) (hbase : rep base = 0)
    (hrep : ∀ x, rep x +ᵥ base = x) (x : X) (z : ι → ℤ) :
    z +ᵥ base = x ↔ z-rep x ∈ edgeLattice rep := by
  rw [edgeLattice_is_stabilizer base rep hbase hrep, sub_eq_add_neg, add_comm z, add_vadd]
  constructor
  · intro h
    rw [h]
    calc
      -rep x +ᵥ x = -rep x +ᵥ (rep x +ᵥ base) :=
        congrArg (fun q : X => -rep x +ᵥ q) (hrep x).symm
      _ = base := by rw [← add_vadd, neg_add_cancel, zero_vadd]
  · intro h
    calc
      z +ᵥ base = rep x +ᵥ (-rep x +ᵥ (z +ᵥ base)) := by
        rw [← add_vadd, add_neg_cancel, zero_vadd]
      _ = x := (congrArg (fun q : X => rep x +ᵥ q) h).trans (hrep x)

private theorem cost_letter {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι × Bool) :
    lengthCost (letter l) = 1 := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [lengthCost, letter, unitCoeff, Pi.neg_apply, apply_ite]

private theorem cost_add_le {ι : Type} [Fintype ι] (x y : ι → ℤ) :
    lengthCost (x+y) ≤ lengthCost x + lengthCost y := by
  unfold lengthCost
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le (x i) (y i)

private theorem cost_word {ι : Type} [Fintype ι] [DecidableEq ι] (w : List (ι × Bool)) :
    lengthCost (exponent w) ≤ w.length := by
  induction w with
  | nil => simp [exponent, lengthCost]
  | cons l w ih =>
    rw [exponent, List.length_cons]
    have h := cost_add_le (letter l) (exponent w)
    rw [cost_letter] at h
    omega

private theorem positive_word {ι : Type} [DecidableEq ι] (w : List (ι × Bool))
    (hw : ∀ l ∈ w, l.2 = true) (i : ι) : 0 ≤ exponent w i := by
  induction w with
  | nil => simp [exponent]
  | cons l w ih =>
    have hl := hw l (List.mem_cons_self)
    have ht := ih (fun a ha => hw a (List.mem_cons_of_mem l ha))
    rw [exponent, Pi.add_apply, letter, hl, if_pos rfl]
    exact add_nonneg (by unfold unitCoeff; split <;> decide) ht

private theorem exp_append {ι : Type} [DecidableEq ι] (u v : List (ι × Bool)) :
    exponent (u ++ v) = exponent u + exponent v := by
  induction u with
  | nil => simp [exponent]
  | cons l u ih => simp [exponent, ih, add_assoc]

private theorem exp_replicate {ι : Type} [DecidableEq ι] (l : ι × Bool) (n : ℕ) :
    exponent (List.replicate n l) = n • letter l := by
  induction n with
  | zero => simp [exponent]
  | succ n ih => rw [List.replicate_succ, exponent, ih, succ_nsmul, add_comm]

private def encodeOne {ι : Type} (i : ι) : ℤ → List (ι × Bool)
  | .ofNat n => List.replicate n (i, true)
  | .negSucc n => List.replicate (n+1) (i, false)

private theorem enc_one {ι : Type} [DecidableEq ι] (i : ι) (c : ℤ) :
    exponent (encodeOne i c) = c • unitCoeff i ∧ (encodeOne i c).length = c.natAbs ∧
      (0 ≤ c → ∀ l ∈ encodeOne i c, l.2 = true) := by
  cases c with
  | ofNat n =>
    simp [encodeOne, exp_replicate, letter]
  | negSucc n =>
    refine ⟨?_, by simp [encodeOne], fun h => by omega⟩
    have hn : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    rw [encodeOne, exp_replicate, hn, neg_zsmul, natCast_zsmul]
    simp [letter]

private theorem encode_set {ι : Type} [DecidableEq ι] (s : Finset ι) (z : ι → ℤ) :
    ∃ w : List (ι × Bool),
      exponent w = (fun i => if i ∈ s then z i else 0) ∧
      w.length = (∑ i ∈ s, (z i).natAbs) ∧
      ((∀ i ∈ s, 0 ≤ z i) → ∀ l ∈ w, l.2 = true) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by funext i; simp [exponent], by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨w, he, hl, hp⟩ := ih
    obtain ⟨hjval, hjlen, hjpos⟩ := enc_one j (z j)
    refine ⟨encodeOne j (z j) ++ w, ?_, ?_, ?_⟩
    · rw [exp_append, hjval, he]
      ext i
      by_cases hi : i = j
      · subst i
        change z j • unitCoeff j j + (if j ∈ s then z j else 0) =
          (if j ∈ insert j s then z j else 0)
        simp [unitCoeff, hj]
      · simp [unitCoeff, hi, Pi.add_apply]
    · simp [hj, hl, hjlen]
    · intro hpositive l hlmem
      rcases List.mem_append.mp hlmem with h | h
      · exact hjpos (hpositive j (mem_insert_self j s)) l h
      · exact hp (fun i hi => hpositive i (mem_insert_of_mem hi)) l h

private theorem encode_exp {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) :
    ∃ w : List (ι × Bool), exponent w = z ∧ w.length = lengthCost z ∧
      ((∀ i, 0 ≤ z i) → ∀ l ∈ w, l.2 = true) := by
  simpa [lengthCost] using encode_set univ z

private theorem signed_bound {ι : Type} [Fintype ι] (z : ι → ℤ) (L : ℕ) :
    lengthCost z ≤ L ↔ ∀ sigma : ι → Bool, signCost sigma z ≤ (L : ℤ) := by
  have hsum : (lengthCost z : ℤ) = ∑ i, ((z i).natAbs : ℤ) := by
    simp [lengthCost, Nat.cast_sum]
  constructor
  · intro h sigma
    have hcast : (lengthCost z : ℤ) ≤ (L : ℤ) := by exact_mod_cast h
    apply le_trans _ hcast
    rw [hsum]
    unfold signCost
    refine sum_le_sum fun i _ => ?_
    by_cases hi : 0 ≤ z i
    · rw [Int.natAbs_of_nonneg hi]
      cases sigma i
      · exact (show -z i ≤ z i by omega)
      · exact le_rfl
    · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hi)]
      cases sigma i
      · exact le_rfl
      · exact (show z i ≤ -z i by omega)
  · intro h
    let sigma : ι → Bool := fun i => decide (0 ≤ z i)
    have heq : signCost sigma z = (lengthCost z : ℤ) := by
      rw [hsum]
      apply sum_congr rfl
      intro i _
      by_cases hi : 0 ≤ z i
      · simp [sigma, hi, Int.natAbs_of_nonneg hi]
      · simp [sigma, hi, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hi)]
    have hcast := h sigma
    rw [heq] at hcast
    exact_mod_cast hcast

end OMA.S_mo_481936

open OMA.S_mo_481936

theorem OMA.solution : type_of% @OMA.S_mo_481936.main := by
  intro ι O _ _ X _ base rep hbase hrep
  have ho (o : O) (x : X o) (z : ι → ℤ) :
      z +ᵥ base o = x ↔ z - rep o x ∈ edgeLattice (rep o) :=
    orbit_iff (base o) (rep o) (hbase o) (hrep o) x z
  refine ⟨ho, fun target L => ⟨?_, ?_⟩, signed_bound⟩
  · constructor
    · rintro ⟨w, hw, hhit⟩
      exact ⟨exponent w, (cost_word w).trans hw,
        fun o => (ho o (target o) (exponent w)).mp (hhit o)⟩
    · rintro ⟨z, hz, hhit⟩
      obtain ⟨w, he, hl, _⟩ := encode_exp z
      exact ⟨w, hl.le.trans hz, fun o => he ▸ (ho o (target o) z).mpr (hhit o)⟩
  · constructor
    · rintro ⟨w, hw, hpos, hhit⟩
      exact ⟨exponent w, (cost_word w).trans hw, positive_word w hpos,
        fun o => (ho o (target o) (exponent w)).mp (hhit o)⟩
    · rintro ⟨z, hz, hpos, hhit⟩
      obtain ⟨w, he, hl, hp⟩ := encode_exp z
      exact ⟨w, hl.le.trans hz, hp hpos, fun o => he ▸ (ho o (target o) z).mpr (hhit o)⟩

