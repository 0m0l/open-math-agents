import OMAStatements.S_mo_121491
import Mathlib

open OMA.S_mo_121491

namespace OMA.P_mo_121491

def bag {A : Type} {n : Nat} (u : Fin n → A) : Multiset A := Finset.univ.val.map u

variable {Q : Type} (o : OrdDivGrp Q)

lemma bagSnoc {A : Type} {n : Nat} (u : Fin (n+1) → A) :
    bag u = bag (fun i => u i.castSucc) + {u (Fin.last n)} := by
  unfold bag
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ' u, List.concat_eq_append]
  rfl

lemma countBag{n : Nat} (u : Fin n → Q) (q : Q) :
    @Multiset.count Q o.decEq q (bag u) = finCount o u q := by
  let := o.decEq
  induction n with
  | zero => simp [bag, finCount]
  | succ n ih =>
    rw [bagSnoc u, Multiset.count_add, ih, finCount]
    by_cases h : u (Fin.last n) = q
    · simp [h]
    · simp [Multiset.count_singleton, h, Ne.symm h]

lemma sameBag {n : Nat} {u v : Fin n → Q} :
    SameMultiset o u v ↔ bag u = bag v := by
  let := o.decEq
  rw [Multiset.ext]
  simp only [countBag, SameMultiset]

abbrev valueGroup : AddCommGroup Q :=
  letI : Add Q := ⟨o.add⟩
  letI : Zero Q := ⟨o.zero⟩
  letI : Neg Q := ⟨o.neg⟩
  { AddGroup.ofLeftAxioms o.add_assoc o.zero_add
      (fun a => (o.add_comm _ _).trans (o.add_neg a)) with
    add_comm := o.add_comm }

abbrev valueOrder : LinearOrder Q where
  le := o.le
  le_refl := o.le_refl
  le_trans := o.le_trans
  le_antisymm := o.le_antisymm
  le_total := o.le_total
  toDecidableLE := o.decLe

abbrev valueOrdered :
    letI := valueGroup o
    letI := valueOrder o
    IsOrderedAddMonoid Q := by
  let := valueGroup o
  let := valueOrder o
  exact {
    add_le_add_left := fun a b h c => by
      change o.le (o.add a c) (o.add b c)
      rw [o.add_comm a c, o.add_comm b c]
      exact o.add_le_add_left a b c h
  }

lemma reflTwice (c x : Q) : sub o c (sub o c x) = x := by
  let := valueGroup o
  change c - (c - x) = x
  abel

lemma fixed (c x : Q) : sub o c x = x ↔ o.add x x = c := by
  let := valueGroup o
  change c - x = x ↔ x + x = c
  rw [sub_eq_iff_eq_add, eq_comm]

lemma pairBag {n : Nat} (u : Fin n → Q) (c : Q) :
    bag (pairedSlopes o u c) = bag u + (bag u).map (sub o c) := by
  have h : pairedSlopes o u c = Fin.append u (fun i => sub o c (u i)) := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp [pairedSlopes, i.isLt]
    · rw [Fin.append_right]
      simp [pairedSlopes]
  simp [h, bag, Fin.univ_val_map, List.ofFn_fin_append, Function.comp_def]

lemma sameC {n : Nat} (hn : 1 ≤ n) {u v : Fin n → Q} {c d : Q}
    (h : SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d)) : c = d := by
  let := valueGroup o
  let := valueOrder o
  let := valueOrdered o
  have h := (sameBag o).mp h
  rw [pairBag, pairBag] at h
  have hs := congrArg Multiset.sum h
  have key (w : Fin n → Q) (e : Q) : (bag w + (bag w).map (sub o e)).sum = n • e := by
    rw [Multiset.sum_add]
    unfold bag
    rw [Multiset.map_map]
    change ∑ i, w i + ∑ i, (e - w i) = n • e
    rw [Finset.sum_sub_distrib, add_sub_cancel, Finset.sum_const, Finset.card_fin]
  rw [key, key] at hs
  exact (nsmul_right_strictMono (by omega : n ≠ 0)).injective hs

lemma flipBag {n : Nat} (u : Fin n → Q) (c : Q) (s : Fin n → Bool) :
    bag (pairedSlopes o (signFlip o s c u) c) = bag (pairedSlopes o u c) := by
  have key (w : Fin n → Q) :
      bag (pairedSlopes o w c) = ∑ i, ({w i} + {sub o c (w i)} : Multiset Q) := by
    have e (m : Fin n → Q) : ∑ i, ({m i} : Multiset Q) = bag m := by
      rw [bag, ← Multiset.sum_map_singleton (Multiset.map _ _), Multiset.map_map]
      rfl
    rw [pairBag, Finset.sum_add_distrib, e, e]
    exact congrArg _ (Multiset.map_map ..)
  rw [key, key]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp [signFlip, h, reflTwice, add_comm]

lemma flipMatch {n : Nat} {u v : Fin n → Q} {c : Q}
    (h : bag (pairedSlopes o u c) = bag (pairedSlopes o v c)) :
    ∃ s, bag (signFlip o s c u) = bag v := by
  classical
  let r := sub o c
  let f : Q → Sym2 Q := fun a => s(a, r a)
  have hf : f ∘ r = f := funext fun a => by
    simp only [f, r, Function.comp, reflTwice, Sym2.eq_swap]
  have hm := congrArg (Multiset.map f) h
  rw [pairBag, pairBag, Multiset.map_add, Multiset.map_add, Multiset.map_map,
    Multiset.map_map, hf] at hm
  let e : Fin n ≃ Fin n := Equiv.ofFiberEquiv (f := f ∘ u) (g := f ∘ v) fun a =>
    Fintype.equivOfCardEq (by
      have k (w : Fin n → Q) :
          Fintype.card {i // (f ∘ w) i = a} = (Multiset.map f (bag w)).count a := by
        rw [Fintype.card_subtype, bag, Multiset.map_map, Multiset.count_map]
        simp only [eq_comm]
        rfl
      have := congrArg (Multiset.count a) hm
      simp only [Multiset.count_add] at this
      rw [k, k]
      omega)
  have he (i) : f (v (e i)) = f (u i) := Equiv.ofFiberEquiv_map (f := f ∘ u) (g := f ∘ v) _ i
  refine ⟨fun i => decide (u i ≠ v (e i)), ?_⟩
  have heq : signFlip o (fun i => decide (u i ≠ v (e i))) c u = v ∘ e := by
    funext i
    by_cases hh : u i = v (e i)
    · simp [signFlip, hh]
    · rcases Sym2.eq_iff.mp (he i) with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h.symm hh
      · simpa [signFlip, hh, r] using h.symm
  rw [heq]
  unfold bag
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma symplectic {n : Nat} (hn : 1 ≤ n) (u v : Fin n → Q) (c d : Q) :
    SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d) ↔ GSpOrbitEquiv o u c v d := by
  constructor
  · intro h
    obtain rfl := sameC o hn h
    obtain ⟨s, hs⟩ := flipMatch o ((sameBag o).mp h)
    exact ⟨rfl, s, (sameBag o).mpr hs⟩
  · rintro ⟨rfl, s, hs⟩
    apply (sameBag o).mpr
    rw [← flipBag o u c s, pairBag, pairBag, (sameBag o).mp hs]

lemma inert {n : Nat} (hn : 1 ≤ n) (u v : Fin n → Q) (c d : Q)
    (hu : IsInertGaloisInvariant o u c) (hv : IsInertGaloisInvariant o v d) :
    SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d) ↔ GUOrbitEquiv o u c v d := by
  have hu' : bag u = (bag u).map (sub o c) := by
    simpa [bag, Function.comp_def] using (sameBag o).mp hu
  have hv' : bag v = (bag v).map (sub o d) := by
    simpa [bag, Function.comp_def] using (sameBag o).mp hv
  classical
  constructor
  · intro h
    refine ⟨sameC o hn h, (sameBag o).mpr ?_⟩
    have h := (sameBag o).mp h
    rw [pairBag, pairBag, ← hu', ← hv'] at h
    exact Multiset.ext' (fun x => by
      have hx := congrArg (Multiset.count x) h
      simp only [Multiset.count_add] at hx
      omega)
  · rintro ⟨rfl, h⟩
    exact (sameBag o).mpr (by rw [pairBag, pairBag, (sameBag o).mp h])

lemma xorFour (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma parityXor {n : Nat} (s t : Fin n → Bool) :
    parityBool (fun i => xor (s i) (t i)) = xor (parityBool s) (parityBool t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [parityBool, ih, xorFour]

lemma parityCount {n : Nat} (s : Fin n → Bool) :
    parityBool s = decide ((bag s).count true % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parityBool, ih, bagSnoc s, Multiset.count_add]
    cases h : s (Fin.last n) with
    | false => simp
    | true =>
      simp only [Multiset.count_singleton_self, Bool.xor_true, ← decide_not]
      exact decide_eq_decide.mpr (by omega)

lemma paritySingle {n : Nat} (j : Fin n) : parityBool (fun i => decide (i = j)) = true := by
  have h : Finset.univ.filter (fun i => true = decide (i = j)) = {j} := by ext; simp
  rw [parityCount, bag, Multiset.count_map, ← Finset.filter_val, h]
  rfl

lemma midpoint {n : Nat} (hn : 1 ≤ n) (u v : Fin n → Q) (c d : Q)
    (hj : ∃ j, o.add (u j) (u j) = c)
    (h : SameMultiset o (pairedSlopes o u c) (pairedSlopes o v d)) : GSOOrbitEquiv o u c v d := by
  obtain ⟨rfl, s, hs⟩ := (symplectic o hn u v c d).mp h
  obtain ⟨j, hj⟩ := hj
  cases hp : parityBool s with
  | false => exact ⟨rfl, s, hp, hs⟩
  | true =>
    refine ⟨rfl, (fun i => xor (s i) (decide (i = j))), ?_, ?_⟩
    · rw [parityXor, paritySingle, hp]; rfl
    · suffices he : signFlip o (fun i => xor (s i) (decide (i = j))) c u =
          signFlip o s c u by rwa [he]
      funext i
      by_cases hij : i = j
      · subst i
        simp [signFlip, (fixed o c (u j)).mpr hj]
      · simp [signFlip, hij]

lemma noMidpoint {n : Nat} (hn : 1 ≤ n) (u : Fin n → Q) (c : Q)
    (hj : ∀ j, o.add (u j) (u j) ≠ c) :
    ∃ v, SameMultiset o (pairedSlopes o u c) (pairedSlopes o v c) ∧ ¬ GSOOrbitEquiv o u c v c := by
  let j : Fin n := ⟨0, by omega⟩
  let t : Fin n → Bool := fun i => decide (i = j)
  refine ⟨signFlip o t c u, (sameBag o).mpr (flipBag o u c t).symm, ?_⟩
  rintro ⟨_, s, hp, hs⟩
  let := valueOrder o
  let side : Q → Bool := fun x => decide (x < sub o c x)
  have turn (a : Fin n → Bool) :
      (fun i => side (signFlip o a c u i)) = fun i => xor (side (u i)) (a i) := by
    funext i
    cases hi : a i <;> simp [signFlip, hi]
    simp only [side, reflTwice]
    rcases lt_or_gt_of_ne (mt (fixed o c (u i)).mp (hj i)) with h | h <;> simp [h, h.not_gt]
  have hb := congrArg (Multiset.map side) ((sameBag o).mp hs)
  simp only [bag, Multiset.map_map, Function.comp_def, turn s, turn t] at hb
  have he : parityBool (fun i => xor (side (u i)) (s i)) =
      parityBool (fun i => xor (side (u i)) (t i)) := by
    rw [parityCount, parityCount]; unfold bag; rw [hb]
  rw [parityXor, parityXor, hp, paritySingle j] at he
  revert he
  cases parityBool fun i => side (u i) <;> decide

end OMA.P_mo_121491

open OMA.P_mo_121491

theorem OMA.solution : type_of% @OMA.S_mo_121491.main := by
  refine ⟨fun _ o _ => symplectic o, ⟨fun _ o _ => inert o, ?_, ?_⟩,
    fun _ o _ => midpoint o, fun _ o _ => noMidpoint o, ?_⟩
  · exact ⟨(sameBag intOrdGrp).mpr (by unfold bag; decide),
      fun ⟨_, h⟩ => absurd ((sameBag intOrdGrp).mp h) (by unfold bag; decide)⟩
  · exact ⟨rfl, (sameBag intOrdGrp).mpr (by unfold bag; decide),
      fun ⟨_, h⟩ => absurd ((sameBag intOrdGrp).mp h) (by unfold bag; decide)⟩
  · intro n hn
    obtain ⟨v, hv⟩ := noMidpoint intOrdGrp hn (fun _ => 0) 1 (fun _ => by decide)
    exact ⟨_, v, hv⟩
