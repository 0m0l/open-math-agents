import OMAStatements.S_mo_300118
import Mathlib

open OMA.S_mo_300118 Function Relation
namespace OMA.R_mo_300118_R2

/-- Each positive affine rule has finite undirected prime components.
Starting above the multiplier, a prime recurs as a divisor of a strictly
larger iterate, so a composite eventually blocks the forward orbit. -/
theorem single_rule (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (p : {v : ℕ // v.Prime}) :
    {q | (affineGraph {(a,b)}).Reachable p q}.Finite := by
  let f := fun x : ℕ => a*x+b
  have grow (x : ℕ) : x < f x := by
    have h := Nat.mul_le_mul_right x ha
    dsimp [f]
    nlinarith
  have mono (x : ℕ) : StrictMono (fun k : ℕ => f^[k] x) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simpa only [Function.iterate_succ_apply'] using grow (f^[k] x)
  have stop : ∃ k, ¬ Nat.Prime (f (f^[k] p.val)) := by
    let q := f p.val
    by_cases hq : q.Prime
    · let _ : Fact q.Prime := ⟨hq⟩
      have haq : a < q := by
        have h := Nat.mul_le_mul_left a p.property.one_le
        dsimp [q, f]
        omega
      have hNZ : (a : ZMod q) ≠ 0 := by
        intro h
        exact (Nat.not_dvd_of_pos_of_lt ha haq) ((ZMod.natCast_eq_zero_iff a q).mp h)
      let g := fun x : ZMod q => a*x+b
      have inj : Injective g := fun x y h => mul_left_cancel₀ hNZ (add_right_cancel h)
      obtain ⟨k, hk, hper⟩ := Function.mem_periodicPts.mp (inj.mem_periodicPts (0 : ZMod q))
      have sc : Semiconj (fun x : ℕ => (x : ZMod q)) f g := by intro x; simp [f,g]
      have hdiv : q ∣ f^[k] q := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        have ht := sc.iterate_right k q
        change (↑(f^[k] q) : ZMod q) = g^[k] (q : ZMod q) at ht
        rw [ht, ZMod.natCast_self]
        exact hper
      have hlt : q < f^[k] q := (mono q) hk
      refine ⟨k, ?_⟩
      rw [← Function.iterate_succ_apply' f k p.val, Function.iterate_succ_apply]
      intro hprime
      exact (Nat.dvd_prime hprime).mp hdiv |>.elim hq.ne_one hlt.ne
    · exact ⟨0, hq⟩
  obtain ⟨k, hk⟩ := stop
  let z := f^[k] p.val
  have reaches {q : {v : ℕ // v.Prime}} (h : (affineGraph {(a,b)}).Reachable p q) :
      ∃ j, f^[j] q.val = z := by
    have path := ((affineGraph {(a,b)}).reachable_iff_reflTransGen p q).mp h
    clear h
    induction path with
    | refl => exact ⟨k,rfl⟩
    | @tail u v _ edge ih =>
      obtain ⟨j, hj⟩ := ih
      rcases edge.2 with ⟨ab, hm, hev⟩ | ⟨ab, hm, hev⟩
      · obtain rfl := Finset.mem_singleton.mp hm
        change f u.val = v.val at hev
        cases j with
        | zero =>
          have hu : u.val = z := hj
          exact (hk (by change Nat.Prime (f z); rw [← hu, hev]; exact v.property)).elim
        | succ j => exact ⟨j, by simpa [Function.iterate_succ_apply, hev] using hj⟩
      · obtain rfl := Finset.mem_singleton.mp hm
        change f v.val = u.val at hev
        exact ⟨j+1, by rw [Function.iterate_succ_apply, hev, hj]⟩
  refine ((Set.finite_Iic z).preimage (f := fun x : {v : ℕ // v.Prime} => x.val)
    Subtype.val_injective.injOn).subset ?_
  intro q hq
  obtain ⟨j, hj⟩ := reaches hq
  exact hj ▸ (mono q.val).monotone (Nat.zero_le j)

/-- From each starting prime, the endpoints of increasing walks are covered
using boundedly many single-rule blocks. The bound may depend on the start
and the finite family. A covering walk may use either orientation within a block. -/
def H1 : Prop := ∀ S : Finset (ℕ × ℕ), (∀ ab ∈ S, 0 < ab.1 ∧ 0 < ab.2) →
  let R := fun x y : {v : ℕ // v.Prime} => ∃ ab ∈ S, ab.1*x.val+ab.2 = y.val
  ∀ p : {v : ℕ // v.Prime}, ∃ k : ℕ, {q | ReflTransGen R p q} ⊆
    (fun U : Set {v : ℕ // v.Prime} => U ∪ ⋃ x ∈ U, ⋃ ab ∈ S,
      {y | (affineGraph {ab}).Reachable x y})^[k] {p}

/-- Every vertex reachable from a starting prime admits a walk with a
uniformly bounded number of monotone pieces. Within each piece the affine
rule may change arbitrarily. -/
def H2 : Prop := ∀ S : Finset (ℕ × ℕ), (∀ ab ∈ S, 0 < ab.1 ∧ 0 < ab.2) →
  let R := fun x y : {v : ℕ // v.Prime} => ∃ ab ∈ S, ab.1*x.val+ab.2 = y.val
  ∀ p : {v : ℕ // v.Prime}, ∃ k : ℕ, {q | (affineGraph S).Reachable p q} ⊆
    (fun U : Set {v : ℕ // v.Prime} => ⋃ x ∈ U,
      {y | ReflTransGen R x y ∨ ReflTransGen R y x})^[k] {p}

theorem main : H1 → H2 → type_of% @OMA.S_mo_300118.main := by
  intro boundedRules boundedTurns S hS p
  let R := fun x y : {v : ℕ // v.Prime} => ∃ ab ∈ S, ab.1*x.val+ab.2 = y.val
  let blocks := fun U : Set {v : ℕ // v.Prime} => U ∪ ⋃ x ∈ U, ⋃ ab ∈ S,
    {y | (affineGraph {ab}).Reachable x y}
  have blocksFin (U : Set {v : ℕ // v.Prime}) (hu : U.Finite) : (blocks U).Finite := by
    refine hu.union (hu.biUnion fun x _ => S.finite_toSet.biUnion fun ab hm => ?_)
    exact single_rule ab.1 ab.2 (hS ab hm).1 (hS ab hm).2 x
  have forward (x : {v : ℕ // v.Prime}) : {y | ReflTransGen R x y}.Finite := by
    obtain ⟨k,hk⟩ := boundedRules S hS x
    have hfin (j : ℕ) : (blocks^[j] {x}).Finite := by
      induction j with
      | zero => exact Set.finite_singleton x
      | succ j ih => simpa only [Function.iterate_succ_apply'] using blocksFin _ ih
    exact (hfin k).subset hk
  have backward (x : {v : ℕ // v.Prime}) : {y | ReflTransGen R y x}.Finite := by
    refine ((Set.finite_Iic x.val).preimage (f := fun y : {v : ℕ // v.Prime} => y.val)
      Subtype.val_injective.injOn).subset ?_
    intro y hy
    change ReflTransGen R y x at hy
    change y.val ≤ x.val
    induction hy with
    | refl => rfl
    | @tail u v _ edge ih =>
      obtain ⟨ab,hm,he⟩ := edge
      have h := Nat.mul_le_mul_right u.val (hS ab hm).1
      omega
  let pieces := fun U : Set {v : ℕ // v.Prime} => ⋃ x ∈ U,
    {y | ReflTransGen R x y ∨ ReflTransGen R y x}
  obtain ⟨k,hk⟩ := boundedTurns S hS p
  have fin (j : ℕ) : (pieces^[j] {p}).Finite := by
    induction j with
    | zero => exact Set.finite_singleton p
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.biUnion fun x _ => (forward x).union (backward x)
  exact (fin k).subset hk
end OMA.R_mo_300118_R2
