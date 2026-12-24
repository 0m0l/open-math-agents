import OMAReductions.R_arxiv_2607_23004_R1

/-!
# Arithmetic-progression intersection families on at most twelve points

Zhanfu Yang, arXiv:2607.23004, Theorem 1.1 and §6, established these finite
values computationally. This file verifies the upper-bound step of the public
OMA reduction in the original predicate. For a family with a singleton, assign each larger progression to a distinct
centered non-progression triple, with at most two exceptions. The same colour
holds all supersets of that triple missing part of its arithmetic hull. This
finite matching verifies the singleton case directly. The finite-mask encoding,
stable rows, and weighted-cover soundness use @ebyrwa's R1.H4.R2 and the
thirteen-point proof in OMA PR #259687. The lower construction is due to Szabó.

A singleton forces a common point. Otherwise reflection gives a least short
member. For its remaining neighbours a certificate supplies stable rows
whose total weight is below the forbidden clique size times their minimum
covering weight. One shared certificate treats larger least members.
The smaller intervals use explicit clique branches and checked colourings.
-/

namespace YangFiniteCover
namespace FiniteInterval13.Pure
private theorem and_pow (v i : ℕ) :
    v &&& 2^i = if v.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hij : i=j
  · subst j
    cases h : v.testBit i <;> simp [h,Nat.testBit_and,Nat.testBit_two_pow]
  · cases h : v.testBit i <;> simp [h,hij,Nat.testBit_and,Nat.testBit_two_pow]

private theorem and_high (v j i : ℕ) (hj : j < 2^i) :
    v &&& (j+2^i) = (v &&& j) + (if v.testBit i then 2^i else 0) := by
  rw [←Nat.or_two_pow_eq_add_of_lt hj,Nat.and_or_distrib_left,and_pow]
  cases h : v.testBit i <;> simp [Nat.or_two_pow_eq_add_of_lt (Nat.and_lt_two_pow v hj)]

theorem lookup_bit (lookup : ℕ → ℕ → ℕ → ℕ)
    (base : ∀ v t, lookup 0 v t = t % 2)
    (next : ∀ d v t, lookup (d+1) v t =
      let b := 2^d
      let lo := lookup d v t % 2^b
      if v.testBit d then lo ||| (lookup d v (t >>> b) <<< b) else lo ||| (lo <<< b))
    (d v t x : ℕ) (hx : x < 2^d) :
    (lookup d v t).testBit x = t.testBit (v &&& x) := by
  induction d generalizing t x with
  | zero =>
    have : x=0 := by simpa using hx
    subst x
    simp only [base, Nat.and_zero]
    exact Nat.testBit_mod_two_pow t 1 0
  | succ d ih =>
    by_cases hlt : x < 2^d
    · cases hb : v.testBit d <;>
        simp [next,hb,hlt,show ¬2^d≤x by omega,ih _ _ hlt]
    · obtain ⟨j,hj,rfl⟩ : ∃ j, j<2^d ∧ x=j+2^d := by
        refine ⟨x-2^d, ?_, by omega⟩
        rw [pow_succ] at hx
        omega
      have hnot : ¬j+2^d<2^d := by omega
      have hge : j+2^d≥2^d := by omega
      rw [and_high _ _ _ hj]
      cases hb : v.testBit d <;>
        simp [next,hb,hnot,hge,hj,ih _ _ hj, Nat.add_comm]

theorem hull_no_edge_with {w t s h x y : Nat} {up : Nat → Nat}
    (hu : ∀ s x, x < 2^w → ((up s).testBit x = true ↔ s &&& x = s))
    (hx : x < 2^w) (hy : y < 2^w)
    (test : (t &&& up s) &&& up h = t &&& up s)
    (sx : (up s).testBit x = true) (sy : (up s).testBit y = true)
    (miss : (up h).testBit x = false) : t.testBit (x &&& y) = false := by
  by_contra! bad
  have hz := Nat.and_lt_two_pow x hy
  have hs : (up s).testBit (x &&& y) = true := (hu _ _ hz).mpr (by
    rw [← Nat.and_assoc,(hu _ _ hx).mp sx,(hu _ _ hy).mp sy])
  have ht := congrArg (fun n : Nat => n.testBit (x &&& y)) test
  simp only [Nat.testBit_and,bad,hs,Bool.true_and] at ht
  have hab := (hu _ _ hz).mp ht
  have hcontain : h &&& x = h := by
    calc
      h &&& x = (h &&& (x &&& y)) &&& x := congrArg (· &&& x) hab.symm
      _ = h &&& (x &&& y) := by simp [Nat.and_left_comm,Nat.and_comm]
      _ = h := hab
  have := (hu _ _ hx).mpr hcontain
  simp_all

private theorem outside_bit (p q x : Nat) :
    (p ^^^ (p &&& q)).testBit x = true ↔ p.testBit x = true ∧ q.testBit x = false := by
  simp only [Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit x <;> cases q.testBit x <;> decide

private theorem bitOr {m n i : Nat} : (m ||| n).testBit i = true ↔
    m.testBit i = true ∨ n.testBit i = true := by simp [Nat.testBit_or]


/-- The recipe records individual vertices and cones above possible intersections.
Each operation removes every possible neighbor of the vertices it contributes. -/
theorem recipeSound {w t : ℕ} (up edge member hull : ℕ → ℕ)
    (hupp : ∀ s x, x < 2^w → ((up s).testBit x = true ↔ s &&& x = s))
    (he : ∀ v y, y < 2^w → (edge v).testBit y = t.testBit (v &&& y))
    (run : List ℕ → ℕ → ℕ) (empty : ∀ p, run [] p = 0)
    (step : ∀ op ops p, run (op::ops) p =
      let u := member op
      if op%2=0 then
        if p.testBit u then
          2^u ||| run ops (p ^^^ (p &&& (2^u ||| edge u)))
        else run ops p
      else
        let lo := up u
        let hi := up (hull op)
        if (t &&& lo) &&& hi = t &&& lo then
          let q := p &&& lo
          (q ^^^ (q &&& hi)) ||| run ops (q &&& hi)
        else 0)
    (ops : List ℕ) (p : ℕ) (hp : ∀ x, p.testBit x = true → x < 2^w) :
    (∀ x, (run ops p).testBit x = true → p.testBit x = true) ∧
      ∀ x y, (run ops p).testBit x = true → (run ops p).testBit y = true →
        x ≠ y → t.testBit (x &&& y) = false := by
  let rowValid (pool m : Nat) : Prop :=
    (∀ x, m.testBit x = true → pool.testBit x = true) ∧
    ∀ x y, m.testBit x = true → m.testBit y = true → x ≠ y → t.testBit (x &&& y) = false
  change rowValid p (run ops p)
  induction ops generalizing p with
  | nil => simp [rowValid,empty]
  | cons op ops ih =>
    let u := member op
    by_cases even : op%2=0
    · by_cases hu : p.testBit u = true
      · let q := p ^^^ (p &&& (2^u ||| edge u))
        have incl {x : Nat} (hx : q.testBit x = true) := (outside_bit _ _ _ |>.mp hx).1
        have nonedge {x : Nat} (hx : q.testBit x = true) : t.testBit (u &&& x) = false := by
          have hn := (outside_bit _ _ _ |>.mp hx).2
          rw [←he _ _ (hp x (incl hx))]
          exact (Bool.or_eq_false_iff.mp (by simpa only [Nat.testBit_or] using hn)).2
        have tail := ih q (fun x hx => hp x (incl hx))
        simp only [step,if_pos even,show member op=u from rfl,hu,if_true]
        change rowValid p (2^u ||| run ops q)
        constructor
        · intro x hx
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hx
          rcases hx with rfl | hx
          · exact hu
          · exact incl (tail.1 _ hx)
        · intro x y hx hy hne
          simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hne rfl).elim
          · exact nonedge (tail.1 _ hy)
          · simpa [Nat.and_comm] using nonedge (tail.1 _ hx)
          · exact tail.2 _ _ hx hy hne
      · simpa [step,even,show member op=u from rfl,hu] using ih p hp
    · let low := up u
      let high := up (hull op)
      let q := p &&& low
      by_cases test : (t &&& low) &&& high = t &&& low
      · have inside {x : Nat} (hx : (q &&& high).testBit x = true) :
            p.testBit x = true ∧ low.testBit x = true := by
          have ht : (p.testBit x = true ∧ low.testBit x = true) ∧ high.testBit x = true := by
            simpa only [q,Nat.testBit_and,Bool.and_eq_true] using hx
          exact ht.1
        have chosen {x : Nat} (hx : ((q ^^^ (q &&& high))).testBit x = true) :
            (p.testBit x = true ∧ low.testBit x = true) ∧ high.testBit x = false := by
          simpa only [q,Nat.testBit_and,Bool.and_eq_true] using (outside_bit _ _ _).mp hx
        have tail := ih (q &&& high) (fun x hx => hp _ (inside hx).1)
        simp only [step,if_neg even,show member op=u from rfl,show up u=low from rfl,
          show up (hull op)=high from rfl,if_pos test]
        change rowValid p ((q ^^^ (q &&& high)) ||| run ops (q &&& high))
        constructor
        · intro x hx
          rcases bitOr.mp hx with hx | hx
          · exact (chosen hx).1.1
          · exact (inside (tail.1 _ hx)).1
        · intro x y hx hy hne
          have both {z : Nat} (hz : ((q ^^^ (q &&& high)) ||| run ops (q &&& high)).testBit z = true) :
              p.testBit z = true ∧ low.testBit z = true := by
            rcases bitOr.mp hz with hz | hz
            · exact (chosen hz).1
            · exact inside (tail.1 _ hz)
          have sx := both hx
          have sy := both hy
          rcases bitOr.mp hx with bx | tx
          · exact hull_no_edge_with hupp (hp _ sx.1) (hp _ sy.1) test sx.2 sy.2 (chosen bx).2
          rcases bitOr.mp hy with by' | ty
          · simpa [Nat.and_comm] using hull_no_edge_with hupp (hp _ sy.1) (hp _ sx.1) test sy.2 sx.2 (chosen by').2
          · exact tail.2 _ _ tx ty hne
      · simp only [step,if_neg even,show member op=u from rfl,show up u=low from rfl,
          show up (hull op)=high from rfl,if_neg test]
        simp [rowValid]


end FiniteInterval13.Pure

namespace FiniteInterval13.Pure
open Finset OMA.S_arxiv_2607_23004

private theorem setMaskBit (s : Finset ℕ) (i : ℕ) :
    (equivBitIndices.symm s).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  exact Iff.of_eq (congrArg (i ∈ ·) (equivBitIndices.apply_symm_apply s))

private theorem setMaskInter (s t : Finset ℕ) :
    equivBitIndices.symm (s ∩ t) = equivBitIndices.symm s &&& equivBitIndices.symm t := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Bool.and_eq_true,setMaskBit,mem_inter]

private theorem setMaskSmall {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Icc 1 n) :
    equivBitIndices.symm s < 2^(n+1) := by
  change (∑ x ∈ s, 2^x) < _
  have h : s ⊆ range (n+1) := fun i hi => mem_range.mpr (by have := (mem_Icc.mp (hs hi)).2; omega)
  have sum := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (2:ℕ)^x) h (by simp)
  have geom : ∀ k : ℕ, (∑ x ∈ range k, 2^x)+1=2^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have := geom (n+1)
  omega

/-- Checking the possible starting terms, differences, and lengths covers every progression. -/
theorem liftAP {n t : ℕ} (hn : 1 ≤ n)
    (check : ∀ a d k : Fin (n+1), 0<a.val ∧ 0<d.val ∧ 0<k.val ∧
      a.val+(k.val-1)*d.val ≤ n →
      t.testBit (equivBitIndices.symm ((range k.val).image (fun i => a.val+i*d.val)) / 2) = true)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 n) (ap : IsAP S) :
    t.testBit (equivBitIndices.symm S/2) = true := by
  obtain ⟨a,d,k,hk,hd,rfl⟩ := ap
  have first : 1≤a ∧ a≤n := mem_Icc.mp (hs (mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩))
  have last := (mem_Icc.mp (hs (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩))).2
  by_cases hk1 : k=1
  · subst k
    have tested := check ⟨a,by omega⟩ ⟨1,by omega⟩ ⟨1,by omega⟩
    simpa using tested ⟨first.1,Nat.zero_lt_one,Nat.zero_lt_one,by simpa using first.2⟩
  · have hd' : d ≤ (k-1)*d := Nat.le_mul_of_pos_left d (by omega)
    have hk' : k-1 ≤ (k-1)*d := Nat.le_mul_of_pos_right _ hd
    exact check ⟨a,by omega⟩ ⟨d,by omega⟩ ⟨k,by omega⟩ ⟨first.1,hd,hk,last⟩

/-- Encode members of an interval family as binary words and apply the clique bound. -/
theorem liftBound {n m k t pool : ℕ}
    (hAP : ∀ S : Finset ℕ, S ⊆ Icc 1 n → IsAP S → t.testBit (equivBitIndices.symm S/2) = true)
    (contains : (List.range (2^n)).all (fun x =>
      !(decide (m ≤ (2*x).bitIndices.length)) || pool.testBit x) = true)
    (bounded : ∀ V : Finset ℕ, (∀ x ∈ V, x<2^n ∧ pool.testBit x = true) →
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → t.testBit (x &&& y) = true) → V.card ≤ k)
    (F : Finset (Finset ℕ)) (hf : IsArithInterFamily n F) (hsizes : ∀ S ∈ F, m ≤ S.card) :
    F.card ≤ k := by
  classical
  let code := fun s : Finset ℕ => equivBitIndices.symm s / 2
  have sub {s} (hs : s ∈ F) : s ⊆ Icc 1 n := mem_powerset.mp (hf.1 hs)
  have small {s} (hs : s ∈ F) : code s < 2^n := by
    have h := setMaskSmall (sub hs)
    rw [pow_succ] at h
    dsimp [code]
    omega
  have twice {s} (hs : s ∈ F) : 2*code s = equivBitIndices.symm s := by
    have z : (equivBitIndices.symm s).testBit 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := (mem_Icc.mp (sub hs ((setMaskBit _ _).mp h))).1
      omega
    have hm : equivBitIndices.symm s%2=0 := by simpa [Nat.testBit_zero,Bool.decide_eq_false] using z
    dsimp [code]
    omega
  have result := bounded (F.image code) (by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    have card : (equivBitIndices.symm s).bitIndices.length = s.card := by
      calc
        _ = (equivBitIndices.symm s).bitIndices.toFinset.card :=
          (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
        _ = s.card := congrArg Finset.card (equivBitIndices.apply_symm_apply s)
    have check := List.all_eq_true.mp contains (code s) (List.mem_range.mpr (small hs))
    rw [twice hs,card] at check
    exact ⟨small hs,by simpa [hsizes s hs] using check⟩) (by
    intro x hx y hy hxy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    have intersect := hAP (s∩u) (inter_subset_left.trans (sub hs))
      (hf.2 s hs u hu (fun h => hxy (congrArg code h)))
    have hmul : 2*(code s &&& code u) = equivBitIndices.symm (s∩u) := by
      rw [setMaskInter, ←twice hs, ←twice hu]
      simpa [Nat.shiftLeft_eq,Nat.mul_comm] using
        (Nat.shiftLeft_and_distrib (a:=code s) (b:=code u) (i:=1))
    rwa [←hmul,Nat.mul_div_cancel_left _ (by decide)] at intersect)
  rwa [card_image_of_injOn (by
    intro a ha b hb eq
    apply equivBitIndices.symm.injective
    rw [←twice ha,←twice hb,eq])] at result

end FiniteInterval13.Pure

namespace FamilyFolded

/-- A weighted list of masks bounds a family that meets each mask at most once. -/
theorem weightedMaskBound (V : Finset ℕ) (rows : List (ℕ × ℕ)) (d k : ℕ)
    (hrow : ∀ r ∈ rows, (V.filter (fun v => r.2.testBit v)).card ≤ 1)
    (hcover : ∀ v ∈ V, d ≤ (rows.map (fun r => if r.2.testBit v then r.1 else 0)).sum)
    (hd : 0 < d) (htotal : (rows.map Prod.fst).sum < (k+1)*d) : V.card ≤ k := by
  classical
  have count (rs : List (ℕ × ℕ))
      (hs : ∀ r ∈ rs, (V.filter (fun v => r.2.testBit v)).card ≤ 1) :
      (∑ v ∈ V, (rs.map (fun r => if r.2.testBit v then r.1 else 0)).sum)
        ≤ (rs.map Prod.fst).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have once : (∑ v ∈ V, if r.2.testBit v then r.1 else 0) ≤ r.1 := by
        rw [← Finset.sum_filter]
        simpa using Nat.mul_le_mul_right r.1 (hs r (by simp))
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      exact Nat.add_le_add once (ih (fun s h => hs s (List.mem_cons_of_mem _ h)))
  have lower : V.card*d ≤ (rows.map Prod.fst).sum := by
    calc
      _ = ∑ _v ∈ V, d := by simp
      _ ≤ _ := (Finset.sum_le_sum hcover).trans (count rows hrow)
  by_contra! h
  have upper := Nat.mul_le_mul_right d (show k+1 ≤ V.card by omega)
  omega

end FamilyFolded

namespace FamilyFolded

/-- The bitplane threshold test certifies the total covering weight at every pool vertex. -/
theorem weightedPlanesCover (rows : List (ℕ × ℕ)) (pool d : ℕ) :
    let carry (xs : List ℕ) (c : ℕ) := List.rec (motive := fun _ => ℕ → List ℕ)
      (fun z => if z = 0 then [] else [z])
      (fun x tail go z => if z = 0 then x :: tail else (x ^^^ z) :: go (x &&& z)) xs c
    let add (fuel m w : ℕ) (xs : List ℕ) := Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
      (fun _ ys => ys) (fun _ go weight ys => if weight = 0 then ys else
        let b := if weight % 2 = 1 then carry ys m else ys
        b.headD 0 :: go (weight / 2) b.tail) fuel w xs
    let planes (rs : List (ℕ × ℕ)) := rs.foldr (fun r ys => add r.1 r.2 r.1 ys) []
    let threshold (xs : List ℕ) (b state : ℕ) := xs.foldr
      (fun x go t s => go (t/2) (if t%2=1 then x &&& s else x ||| s))
      (fun t s => if t=0 then s else 0) b state
    threshold (planes rows) d pool &&& pool = pool →
      ∀ v, pool.testBit v = true →
        d ≤ (rows.map (fun r => if r.2.testBit v then r.1 else 0)).sum := by
  intro carry add planes threshold h v hv
  let value (xs : List ℕ) (j : ℕ) :=
    xs.foldr (fun x n => (x.testBit j).toNat + 2*n) 0
  have carryVal (xs : List ℕ) (c j : ℕ) :
      value (carry xs c) j = value xs j + (c.testBit j).toNat := by
    induction xs generalizing c with
    | nil => by_cases hz : c=0 <;> simp [carry,value,hz]
    | cons x tail ih =>
      by_cases hz : c=0
      · simp [carry,value,hz]
      · change value (if c=0 then x::tail else (x ^^^ c)::carry tail (x &&& c)) j = _
        rw [if_neg hz]
        change ((x ^^^ c).testBit j).toNat + 2*value (carry tail (x &&& c)) j =
          (x.testBit j).toNat + 2*value tail j + (c.testBit j).toNat
        rw [ih,Nat.testBit_xor,Nat.testBit_and]
        cases x.testBit j <;> cases c.testBit j <;> simp <;> omega
  have headVal (xs : List ℕ) (j : ℕ) :
      value xs j = ((xs.headD 0).testBit j).toNat + 2*value xs.tail j := by
    cases xs <;> simp [value]
  have addVal (fuel m w : ℕ) (xs : List ℕ) (j : ℕ) (hw : w < 2^fuel) :
      value (add fuel m w xs) j = value xs j + w*(m.testBit j).toNat := by
    induction fuel generalizing w xs with
    | zero =>
      have hz : w=0 := by simpa using hw
      simp [add,hz]
    | succ fuel ih =>
      by_cases hz : w=0
      · subst w
        change value xs j = value xs j + 0 * (m.testBit j).toNat
        simp
      have half : w/2 < 2^fuel := by rw [pow_succ] at hw; omega
      let b := if w%2=1 then carry xs m else xs
      change value (if w=0 then xs else b.headD 0 :: add fuel m (w/2) b.tail) j = _
      rw [if_neg hz]
      change ((b.headD 0).testBit j).toNat + 2*value (add fuel m (w/2) b.tail) j = _
      rw [ih _ _ half]
      have hb : value b j = value xs j + (w%2)*(m.testBit j).toNat := by
        change value (if w%2=1 then carry xs m else xs) j = _
        by_cases hodd : w%2=1
        · rw [if_pos hodd,hodd,Nat.one_mul]
          exact carryVal _ _ _
        · have he : w%2=0 := by omega
          rw [if_neg hodd,he,Nat.zero_mul,Nat.add_zero]
      have hb' := headVal b j
      cases hm : m.testBit j <;> simp [hm] at hb hb' ⊢ <;> omega
  have planesVal (rs : List (ℕ × ℕ)) :
      value (planes rs) v = (rs.map (fun r => if r.2.testBit v then r.1 else 0)).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change value (add r.1 r.2 r.1 (planes rs)) v = _
      rw [addVal _ _ _ _ _ (show r.1 < 2^r.1 from Nat.lt_two_pow_self),ih]
      cases hr : r.2.testBit v <;> simp [hr,Nat.add_comm]
  have compare (xs : List ℕ) (b state : ℕ) :
      (threshold xs b state).testBit v = true ↔
        b < value xs v ∨ (b = value xs v ∧ state.testBit v = true) := by
    induction xs generalizing b state with
    | nil => by_cases hz : b=0 <;> simp [threshold,value,hz]
    | cons x xs ih =>
      change (threshold xs (b/2) (if b%2=1 then x &&& state else x ||| state)).testBit v = true ↔
        b < (x.testBit v).toNat + 2*value xs v ∨
        (b = (x.testBit v).toNat + 2*value xs v ∧ state.testBit v = true)
      rw [ih]
      by_cases hd : b%2=1 <;> cases hx : x.testBit v <;> cases hs : state.testBit v <;>
        simp [hd,Nat.testBit_and,Nat.testBit_or,hx,hs] <;> omega
  have hb := congrArg (fun z : ℕ => z.testBit v) h
  have hc : (threshold (planes rows) d pool).testBit v = true := by
    simpa [Nat.testBit_and,hv] using hb
  rw [compare,planesVal] at hc
  omega

end FamilyFolded
namespace FiniteInterval13.Pure
open Finset OMA.S_arxiv_2607_23004

def code (s : Finset ℕ) : ℕ := equivBitIndices.symm s / 2

theorem code_bound {s : Finset ℕ} (hs : s ⊆ Icc 1 13) : code s < 8192 := by
  have small := setMaskSmall hs
  change equivBitIndices.symm s < 16384 at small
  unfold code
  omega

theorem twice_code {s : Finset ℕ} (hs : s ⊆ Icc 1 13) : 2*code s = equivBitIndices.symm s := by
  have z : (equivBitIndices.symm s).testBit 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := (mem_Icc.mp (hs ((setMaskBit _ _).mp h))).1
    omega
  have hm : equivBitIndices.symm s%2=0 := by simpa [Nat.testBit_zero,Bool.decide_eq_false] using z
  unfold code
  omega

theorem code_injective {a b : Finset ℕ} (ha : a ⊆ Icc 1 13) (hb : b ⊆ Icc 1 13)
    (eq : code a = code b) : a=b := by
  apply equivBitIndices.symm.injective
  rw [←twice_code ha,←twice_code hb,eq]

theorem code_inter {a b : Finset ℕ} (ha : a ⊆ Icc 1 13) (hb : b ⊆ Icc 1 13) :
    code (a∩b) = code a &&& code b := by
  have hmul : 2*(code a &&& code b) = equivBitIndices.symm (a∩b) := by
    rw [setMaskInter,←twice_code ha,←twice_code hb]
    simpa [Nat.shiftLeft_eq,Nat.mul_comm] using
      (Nat.shiftLeft_and_distrib (a:=code a) (b:=code b) (i:=1))
  rw [←twice_code (inter_subset_left.trans ha)] at hmul
  omega

theorem card_code {a : Finset ℕ} (ha : a ⊆ Icc 1 13) :
    (2*code a).bitIndices.length = a.card := by
  rw [twice_code ha]
  calc
    _ = (equivBitIndices.symm a).bitIndices.toFinset.card :=
      (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm
    _ = a.card := congrArg Finset.card (equivBitIndices.apply_symm_apply a)

end FiniteInterval13.Pure
end YangFiniteCover

/-! Weighted finite clique certificates using the mask recipes and bitplanes of @ebyrwa's public Yang reduction. -/
namespace YangWeight
open Finset YangFiniteCover YangFiniteCover.FiniteInterval13.Pure

set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def lookup : ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
  (fun _ t => t%2) (fun d f v t =>
    let b:=2^d
    let lo:=f v t % 2^b
    if v.testBit d then lo ||| (f v (t >>> b) <<< b) else lo ||| (lo <<< b))
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def up (v : ℕ) := lookup 13 v (2^v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def edge (t v : ℕ) := lookup 13 v t
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def member (op : ℕ) := op/2%8192
set_option maxHeartbeats 0 in
set_option maxRecDepth 90000 in
def hull (op : ℕ) := op/16384
end YangWeight

namespace YangTileArithmetic
open YangWeight YangFiniteCover.FiniteInterval13.Pure

set_option maxHeartbeats 0 in
theorem or_add {a b : Nat} (h : a &&& b = 0) : a ||| b = a+b := by
  let w:=a+b+1
  let x:=BitVec.ofNat w a
  let y:=BitVec.ofNat w b
  have a' : a<2^w := lt_trans (show _ < w by dsimp [w];omega) (show w < 2^w from Nat.lt_two_pow_self)
  have b' : b<2^w := lt_trans (show _ < w by dsimp [w];omega) (show w < 2^w from Nat.lt_two_pow_self)
  have xx : x.toNat=a := by simpa [x,BitVec.toNat_ofNat] using Nat.mod_eq_of_lt a'
  have yy : y.toNat=b := by simpa [y,BitVec.toNat_ofNat] using Nat.mod_eq_of_lt b'
  have dis : x &&& y=0#w := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and,xx,yy,h]
  have z:=congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero x y dis)
  rw [BitVec.toNat_add_of_and_eq_zero dis,BitVec.toNat_or,xx,yy] at z
  exact z.symm

set_option maxHeartbeats 0 in
theorem and_pow (x i : Nat) : x &&& 2^i = if x.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases eq : i=j
  · subst j; cases h:x.testBit i <;> simp [h,Nat.testBit_and]
  · cases h:x.testBit i <;> simp [eq,Nat.testBit_and]

set_option maxHeartbeats 0 in
theorem low_bit (i x : Nat) (hx : x<8192) : (lookup 13 (2^i) 1).testBit x = !x.testBit i := by
  rw [lookup_bit lookup (by intros; rfl) (by intros; rfl) 13 _ _ _ hx,Nat.and_comm,and_pow]
  cases h:x.testBit i
  · simp
  · have nz : (2:ℕ)^i ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos i)
    have bit : (1:ℕ).testBit (2^i)=false := by
      change (2^0:ℕ).testBit (2^i)=false
      rw [Nat.testBit_two_pow]
      simp [nz,Ne.symm nz]
    simpa using bit

set_option maxHeartbeats 0 in
private theorem consts : ∀ i : Fin 13,
    (8191-2^i.val) ||| 2^i.val = 8191 ∧ (8191-2^i.val) &&& 2^i.val = 0 := by decide

set_option maxHeartbeats 0 in
theorem tile (i x : ℕ) (hi : i<13) (hx : x<8192) :
    if (lookup 13 (2^i) 1).testBit x then
      x &&& (8191-2^i)=x ∧ (x<2^i ∨ (lookup 13 (2^i) 1).testBit (x-2^i)=false)
    else 2^i≤x ∧ (lookup 13 (2^i) 1).testBit (x-2^i)=true ∧ x &&& (8191-2^i)=x-2^i := by
  obtain ⟨cover,dis⟩:=consts ⟨i,hi⟩
  change (8191-2^i) ||| 2^i = 8191 at cover
  change (8191-2^i) &&& 2^i = 0 at dis
  have a : (x &&& (8191-2^i)) &&& (x &&& 2^i) = 0 := by
    calc
      _ = (x &&& x) &&& ((8191-2^i) &&& 2^i) := by ac_rfl
      _ = 0 := by rw [dis,Nat.and_zero]
  have eq:=congrArg (fun z : ℕ => x &&& z) cover
  change x &&& ((8191-2^i) ||| 2^i) = x &&& 8191 at eq
  have right : x &&& (2^13-1)=x := by rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx]
  change x &&& 8191 = x at right
  rw [Nat.and_or_distrib_left,or_add a,and_pow,right] at eq
  have sub : x-2^i<8192 := (Nat.sub_le ..).trans_lt hx
  simp only [low_bit i x hx,low_bit i _ sub]
  cases h:x.testBit i with
  | false =>
    simp only [h,Bool.false_eq_true,if_false,Nat.add_zero] at eq
    simp only [Bool.not_false,if_true,eq,true_and]
    by_cases lo : x<2^i
    · exact Or.inl lo
    · right
      have e:=Nat.testBit_two_pow_add_eq (x-2^i) i
      rw [show 2^i+(x-2^i)=x by omega,h] at e
      exact e.symm
  | true =>
    simp only [h,if_true] at eq
    have le : 2^i≤x := by omega
    have e:=Nat.testBit_two_pow_add_eq (x-2^i) i
    rw [show 2^i+(x-2^i)=x by omega,h] at e
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    exact ⟨le,e.symm,by omega⟩

end YangTileArithmetic

namespace YangBitCover
open YangWeight YangFiniteCover.FiniteInterval13.Pure

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def keep (i : ℕ) := 8191-2^i
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def lowPlane (i : ℕ) := lookup 13 (2^i) 1
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def copyLow (t i : ℕ) : ℕ :=
  let lo:= t &&& lowPlane i
  lo ||| (lo <<< (2^i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tileFacts : ∀ i : Fin 13, ∀ x : Fin 8192,
    if (lowPlane i).testBit x then
      x.val &&& keep i=x.val ∧ (x.val<2^i.val ∨ (lowPlane i).testBit (x.val-2^i.val)=false)
    else 2^i.val≤x.val ∧ (lowPlane i).testBit (x.val-2^i.val)=true ∧
      x.val &&& keep i=x.val-2^i.val := fun i x => YangTileArithmetic.tile i x i.isLt x.isLt

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem copy_bit (t i x : ℕ) (hi : i<13) (hx : x<8192) :
    (copyLow t i).testBit x = t.testBit (x &&& keep i) := by
  have fact:=tileFacts ⟨i,hi⟩ ⟨x,hx⟩
  change (if (lowPlane i).testBit x then _ else _) at fact
  cases h : (lowPlane i).testBit x with
  | true =>
    simp only [h,if_true] at fact
    obtain ⟨eq,lo|blank⟩:=fact
    · simp [copyLow,Nat.testBit_shiftLeft,h,eq,Nat.not_le_of_lt lo]
    · simp [copyLow,Nat.testBit_shiftLeft,h,eq,blank]
  | false =>
    simp only [h,Bool.false_eq_true,if_false] at fact
    obtain ⟨le,valid,eq⟩:=fact
    simp [copyLow,Nat.testBit_shiftLeft,h,eq,le,valid]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def stage (t v : ℕ) : ℕ → ℕ
  | 0 => t
  | i+1 => let prev:=stage t v i; if v.testBit i then prev else copyLow prev i

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def partialMask (v : ℕ) : ℕ → ℕ
  | 0 => 8191
  | i+1 => let prev:=partialMask v i; if v.testBit i then prev else keep i &&& prev

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem stage_bit (t v i x : ℕ) (hi : i≤13) (hx : x<8192) :
    (stage t v i).testBit x = t.testBit (x &&& partialMask v i) := by
  induction i generalizing x with
  | zero =>
    have b : x &&& (2^13-1) = x := by rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hx]
    simpa only [stage,partialMask,show (8191:ℕ)=2^13-1 from rfl,b]
  | succ i ih =>
    by_cases h : v.testBit i=true
    · simp only [stage,partialMask,h,if_true]
      exact ih _ (by omega) hx
    · simp only [stage,partialMask,if_neg h]
      rw [copy_bit _ _ _ (by omega) hx, ih _ (by omega) (lt_of_le_of_lt Nat.and_le_left hx),Nat.and_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem planeBits : ∀ i j : Fin 13, (keep i).testBit j = decide (j.val≠i.val) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem partial_bit (v i j : ℕ) (hi : i≤13) (hj : j<13) :
    (partialMask v i).testBit j = if j < i then v.testBit j else true := by
  induction i with
  | zero =>
    change (2^13-1 : ℕ).testBit j = _
    rw [Nat.testBit_two_pow_sub_one]
    simp [hj]
  | succ i ih =>
    have old := ih (by omega)
    have kb := planeBits ⟨i,by omega⟩ ⟨j,hj⟩
    change (keep i).testBit j=decide (j≠i) at kb
    by_cases e : j=i
    · subst j
      cases h : v.testBit i <;> simp [partialMask,h,kb,old]
    · have le : j < i+1 ↔ j < i := by omega
      cases h : v.testBit i <;> simp [partialMask,h,kb,old,le,e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem partial_le (v i : ℕ) : partialMask v i≤8191 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases h : v.testBit i
    · simpa [partialMask,h] using (show keep i &&& partialMask v i ≤ 8191 from Nat.and_le_right.trans ih)
    · simpa [partialMask,h] using ih

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem endMask (v : Fin 8192) : partialMask v 13=v.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<13
  · simpa [hj] using partial_bit v 13 j (by decide) hj
  · have d : (8192:ℕ)≤2^j := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 13≤j by omega)
    have lo : partialMask v 13<8192 := lt_of_le_of_lt (partial_le _ _) (by decide)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le lo d),Nat.testBit_lt_two_pow (lt_of_lt_of_le v.isLt d)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def lookupFast (v t : ℕ) := if v<8192 then stage t v 13 else lookup 13 v t

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem lookupFast_bit (v t x : ℕ) (hx : x<8192) :
    (lookupFast v t).testBit x=t.testBit (v &&& x) := by
  by_cases h : v<8192
  · rw [lookupFast,if_pos h,stage_bit _ _ _ _ (by decide) hx,endMask ⟨v,h⟩,Nat.and_comm]
  · rw [lookupFast,if_neg h]
    exact lookup_bit lookup (by intros; rfl) (by intros; rfl) 13 v t x hx

end YangBitCover

namespace YangPairKernel
open Finset YangFiniteCover YangFiniteCover.FiniteInterval13.Pure YangBitCover

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def tab : ℕ := 0xd101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310001000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301000000000000000100000000000000000000000000000000000000000000000000000000000300010000000000000000000000000000001100000000000000030000000100010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000501000000010000000000000000000000000000000100000000000000000000000000000000000000000000000000000011000000010000000000000000000000000000010100000000000000050000000100010117d101000100000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000031000100000000000000010000000000000000000000000005000100000000000000110000000300010117d1010001000000010000000000000001000000000000000000000000000000010000000000000000000005010000000100000000000003010000000500010117d101000100000001000000000000000100000000003100010000001100030117d1010001000000010000050100050117d101000100310317d1010517d137d7fe
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def minTwo : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def full : ℕ := 2^8192-1
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def pool (a : ℕ) := (minTwo &&& lookupFast a tab) &&& (full ^^^ 2^a)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def closure (u : ℕ) : ℕ :=
  let pts:=u.bitIndices
  let a:=pts.headD 0
  let b:=pts.getLastD 0
  let d:=pts.foldl (fun g j => Nat.gcd g (j-a)) 0
  if d=0 then u else (List.range ((b-a)/d+1)).foldl (fun m j => m ||| (1 <<< (a+j*d))) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def op (k : ℕ) := if k<8192 then 2*k else
  let u:=k-8192
  1+2*u+16384*closure u

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def unpack : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => if x=0 then [] else op (x%16384) :: unpack n (x >>> 14)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def upF (v : ℕ) := lookupFast v (2^v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def edgeF (v : ℕ) := lookupFast v tab
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def piece (o : ℕ) (next : ℕ → ℕ) (p : ℕ) :=
  let u := YangWeight.member o
  if o%2=0 then
    if p.testBit u then 2^u ||| next (p ^^^ (p &&& (2^u ||| edgeF u))) else next p
  else
    let lo:=upF u
    let hi:=upF (YangWeight.hull o)
    if (tab &&& lo) &&& hi = tab &&& lo then
      let q:=p &&& lo
      (q ^^^ (q &&& hi)) ||| next (q &&& hi)
    else 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def run (os : List ℕ) : ℕ → ℕ := os.foldr piece (fun _ => 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def rows (a : ℕ) (src : List ℕ) : List (ℕ × ℕ) :=
  src.map (fun w => (w%16777216,run (unpack 200 (w >>> 24)) (pool a)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def covers (rs : List (ℕ × ℕ)) (p d : ℕ) : Bool :=
  let carry (xs : List ℕ) (c : ℕ) := List.rec (motive := fun _ => ℕ → List ℕ)
    (fun z => if z=0 then [] else [z])
    (fun x tail go z => if z=0 then x::tail else (x ^^^ z)::go (x &&& z)) xs c
  let add (fuel m w : ℕ) (xs : List ℕ) := Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ)
    (fun _ ys => ys) (fun _ go weight ys => if weight=0 then ys else
      let b:=if weight%2=1 then carry ys m else ys
      b.headD 0 :: go (weight/2) b.tail) fuel w xs
  let planes := rs.foldr (fun r ys => add r.1 r.2 r.1 ys) []
  let threshold (xs : List ℕ) (b state : ℕ) := xs.foldr
    (fun x go t s => go (t/2) (if t%2=1 then x &&& s else x ||| s))
    (fun t s => if t=0 then s else 0) b state
  decide (threshold planes d p &&& p=p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def valid (a d : ℕ) (src : List ℕ) : Bool :=
  let rs:=rows a src
  decide (0<d) && decide ((rs.map Prod.fst).sum<82*d) && covers rs (pool a) d

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bound (a d : ℕ) (src : List ℕ) (h : valid a d src=true) (V : Finset ℕ)
    (inside : ∀ v∈V,(pool a).testBit v=true)
    (adj : ∀ v∈V,∀ u∈V,v≠u → tab.testBit (v &&& u)=true) : V.card≤81 := by
  obtain ⟨⟨hd,ht⟩,hc⟩ : (0<d ∧ ((rows a src).map Prod.fst).sum<82*d) ∧ covers (rows a src) (pool a) d=true := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using h
  have hu (s x : ℕ) (hx : x<2^13) : (upF s).testBit x=true ↔ s &&& x=s := by
    rw [show (upF s).testBit x=(2^s : ℕ).testBit (s &&& x) from lookupFast_bit s _ x hx,Nat.testBit_two_pow]
    simp [eq_comm]
  have he (v x : ℕ) (hx : x<2^13) : (edgeF v).testBit x=tab.testBit (v &&& x) :=
    lookupFast_bit v tab x hx
  have sound := recipeSound upF edgeF YangWeight.member YangWeight.hull hu he run (by intros; rfl) (by intros; rfl)
  have small (x : ℕ) (hx : (pool a).testBit x=true) : x<2^13 := by
    have hp : pool a ≤ minTwo := Nat.and_le_left.trans Nat.and_le_left
    have top : minTwo < 2^(2^13) := by decide +kernel
    by_contra! big
    have z:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hp (lt_of_lt_of_le top (Nat.pow_le_pow_right (by decide) big)))
    simp [z] at hx
  apply FamilyFolded.weightedMaskBound V (rows a src) d 81 _ _ hd ht
  · intro r hr
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp hr
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨vx,bx⟩:=mem_filter.mp hx
    obtain ⟨vy,by'⟩:=mem_filter.mp hy
    have bad:=(sound (unpack 200 (w >>> 24)) (pool a) small).2 x y bx by' ne
    rw [adj x vx y vy ne] at bad
    exact Bool.noConfusion bad
  · have ok := FamilyFolded.weightedPlanesCover (rows a src) (pool a) d (of_decide_eq_true hc)
    exact fun v hv => ok v (inside v hv)

end YangPairKernel

namespace YangFiniteRegion
open Finset YangFiniteCover YangFiniteCover.FiniteInterval13.Pure YangBitCover YangPairKernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
def regionRows (p : ℕ) (src : List ℕ) : List (ℕ × ℕ) :=
  src.map (fun w => (w%16777216,run (unpack 200 (w >>> 24)) p))
end YangFiniteRegion

namespace YangFiniteRange
open Finset OMA.S_arxiv_2607_23004
open YangFiniteCover.FiniteInterval13.Pure
def edge (u v : ℕ) : Bool := YangPairKernel.tab.testBit (u &&& v)
def Upper (S : List ℕ) (k : ℕ) : Prop :=
  ∀ V : Finset ℕ, (∀ u ∈ V, u ∈ S) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → edge u v = true) → V.card ≤ k

def check : ℕ → List ℕ → ℕ → Bool
  | 0, S, k => decide (S.length ≤ k)
  | fuel+1, S, k =>
    if S.length ≤ k then true else
    match S,k with
    | v::T, l+1 => check fuel T (l+1) && check fuel (T.filter (edge v)) l
    | _,_ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem short {S : List ℕ} {k : ℕ} (h : S.length ≤ k) : Upper S k := by
  intro V sub _
  exact (card_le_card (show V ⊆ S.toFinset from fun v hv => List.mem_toFinset.mpr (sub v hv))).trans
    ((List.toFinset_card_le S).trans h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem split {v : ℕ} {T : List ℕ} {k : ℕ}
    (away : Upper T (k+1)) (uses : Upper (T.filter (edge v)) k) : Upper (v::T) (k+1) := by
  intro V sub adj
  by_cases h : v ∈ V
  · have small := uses (V.erase v) (by
      intro u hu
      obtain ⟨ne,ins⟩ := mem_erase.mp hu
      exact List.mem_filter.mpr ⟨(List.mem_cons.mp (sub u ins)).resolve_left ne, adj v h u ins ne.symm⟩)
      (fun _ hu _ hw ne => adj _ (mem_erase.mp hu).2 _ (mem_erase.mp hw).2 ne)
    rw [card_erase_of_mem h] at small
    omega
  · exact away V (fun u hu => (List.mem_cons.mp (sub u hu)).resolve_left (fun e => h (e ▸ hu))) adj

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem sound (fuel : ℕ) {S : List ℕ} {k : ℕ} (h : check fuel S k = true) : Upper S k := by
  induction fuel generalizing S k with
  | zero => exact short (of_decide_eq_true h)
  | succ f ih =>
    by_cases easy : S.length ≤ k
    · exact short easy
    · cases S with
      | nil => simp at easy
      | cons v T =>
        cases k with
        | zero => simp [check] at h
        | succ k =>
          rw [check,if_neg easy,Bool.and_eq_true] at h
          exact split (ih h.1) (ih h.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original {n k : ℕ} (hn : n ≤ 12) (S : List ℕ)
    (allMasks : ∀ x < 2^n, x ∈ S) (upper : Upper S k)
    (F : Finset (Finset ℕ)) (fam : IsArithInterFamily n F) : F.card ≤ k := by
  apply liftBound (n:=n) (m:=0) (k:=k) (t:=YangPairKernel.tab) (pool:=2^(2^n)-1) _ _ _ F fam (by simp)
  · intro s sub ap
    exact liftAP (n:=13) (by decide) (by decide +kernel)
      (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (sub hi)).1,(mem_Icc.mp (sub hi)).2.trans (by omega)⟩) ap
  · apply List.all_eq_true.mpr
    intro v hv
    simp [Nat.testBit_two_pow_sub_one,List.mem_range.mp hv]
  · intro V sub adj
    exact upper V (fun v h => allMasks v (sub v h).1) adj
end YangFiniteRange

namespace YangThroughSix
open YangFiniteRange OMA.S_arxiv_2607_23004
private def v1 : List ℕ := [0,1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bound1 (F : Finset (Finset ℕ)) (h : IsArithInterFamily 1 F) : F.card ≤ 1 := by
  apply original (by decide : 1≤12) v1 _ (sound 2 (by decide +kernel : check 2 v1 1=true)) F h
  intro x hx; exact (by decide +kernel : ∀ i : Fin 2,i.val∈v1) ⟨x,hx⟩
private def v2 : List ℕ := [0,1,2,3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bound2 (F : Finset (Finset ℕ)) (h : IsArithInterFamily 2 F) : F.card ≤ 2 := by
  apply original (by decide : 2≤12) v2 _ (sound 4 (by decide +kernel : check 4 v2 2=true)) F h
  intro x hx; exact (by decide +kernel : ∀ i : Fin 4,i.val∈v2) ⟨x,hx⟩
private def v3 : List ℕ := [0,1,2,4,3,5,6,7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bound3 (F : Finset (Finset ℕ)) (h : IsArithInterFamily 3 F) : F.card ≤ 4 := by
  apply original (by decide : 3≤12) v3 _ (sound 8 (by decide +kernel : check 8 v3 4=true)) F h
  intro x hx; exact (by decide +kernel : ∀ i : Fin 8,i.val∈v3) ⟨x,hx⟩
private def v4 : List ℕ := [0,1,2,4,8,3,5,6,9,10,11,12,13,15,7,14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bound4 (F : Finset (Finset ℕ)) (h : IsArithInterFamily 4 F) : F.card ≤ 7 := by
  apply original (by decide : 4≤12) v4 _ (sound 16 (by decide +kernel : check 16 v4 7=true)) F h
  intro x hx; exact (by decide +kernel : ∀ i : Fin 16,i.val∈v4) ⟨x,hx⟩
private def v5 : List ℕ := [0,1,2,4,8,16,27,31,3,5,6,9,10,11,12,13,17,18,19,20,22,23,24,25,26,29,15,30,7,14,21,28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bound5 (F : Finset (Finset ℕ)) (h : IsArithInterFamily 5 F) : F.card ≤ 12 := by
  apply original (by decide : 5≤12) v5 _ (sound 32 (by decide +kernel : check 32 v5 12=true)) F h
  intro x hx; exact (by decide +kernel : ∀ i : Fin 32,i.val∈v5) ⟨x,hx⟩
private def v6 : List ℕ := [0,1,2,4,8,16,32,63,55,59,47,61,27,45,51,54,31,39,43,53,57,62,3,5,6,9,10,11,12,13,17,18,19,20,22,23,24,25,26,29,33,34,35,36,37,38,40,41,44,46,48,49,50,52,58,15,30,60,7,14,21,28,42,56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bound6 (F : Finset (Finset ℕ)) (h : IsArithInterFamily 6 F) : F.card ≤ 17 := by
  apply original (by decide : 6≤12) v6 _ (sound 64 (by decide +kernel : check 64 v6 17=true)) F h
  intro x hx; exact (by decide +kernel : ∀ i : Fin 64,i.val∈v6) ⟨x,hx⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original (n : ℕ) (lo : 1≤n) (hi : n≤6) (F : Finset (Finset ℕ)) (h : IsArithInterFamily n F) : F.card≤n.choose 2+1+(n-1)/4 := by
  interval_cases n <;> first | exact bound1 F h | exact bound2 F h | exact bound3 F h | exact bound4 F h | exact bound5 F h | exact bound6 F h
end YangThroughSix

namespace YangFiniteWitness
open Finset OMA.S_arxiv_2607_23004
def bound (n : ℕ) := n.choose 2 + 1 + (n-1)/4
end YangFiniteWitness

namespace YangPrefixCover
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover YangFiniteCover.FiniteInterval13.Pure YangBitCover YangPairKernel YangFiniteRegion

def active (p q : ℕ) (src : List ℕ) :=
  (regionRows p src).filter (fun r => r.2 &&& q != 0)

def valid (p q d k : ℕ) (src : List ℕ) : Bool :=
  let rs := active p q src
  decide (0<d) && decide ((rs.map Prod.fst).sum < (k+1)*d) && covers rs q d

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bounded {p q d k : ℕ} {src : List ℕ} (ok : valid p q d k src=true)
    (small : ∀ x,p.testBit x=true → x<2^13) (V : Finset ℕ) (inside : ∀ x∈V,q.testBit x=true)
    (adj : ∀ x∈V,∀ y∈V,x≠y → tab.testBit (x &&& y)=true) : V.card≤k := by
  obtain ⟨⟨hd,ht⟩,hc⟩ : (0<d ∧ ((active p q src).map Prod.fst).sum < (k+1)*d) ∧ covers (active p q src) q d=true := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using ok
  have hu (s x : ℕ) (hx : x<2^13) : (upF s).testBit x=true ↔ s &&& x=s := by
    rw [show (upF s).testBit x=(2^s : ℕ).testBit (s &&& x) from lookupFast_bit s _ x hx,Nat.testBit_two_pow]
    simp [eq_comm]
  have he (v x : ℕ) (hx : x<2^13) : (edgeF v).testBit x=tab.testBit (v &&& x) :=
    lookupFast_bit v tab x hx
  have sound := recipeSound upF edgeF YangWeight.member YangWeight.hull hu he run (by intros; rfl) (by intros; rfl)
  apply FamilyFolded.weightedMaskBound V (active p q src) d k _ _ hd ht
  · intro r hr
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp (List.mem_filter.mp hr).1
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨vx,bx⟩:=mem_filter.mp hx
    obtain ⟨vy,by'⟩:=mem_filter.mp hy
    have bad:=(sound (unpack 200 (w >>> 24)) p small).2 x y bx by' ne
    rw [adj x vx y vy ne] at bad
    exact Bool.noConfusion bad
  · have ok := FamilyFolded.weightedPlanesCover (active p q src) q d (of_decide_eq_true hc)
    exact fun v hv => ok v (inside v hv)
end YangPrefixCover

namespace YangFiniteStars
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure YangPairKernel
private def star (a:ℕ):=(2^4096-1) &&& edgeF a
private def recipes (a:ℕ):List ℕ:=match a with
  | 1=>[1,3,5,7,9,67100683,253965,17,33546259,21,516121,33,16769059,8380453,4186153,1040433,65,2089027,22372421,73,1400913,8289,129,8323,8325,8329,8337,8353,8385,257,8451,5595397,8457,273,8481,8513,8577,513,8707,8709,9593353,8721,8737,8769,8833,8961,1025,9219,9221,9225,9233,1057,9281,9345,9473,9729,2049,10243,10245,10249,10257,10273,10305,10369,10497,10753,11265]
  | 2=>[2,3,6,7,10,253963,14,18,67100691,516118,499738,34,1040419,67084326,42,1024050,66,33546307,2089030,33529930,16769106,2072674,130,4186243,16752774,8380554,146,2793634,4169922,258,8451,8364294,8458,8466,8482,8514,8578,514,8707,8710,44737034,8722,546,8770,11182722,8962,1026,9219,9222,9226,19178514,9250,9282,9346,9474,9730,2050,10243,10246,10250,10258,10274,2114,10370,10498,10754,11266]
  | 4=>[4,5,6,7,12,253965,14,20,21,499734,28,36,67100709,1040422,1024044,991284,68,1400901,2089030,2072652,84,2039908,132,16769157,67084422,33546380,4186260,4169892,4137156,260,8380677,33530118,8364300,5595412,292,5579076,8331652,516,8709,16753158,67052044,33497620,16720420,8772,8836,8964,1028,22373381,9222,9228,22357012,9252,1092,9348,9476,9732,2052,10245,10246,10252,10260,38348836,10308,10372,10500,10756,11268,31]
  | 8=>[8,9,10,67100683,12,253965,14,24,516121,499738,28,40,1040425,42,991276,56,72,73,2089034,2072652,2039896,1974376,136,4186249,2793610,4169868,4137112,168,4071624,264,16769289,67084554,33546508,8380696,8364328,8331592,8266120,520,9593353,16753162,67052044,16720408,11182632,584,11149960,16655112,1032,9225,33530890,33498124,66987032,33432616,9288,9352,9480,9736,2056,10249,44738570,10252,10264,44705832,10312,2184,10504,10760,11272,62]
  | 16=>[16,17,18,8380435,20,21,516118,24,2088985,499738,28,48,1040433,1024050,991284,56,80,1400913,2072658,84,1974360,112,144,4186257,146,4169876,4137112,4071600,3940560,272,273,8364306,5579028,8331544,8266032,336,8135056,528,67101201,16769554,67084820,33546776,16753200,16720464,16654992,16524048,1040,22373393,19178514,33530900,33432600,33301552,22357072,1168,22291728,33498640,2064,10257,10258,67053588,66988056,66857008,10320,10384,10512,10768,11280,124,341]
  | 32=>[32,33,34,67100707,36,33546277,16752678,40,16769065,42,1024044,48,1040433,4169778,991284,56,96,2089057,2072674,2039908,1974376,112,160,4186273,2793634,4137124,168,3940528,224,288,8380705,8364322,292,8331560,8266032,8135008,7872928,544,8737,546,16720420,11149864,16654896,16523872,672,16261920,1056,1057,67085346,33530916,67052584,33498160,66987104,33432736,33301792,33039904,2080,10273,44738594,38348836,44705832,66857008,66594912,44574880,2336,10784,11296,248,682]
  | 64=>[64,2112,1088,67103808,576,67086912,33498688,320,67053888,1344,32514880,192,66070720,33301696,15737536,448,96,66594912,33039456,16261728,7872864,224,80,66857040,22291536,16523856,336,3940560,112,72,66988104,33432648,584,16654664,8265928,4071528,1974360,68,10308,1092,16720452,5579076,8331460,4137060,84,2039884,66,2114,33547330,33530434,16769346,16752834,8380514,8364114,4169802,2072646,65,10305,22373441,9593409,5595457,4186305,2089057,1400913,73,8261,8259,496,1364]
  | 128=>[128,2176,1152,66989184,640,2688,65021568,384,66595200,31466880,896,192,66070720,32515264,15737536,448,160,44574880,33039520,672,7872928,224,144,66857104,1168,33301136,16523664,8134864,3940528,136,2184,33432712,11149960,16654728,8265928,168,4071576,132,67102852,67052676,33546884,67084676,33497284,16720036,8331412,4137100,130,44738690,19178626,33530498,8364418,4169922,11182242,146,2793610,16752774,129,10369,9345,16769665,8380801,4186305,8353,8337,8329,8325,8323,992,2728]
  | 256=>[256,2304,1280,67104000,768,62925568,1792,384,65022336,31466880,896,320,66070848,1344,15737664,448,288,2336,66594080,33039136,16261536,7872864,272,66857232,22291728,33301264,16523664,336,8134960,264,67053832,33547528,67085064,66986376,33431880,16654632,8266008,260,38349060,33498372,16769796,16720260,22356292,292,5579028,8331532,258,10498,33531138,16753410,8380802,8364354,8482,8466,8458,8454,257,10497,22373633,8961,8577,5595457,8481,273,8457,8453,8451,1984]
  | 512=>[512,2560,1536,3584,768,62925568,1792,640,2688,31467136,896,576,67103296,66070080,32514880,15737536,544,44575264,66594336,33039136,672,16261728,528,67054096,33547792,67085072,66855568,33301072,16523824,520,66988552,33531400,33432328,44704392,584,11149864,16654872,516,10756,33498628,16769796,16753284,16720452,8740,8724,8716,514,44739074,9730,8962,11182722,8770,546,8722,8714,8710,513,10753,9729,8961,8833,9593409,8737,8721,8713,8709,8707,3968]
  | 1024=>[1024,3072,1536,3584,1280,62926080,1792,1152,67103872,65021568,31466880,1088,66071616,33547840,1344,32515264,1056,67087392,66594336,33531168,67052704,33039456,1040,66858000,33498640,66987280,1168,22291536,33301552,1032,11272,33433096,9480,9352,9288,9256,9240,1028,11268,9732,22373636,9348,1092,9252,22357012,9228,1026,11266,9730,9474,19178626,9282,9250,9234,9226,9222,1025,11265,9729,9473,9345,9281,1057,9233,9225,9221,9219]
  | 2048=>[2048,3072,2560,3584,2304,67104000,62925568,2176,67087488,2688,65022336,2112,67054656,66988608,66857280,66070720,2080,66595872,44739104,2336,44574880,10336,2064,11280,10768,10512,10384,10320,10288,2056,11272,44706312,10504,2184,10312,10280,10264,2052,11268,10756,38349060,10372,10308,10276,10260,10252,2050,11266,10754,10498,10370,2114,10274,10258,10250,10246,2049,11265,10753,10497,10369,10305,10273,10257,10249,10245,10243]
  | _=>[]
private def rows (a:ℕ):=(recipes a).map (fun w=>(w <<< 24)+1)
private def test (n a:ℕ):=YangPrefixCover.valid (star a) (star a &&& (2^(2^n)-1))
  1 (YangFiniteWitness.bound n) (rows a)
private def names:List ℕ:=[1,2,4,8,16,32,64,128,256,512,1024,2048]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem listed:(List.range 4096).all (fun a=> !decide ((2*a).bitIndices.length=1) || decide (a∈names))=true := by decide +kernel
private def works (a:ℕ):=tab.testBit a && (List.range 4).all (fun j=> test (9+j) a)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok0:works 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok1:works 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok2:works 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok3:works 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok4:works 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok5:works 32=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok6:works 64=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok7:works 128=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok8:works 256=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok9:works 512=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok10:works 1024=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok11:works 2048=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem allWork:names.all works=true := by simp only [names,List.all_cons,List.all_nil,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,Bool.and_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem insideMask {S:Finset ℕ} {n:ℕ} (s:S⊆Icc 1 n) : code S<2^n := by
  have raw:equivBitIndices.symm S<2^(n+1):=by
    change (∑ x ∈ S,2^x)<_
    have sub:S⊆range (n+1):=fun i hi=>mem_range.mpr (by have:=(mem_Icc.mp (s hi)).2;omega)
    have leq:=sum_le_sum_of_subset_of_nonneg (f:=fun x:ℕ=>(2:ℕ)^x) sub (by simp)
    have geom (k:ℕ):(∑ x ∈ range k,2^x)+1=2^k:=by
      induction k with
      | zero=>simp
      | succ k ih=>rw [sum_range_succ,pow_succ];omega
    have:=geom (n+1);omega
  rw [pow_succ] at raw
  unfold code;omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem singleton {n:ℕ} (lo:9≤n) (hi:n≤12) (F:Finset (Finset ℕ)) (fam:IsArithInterFamily n F)
    {A:Finset ℕ} (ain:A∈F) (one:A.card=1) : F.card≤YangFiniteWitness.bound n := by
  classical
  have sub {S:Finset ℕ} (s:S∈F) : S⊆Icc 1 n:=mem_powerset.mp (fam.1 s)
  have wide {S:Finset ℕ} (s:S∈F) : S⊆Icc 1 13 := fun x hx=>
    mem_Icc.mpr ⟨(mem_Icc.mp (sub s hx)).1,(mem_Icc.mp (sub s hx)).2.trans (by omega)⟩
  have limit {S:Finset ℕ} (s:S∈F) : code S<4096:=lt_of_lt_of_le (insideMask (sub s)) (Nat.pow_le_pow_right (by decide:0<2) hi)
  have short:(2*code A).bitIndices.length=1 := (card_code (wide ain)).trans one
  have name:=List.all_eq_true.mp listed (code A) (List.mem_range.mpr (limit ain))
  simp only [decide_eq_true short,Bool.not_true,Bool.false_or,decide_eq_true_eq] at name
  have worksA:=List.all_eq_true.mp allWork (code A) name
  simp only [works,Bool.and_eq_true] at worksA
  obtain ⟨self,success⟩:=worksA
  have checked:=List.all_eq_true.mp success (n-9) (List.mem_range.mpr (by omega))
  rw [show 9+(n-9)=n by omega] at checked
  have adj {S T:Finset ℕ} (s:S∈F) (t:T∈F) (ne:S≠T):tab.testBit (code S &&& code T)=true := by
    rw [←code_inter (wide s) (wide t)]
    exact liftAP (n:=13) (t:=tab) (by decide) (by decide +kernel) (inter_subset_left.trans (wide s)) (fam.2 S s T t ne)
  have bound:=YangPrefixCover.bounded checked (fun x hx=>by
    simp only [star,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hx
    omega) (F.image code) (by
      intro v hv
      obtain ⟨S,s,rfl⟩:=mem_image.mp hv
      have e:tab.testBit (code A &&& code S)=true :=by
        by_cases eq:A=S
        · simpa [←eq] using self
        · exact adj ain s eq
      have bit:(edgeF (code A)).testBit (code S)=true :=
        (YangBitCover.lookupFast_bit _ _ _ (by have:=limit s;omega)).trans e
      simp only [star,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (limit s),decide_eq_true (insideMask (sub s)),bit,Bool.and_self])
    (by
      intro v hv w hw ne
      obtain ⟨S,s,rfl⟩:=mem_image.mp hv
      obtain ⟨T,t,rfl⟩:=mem_image.mp hw
      exact adj s t (fun e=>ne (congrArg code e)))
  rwa [card_image_of_injOn (by intro S s T t e;exact code_injective (wide s) (wide t) e)] at bound
end YangFiniteStars

namespace YangIntervalSingle
open Finset OMA.S_arxiv_2607_23004
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem sufficient (n:ℕ) (lo:9≤n) (hi:n≤12) (F:Finset (Finset ℕ)) (h:IsArithInterFamily n F)
    (rest:(∀ S∈F,2≤S.card) → F.card≤YangFiniteWitness.bound n) : F.card≤YangFiniteWitness.bound n := by
  by_cases sized:∀ S∈F,2≤S.card
  · exact rest sized
  · push Not at sized
    obtain ⟨A,a,small⟩:=sized
    by_cases big:1<F.card
    · obtain ⟨T,t,ne⟩:=exists_mem_ne big A
      obtain ⟨z,d,k,hk,_,e⟩:=h.2 T t A a ne
      have hit:z∈T∩A:=by rw [e];exact mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩
      have pos:=card_pos.mpr (show A.Nonempty from ⟨z,(mem_inter.mp hit).2⟩)
      exact YangFiniteStars.singleton lo hi F h a (by omega)
    · unfold YangFiniteWitness.bound
      omega
end YangIntervalSingle

namespace YangRangeReflection
open Finset OMA.S_arxiv_2607_23004
variable {n : ℕ}
def mirror (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun x => (n+1)-x)
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem inside {S : Finset ℕ} (sub : S⊆Icc 1 n) : (mirror n) S⊆Icc 1 n := by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  have b:=mem_Icc.mp (sub hi)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem twice {S : Finset ℕ} (sub : S⊆Icc 1 n) : (mirror n) ((mirror n) S)=S := by
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp h
    obtain ⟨b,hb,rfl⟩:=mem_image.mp ha
    have l: b≤n := (mem_Icc.mp (sub hb)).2
    simpa only [show (n+1)-((n+1)-b)=b from by omega] using hb
  · intro h
    have l:= (mem_Icc.mp (sub h)).2
    exact mem_image.mpr ⟨(n+1)-x,mem_image.mpr ⟨x,h,rfl⟩,by omega⟩

set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem inter {S T : Finset ℕ} (ss : S⊆Icc 1 n) (st : T⊆Icc 1 n) :
    (mirror n) S ∩ (mirror n) T = (mirror n) (S∩T) := by
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp (mem_inter.mp h).1
    obtain ⟨b,hb,eq⟩:=mem_image.mp (mem_inter.mp h).2
    have la: a≤n := (mem_Icc.mp (ss ha)).2
    have lb: b≤n := (mem_Icc.mp (st hb)).2
    have same : b=a := by change (n+1)-b=(n+1)-a at eq;omega
    exact mem_image.mpr ⟨a,mem_inter.mpr ⟨ha,same ▸ hb⟩,rfl⟩
  · intro h
    obtain ⟨a,ha,rfl⟩:=mem_image.mp h
    exact mem_inter.mpr ⟨mem_image.mpr ⟨a,(mem_inter.mp ha).1,rfl⟩,
      mem_image.mpr ⟨a,(mem_inter.mp ha).2,rfl⟩⟩

set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem card {S : Finset ℕ} (sub : S⊆Icc 1 n) : ((mirror n) S).card=S.card :=
  card_image_of_injOn (by
    intro x hx y hy h
    change (n+1)-x=(n+1)-y at h
    have a: x≤n := (mem_Icc.mp (sub hx)).2
    have b: y≤n := (mem_Icc.mp (sub hy)).2
    omega)

set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem ap {S : Finset ℕ} (sub : S⊆Icc 1 n) (apS : IsAP S) : IsAP ((mirror n) S) := by
  obtain ⟨a,d,k,hk,hd,rfl⟩:=apS
  have last : a+(k-1)*d≤n := (mem_Icc.mp (sub (mem_image.mpr ⟨k-1,mem_range.mpr (by omega),rfl⟩))).2
  let b:=(n+1)-(a+(k-1)*d)
  have coord (i : ℕ) (hi : i<k) : b+(k-1-i)*d=(n+1)-(a+i*d) := by
    have eq := congrArg (fun t : ℕ => t*d) (show i+(k-1-i)=k-1 by omega)
    change (i+(k-1-i))*d=(k-1)*d at eq
    rw [Nat.add_mul] at eq
    dsimp [b];omega
  refine ⟨b,d,k,hk,hd,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hu
    have h:=mem_range.mp hi
    exact mem_image.mpr ⟨k-1-i,mem_range.mpr (by omega),coord i h⟩
  · intro hx
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
    have h:=mem_range.mp hj
    have g : k-1-j<k := by omega
    have e:=coord (k-1-j) g
    rw [show k-1-(k-1-j)=j from by omega] at e
    exact mem_image.mpr ⟨a+(k-1-j)*d,mem_image.mpr ⟨k-1-j,mem_range.mpr g,rfl⟩,e.symm⟩

set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem family {F : Finset (Finset ℕ)} (fam : IsArithInterFamily n F) :
    IsArithInterFamily n (F.image (mirror n)) ∧ (F.image (mirror n)).card=F.card := by
  have sub {S : Finset ℕ} (h : S∈F) : S⊆Icc 1 n := mem_powerset.mp (fam.1 h)
  constructor
  · constructor
    · intro S hs
      obtain ⟨U,u,rfl⟩:=mem_image.mp hs
      exact mem_powerset.mpr (inside (sub u))
    · intro S s T t ne
      obtain ⟨U,u,rfl⟩:=mem_image.mp s
      obtain ⟨V,v,rfl⟩:=mem_image.mp t
      rw [inter (sub u) (sub v)]
      exact ap (inter_subset_left.trans (sub u)) (fam.2 U u V v (fun eq => ne (congrArg (mirror n) eq)))
  · apply card_image_of_injOn
    intro S s T t eq
    simpa only [twice (sub s),twice (sub t)] using congrArg (mirror n) eq


end YangRangeReflection

namespace YangIntervalRank
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure YangRangeReflection

def key (v : ℕ) : ℕ :=
  let bs := v.bitIndices
  let span := bs.getLastD 0 - bs.headD 0
  let order := if bs.length=2 then 12-span else 14+(if YangPairKernel.tab.testBit v then 13 else 0)+span
  order*8192+v

def Ranked (n : ℕ) (F : Finset (Finset ℕ)) (A : Finset ℕ) :=
  2≤A.card ∧ A.card≤3 ∧ A∈F ∧
  key (code A) ≤ key (code (mirror n A)) ∧
  ∀ S∈F, 2≤S.card ∧ (S.card≤3 → key (code A)≤key (code S))

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem normalize {n : ℕ} (F : Finset (Finset ℕ)) (fam : IsArithInterFamily n F)
    (sizes : ∀ S∈F,2≤S.card) (short : ∃ S∈F,S.card≤3) :
    ∃ G : Finset (Finset ℕ), IsArithInterFamily n G ∧ G.card=F.card ∧ ∃ A, Ranked n G A := by
  classical
  let R:=F.image (mirror n)
  have sub {S : Finset ℕ} (s:S∈F) : S⊆Icc 1 n := mem_powerset.mp (fam.1 s)
  have fixed:=family fam
  let both:=F∪R
  let candidates:=both.filter (fun S=>S.card≤3)
  have inh : candidates.Nonempty := by
    obtain ⟨S,s,sz⟩:=short
    exact ⟨S,mem_filter.mpr ⟨mem_union_left _ s,sz⟩⟩
  obtain ⟨A,ain,hmin⟩:=candidates.exists_min_image (fun S=>key (code S)) inh
  obtain ⟨ab,sz⟩:=mem_filter.mp ain
  have big {S : Finset ℕ} (s:S∈both) : 2≤S.card := by
    rcases mem_union.mp s with f|r
    · exact sizes S f
    · obtain ⟨T,t,rfl⟩:=mem_image.mp r
      simpa [card (sub t)] using sizes T t
  have back : mirror n A∈both ∧ (mirror n A).card≤3 := by
    rcases mem_union.mp ab with f|r
    · exact ⟨mem_union_right _ (mem_image_of_mem _ f),by simpa [card (sub f)] using sz⟩
    · obtain ⟨S,s,rfl⟩:=mem_image.mp r
      rw [twice (sub s)]
      exact ⟨mem_union_left _ s,by simpa [card (sub s)] using sz⟩
  have rem : ∀ S∈both,2≤S.card ∧ (S.card≤3 → key (code A)≤key (code S)) :=
    fun S h=>⟨big h,fun ss=>hmin S (mem_filter.mpr ⟨h,ss⟩)⟩
  have mir:=hmin (mirror n A) (mem_filter.mpr back)
  rcases mem_union.mp ab with h|h
  · exact ⟨F,fam,rfl,A,big ab,sz,h,mir,fun S s=>rem S (mem_union_left _ s)⟩
  · exact ⟨R,fixed.1,fixed.2,A,big ab,sz,h,mir,fun S s=>rem S (mem_union_right _ s)⟩
end YangIntervalRank

namespace YangIntervalRankCheck
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure YangPairKernel YangIntervalRank
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem prefixSmall {S : Finset ℕ} {n:ℕ} (h:S⊆Icc 1 n) : equivBitIndices.symm S < 2^(n+1) := by
  change (∑ x ∈ S, 2^x) < _
  have sub : S⊆range (n+1) := fun i hi => mem_range.mpr (by have := (mem_Icc.mp (h hi)).2; omega)
  have leq := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (2:ℕ)^x) sub (by simp)
  have geom (k : ℕ) : (∑ x ∈ range k, 2^x)+1=2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have := geom (n+1)
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem codedAP {S : Finset ℕ} (sub : S⊆Icc 1 13) (h : IsAP S) : tab.testBit (code S)=true :=
  liftAP (n:=13) (t:=tab) (by decide) (by decide +kernel) sub h
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem close {n a p q d k : ℕ} {rows : List ℕ} (hn:n≤12)
    (checked : YangPrefixCover.valid p q d k rows=true) (small : p<2^8192)
    (covers : (List.range (2^n)).all (fun v=> !(decide (2≤(2*v).bitIndices.length ∧ ((2*v).bitIndices.length≤3 → key a≤key v) ∧ v≠a) && tab.testBit (v &&& a)) || q.testBit v)=true)
    (F : Finset (Finset ℕ)) (h : IsArithInterFamily n F) (A : Finset ℕ) (rk : Ranked n F A)
    (ac : code A=a) : F.card≤k+1 := by
  classical
  obtain ⟨_,_,ha,_,per⟩ := rk
  have sub {S : Finset ℕ} (s:S∈F) : S⊆Icc 1 n := mem_powerset.mp (h.1 s)
  have wide {S : Finset ℕ} (s:S∈F) : S⊆Icc 1 13 := fun z hz =>
    mem_Icc.mpr ⟨(mem_Icc.mp (sub s hz)).1,(mem_Icc.mp (sub s hz)).2.trans (by omega)⟩
  have edge {S T : Finset ℕ} (s:S∈F) (t:T∈F) (ne:S≠T) : tab.testBit (code S &&& code T)=true := by
    rw [←code_inter (wide s) (wide t)]
    exact codedAP (inter_subset_left.trans (wide s)) (h.2 S s T t ne)
  let G:=F.erase A
  let V:=G.image code
  have limited (j : ℕ) (hj:p.testBit j=true) : j<8192 := by
    by_contra! big
    have e:=Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) big))
    simp [e] at hj
  have cap := YangPrefixCover.bounded checked limited V (by
    intro v hv
    obtain ⟨S,hs,rfl⟩:=mem_image.mp hv
    obtain ⟨ne,s⟩:=mem_erase.mp hs
    have sm:=prefixSmall (sub s)
    rw [pow_succ] at sm
    have own : code S < 2^n := by unfold code; omega
    have neq : code S≠a := by
      rw [←ac];exact fun e=>ne (code_injective (wide s) (wide ha) e)
    have meet:=edge s ha ne
    rw [ac] at meet
    have test:=List.all_eq_true.mp covers (code S) (List.mem_range.mpr own)
    have choose : 2≤(2*code S).bitIndices.length ∧ ((2*code S).bitIndices.length≤3 → key a≤key (code S)) ∧ code S≠a := by
      rw [card_code (wide s),←ac]
      exact ⟨(per S s).1,(per S s).2,fun e=>neq (e.trans ac)⟩
    simpa only [decide_eq_true choose,meet,Bool.true_and,Bool.not_true,Bool.false_or] using test)
    (by
      intro v hv w hw ne
      obtain ⟨S,s,rfl⟩:=mem_image.mp hv
      obtain ⟨T,t,rfl⟩:=mem_image.mp hw
      exact edge (mem_erase.mp s).2 (mem_erase.mp t).2 (fun e=>ne (congrArg code e)))
  have eq : V.card=G.card := card_image_of_injOn (by
    intro S s T t e;exact code_injective (wide (mem_erase.mp s).2) (wide (mem_erase.mp t).2) e)
  have er : G.card=F.card-1 := card_erase_of_mem ha
  omega

def flip (n a : ℕ) := code (YangRangeReflection.mirror n (equivBitIndices (2*a)))
def listed (n : ℕ) (cs : List ℕ) : Bool :=
  (List.range (2^n)).all (fun v=> !(decide (2≤(2*v).bitIndices.length ∧ (2*v).bitIndices.length≤3 ∧ key v≤key (flip n v))) || decide (v∈cs))
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem member {n : ℕ} (hi : n≤12) (cs : List ℕ) (ok : listed n cs=true)
    (F : Finset (Finset ℕ)) (h : IsArithInterFamily n F) (A : Finset ℕ) (rk : Ranked n F A) : code A∈cs := by
  obtain ⟨lo,size,ha,mir,_⟩:=rk
  have sub : A⊆Icc 1 n := mem_powerset.mp (h.1 ha)
  have wide : A⊆Icc 1 13 := fun j hj=>mem_Icc.mpr ⟨(mem_Icc.mp (sub hj)).1,(mem_Icc.mp (sub hj)).2.trans (by omega)⟩
  have sm:=prefixSmall sub
  rw [pow_succ] at sm
  have own : code A<2^n := by unfold code; omega
  have flip_eq : flip n (code A)=code (YangRangeReflection.mirror n A) := by
    rw [flip,twice_code wide,equivBitIndices.apply_symm_apply]
  have test:=List.all_eq_true.mp ok (code A) (List.mem_range.mpr own)
  have criterion : 2≤(2*code A).bitIndices.length ∧ (2*code A).bitIndices.length≤3 ∧ key (code A)≤key (flip n (code A)) := by
    rw [card_code wide,flip_eq];exact ⟨lo,size,mir⟩
  simpa only [decide_eq_true criterion,Bool.not_true,Bool.false_or,decide_eq_true_eq] using test
end YangIntervalRankCheck

namespace YangIntervalTail
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure YangPairKernel YangIntervalRank
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem prefixSmall {S : Finset ℕ} {n:ℕ} (h:S⊆Icc 1 n) : equivBitIndices.symm S < 2^(n+1) := by
  change (∑ x ∈ S, 2^x) < _
  have sub : S⊆range (n+1) := fun i hi => mem_range.mpr (by have := (mem_Icc.mp (h hi)).2; omega)
  have leq := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (2:ℕ)^x) sub (by simp)
  have geom (k : ℕ) : (∑ x ∈ range k, 2^x)+1=2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have := geom (n+1)
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem codedAP {S : Finset ℕ} (sub : S⊆Icc 1 13) (h : IsAP S) : tab.testBit (code S)=true :=
  liftAP (n:=13) (t:=tab) (by decide) (by decide +kernel) sub h

def Eligible (F : Finset (Finset ℕ)) (t : ℕ) := ∀ S∈F,2≤S.card ∧ (S.card≤3 → t≤key (code S))
def includes (n t q : ℕ) := (List.range (2^n)).all (fun v=>
  !(decide (2≤(2*v).bitIndices.length ∧ ((2*v).bitIndices.length≤3 → t≤key v))) || q.testBit v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem close {n t p q d k : ℕ} {rs : List ℕ} (hn:n≤12) (checked:YangPrefixCover.valid p q d k rs=true)
    (small:p<2^8192) (test:includes n t q=true) (F : Finset (Finset ℕ)) (h:IsArithInterFamily n F) (e:Eligible F t) : F.card≤k := by
  classical
  have sub {S : Finset ℕ} (s:S∈F) : S⊆Icc 1 n := mem_powerset.mp (h.1 s)
  have wide {S : Finset ℕ} (s:S∈F) : S⊆Icc 1 13 := fun j hj =>
    mem_Icc.mpr ⟨(mem_Icc.mp (sub s hj)).1,(mem_Icc.mp (sub s hj)).2.trans (by omega)⟩
  have lim (x : ℕ) (hx:p.testBit x=true) : x<8192 := by
    by_contra! big
    have no:=Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0<2) big))
    simp [no] at hx
  have b:=YangPrefixCover.bounded checked lim (F.image code) (by
    intro x hx
    obtain ⟨S,s,rfl⟩:=mem_image.mp hx
    have sm:=prefixSmall (sub s)
    rw [pow_succ] at sm
    have own : code S<2^n := by unfold code; omega
    have yes:=List.all_eq_true.mp test (code S) (List.mem_range.mpr own)
    have prop : 2≤(2*code S).bitIndices.length ∧ ((2*code S).bitIndices.length≤3 → t≤key (code S)) := by
      rw [card_code (wide s)]
      exact e S s
    simpa only [decide_eq_true prop,Bool.not_true,Bool.false_or] using yes)
    (by
      intro x hx y hy ne
      obtain ⟨S,s,rfl⟩:=mem_image.mp hx
      obtain ⟨T,u,rfl⟩:=mem_image.mp hy
      rw [←code_inter (wide s) (wide u)]
      exact codedAP (inter_subset_left.trans (wide s)) (h.2 S s T u (fun h=>ne (congrArg code h))))
  rwa [card_image_of_injOn (by intro x hx y hy eq;exact code_injective (wide hx) (wide hy) eq)] at b

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem finish {n t : ℕ} (lo:9≤n) (hi:n≤12)
    (tail : ∀ F : Finset (Finset ℕ), IsArithInterFamily n F → Eligible F t → F.card≤YangFiniteWitness.bound n)
    (early : ∀ F : Finset (Finset ℕ), IsArithInterFamily n F → ∀ A, Ranked n F A →
       key (code A)<t → F.card≤YangFiniteWitness.bound n)
    (F : Finset (Finset ℕ)) (h:IsArithInterFamily n F) : F.card≤YangFiniteWitness.bound n := by
  apply YangIntervalSingle.sufficient n lo hi F h
  intro sizes
  by_cases has : ∃ S∈F,S.card≤3
  · obtain ⟨G,g,eq,A,ra⟩:=normalize F h sizes has
    rw [←eq]
    by_cases low:key (code A)<t
    · exact early G g A ra low
    · exact tail G g (fun S s=>⟨(ra.2.2.2.2 S s).1,fun short=>le_trans (by omega) ((ra.2.2.2.2 S s).2 short)⟩)
  · exact tail F h (fun S s=>⟨sizes S s,fun short=>(has ⟨S,s,short⟩).elim⟩)
end YangIntervalTail

namespace YangIntervalTree
open Finset
open YangFiniteRange
abbrev Good (V : Finset ℕ) := ∀ x∈V,∀ y∈V,x≠y → edge x y=true
def Bound (p k : ℕ) := ∀ V : Finset ℕ, (∀ x∈V,p.testBit x=true) → Good V → V.card≤k
def inverseMask (p q : ℕ) := p ^^^ (p &&& q)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem inverseBit (p q i : ℕ) : (inverseMask p q).testBit i = (p.testBit i && !q.testBit i) := by
  simp only [inverseMask,Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit i <;> cases q.testBit i <;> rfl

def edgeMask (v : ℕ) := YangPairKernel.edgeF v
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem edgeBit {x v : ℕ} (h : x<8192) : (edgeMask v).testBit x = edge v x := by
  exact YangBitCover.lookupFast_bit v YangPairKernel.tab x h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem branch {p k v : ℕ} (small : ∀ x,p.testBit x=true → x<8192)
    (away : Bound (inverseMask p (2^v)) (k+1)) (uses : Bound (inverseMask p (2^v) &&& edgeMask v) k) : Bound p (k+1) := by
  intro V hv adj
  by_cases h : v∈V
  · have sub := uses (V.erase v) (by
      intro x hx
      obtain ⟨ne,hx⟩:=mem_erase.mp hx
      simp only [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨by simp [inverseBit,hv x hx,Ne.symm ne], (edgeBit (small x (hv x hx))).trans (adj v h x hx ne.symm)⟩)
      (fun _ hx _ hy ne => adj _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 ne)
    rw [card_erase_of_mem h] at sub
    omega
  · apply away V _ adj
    intro x hx
    have ne : x ≠ v := fun e => h (e ▸ hx)
    simp [inverseBit,hv x hx,Ne.symm ne]

def maskOf (xs : List ℕ) : ℕ := xs.foldr (fun x z => 2^x ||| z) 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem bit_maskOf (xs : List ℕ) (x : ℕ) : (maskOf xs).testBit x=true ↔ x∈xs := by
  induction xs with
  | nil => simp [maskOf]
  | cons v vs ih =>
    change (2^v ||| maskOf vs).testBit x=true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def stable : List ℕ → Bool
  | [] => true
  | v::xs => xs.all (fun x=> !edge v x) && stable xs
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem independent {xs : List ℕ} (h : stable xs=true) :
    ∀ x∈xs,∀ y∈xs,x≠y → edge x y=false := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have h' : (xs.all (fun x=> !edge v x)=true) ∧ stable xs=true := by simpa only [stable,Bool.and_eq_true] using h
    obtain ⟨one,two⟩:=h'
    have ha := List.all_eq_true.mp one
    intro x hx y hy ne
    by_cases ex : x=v
    · subst x
      have tail := (List.mem_cons.mp hy).resolve_left ne.symm
      simpa using ha y tail
    · have tx := (List.mem_cons.mp hx).resolve_left ex
      by_cases ey : y=v
      · subst y
        rw [show edge x v=edge v x from by simp [edge,Nat.and_comm]]
        simpa using ha x tx
      · exact ih two x tx y ((List.mem_cons.mp hy).resolve_left ey) ne
def packed (rs : List ℕ) := rs.foldr (· ||| ·) 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem in_packed (rs : List ℕ) (x : ℕ) : (packed rs).testBit x=true ↔ ∃ r∈rs,r.testBit x=true := by
  induction rs with
  | nil => simp [packed]
  | cons r rs ih =>
    change (r ||| packed rs).testBit x=true ↔ _
    simp [Nat.testBit_or, ih]
def Safe (r : ℕ) := ∀ x,r.testBit x=true → ∀ y,r.testBit y=true → x≠y → edge x y=false
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem knownSafe {vs : List ℕ} (h : stable vs=true) : Safe (maskOf vs) := by
  exact fun x hx y hy => independent h x ((bit_maskOf vs x).mp hx) y ((bit_maskOf vs y).mp hy)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem cover_sound (rs : List ℕ) (safe : ∀ r∈rs, Safe r) : Bound (packed rs) rs.length := by
  intro V incl adj
  induction rs generalizing V with
  | nil =>
    have e : V=∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa [packed] using incl x hx
    simp [e]
  | cons r rs ih =>
    let U:=V.filter (fun x=>r.testBit x=true)
    let W:=V.filter (fun x=>¬ r.testBit x=true)
    have one : U.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra ne
      obtain ⟨a,b⟩:=mem_filter.mp hx
      obtain ⟨c,d⟩:=mem_filter.mp hy
      have h:=safe r List.mem_cons_self x b y d ne
      rw [adj x a y c ne] at h
      contradiction
    have two : W.card≤rs.length := by
      apply ih (fun t ht => safe t (List.mem_cons_of_mem _ ht)) W _ (fun _ hx _ hy ne => adj _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne)
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      have hh := incl x a
      change (r ||| packed rs).testBit x=true at hh
      exact (show r.testBit x=true ∨ (packed rs).testBit x=true by simpa only [Nat.testBit_or,Bool.or_eq_true] using hh).resolve_left b
    have parts:=card_filter_add_card_filter_not (s:=V) (fun x=>r.testBit x=true)
    change U.card+W.card=V.card at parts
    simp only [List.length_cons]
    omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem weaker {p q k l : ℕ} (h : Bound q k) (hk:k≤l) (hp:p &&& q=p) : Bound p l := by
  intro V incl adj
  apply Nat.le_trans (h V _ adj) hk
  intro x hx
  have eq:=congrArg (fun s:ℕ=>s.testBit x) hp
  rw [Nat.testBit_and,incl x hx] at eq
  simpa using eq
abbrev Row := ℕ × ℕ
inductive Tree where
  | leaf (i : ℕ)
  | fork (v : ℕ) (without withMember : Tree)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original {n k : ℕ} (hn : n≤12) (h : Bound (2^(2^n)-1) k)
    (F : Finset (Finset ℕ)) (fam : OMA.S_arxiv_2607_23004.IsArithInterFamily n F) : F.card≤k := by
  apply YangFiniteRange.original hn (List.range (2^n)) (fun x hx=>List.mem_range.mpr hx) _ F fam
  intro V inside adj
  exact h V (fun v hv=>by simp [Nat.testBit_two_pow_sub_one,List.mem_range.mp (inside v hv)]) adj
end YangIntervalTree

namespace YangLowBits
open YangIntervalTree
def tree (atNode : ℕ→ℕ) (nodeWidth : ℕ) : ℕ→ℕ→Tree
  | 0,_ => .leaf 0
  | h+1,i =>
    let x:=atNode i
    if x%2=0 then .leaf (x/2) else
      .fork ((x >>> 1)%256) (tree atNode nodeWidth h ((x >>> 9)%2^nodeWidth))
        (tree atNode nodeWidth h (x >>> (9+nodeWidth)))
end YangLowBits

namespace YangColourLeaf
open YangIntervalTree
-- Greedy colour choices concern only the eight low coordinates. Their resulting
-- classes are checked independently against the original progression predicate.
private def planes : Array ℕ := #[0x5555555555555555555555555555555555555555555555555555555555555555, 0x3333333333333333333333333333333333333333333333333333333333333333, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff, 0xffffffffffffffff0000000000000000ffffffffffffffff, 0xffffffffffffffffffffffffffffffff]
private def nearby (v:ℕ) := (List.range 8).foldl (fun t i=>
  if v.testBit i then t else let lo:=t &&& ((planes[i]?).getD 0); lo ||| (lo <<< (2^i))) 0xd1010001000000010000050100050117d101000100310317d1010517d137d7fe
private def firstFit (v m:ℕ) : List (ℕ × List ℕ) → List (ℕ × List ℕ)
  | [] => [(m,[v])]
  | (b,c)::cs => if b.testBit v then (b,c)::firstFit v m cs else (b ||| m,v::c)::cs
private def place (v:ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, [] => [[v]]
  | 0, c::cs => (v::c)::cs
  | i+1, [] => []::place v i []
  | i+1, c::cs => c::place v i cs
def paint (order : List ℕ) (p hint : ℕ) : List (List ℕ) :=
  let vs:=order.filter p.testBit
  if hint=0 then (vs.foldl (fun cs v=>firstFit v (nearby v) cs) []).map Prod.snd else
    ((vs.foldl (fun (s:ℕ × List (List ℕ)) v=>(s.1/32,place v (s.1%32) s.2)) (hint-1,[])).2).filter (fun c=> !c.isEmpty)
def leafCheck (order : List ℕ) (p k hint : ℕ) :=
  let cs:=paint order p hint
  decide (cs.length≤k ∧ p &&& packed (cs.map maskOf)=p) && cs.all stable
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem leaf_sound {order : List ℕ} {p k hint : ℕ} (h:leafCheck order p k hint=true) : Bound p k := by
  let cs:=paint order p hint
  have eq:(cs.length≤k ∧ p &&& packed (cs.map maskOf)=p) ∧ cs.all stable=true := by
    simpa only [leafCheck,cs,Bool.and_eq_true,decide_eq_true_eq] using h
  have safe:=cover_sound (cs.map maskOf) (by
    intro r hr
    obtain ⟨vs,ins,rfl⟩:=List.mem_map.mp hr
    exact knownSafe (List.all_eq_true.mp eq.2 vs ins))
  exact weaker safe (by simpa using eq.1.1) eq.1.2
def walk (leaf : ℕ→ℕ→ℕ→Bool) : Tree → ℕ → ℕ → Bool
  | .leaf i,p,k=>leaf p k i
  | .fork v l r,p,k=>
    let q:=inverseMask p (2^v)
    match k with
    | 0=>false
    | h+1=>walk leaf l q (h+1) && walk leaf r (q &&& edgeMask v) h
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem walk_sound (leaf : ℕ→ℕ→ℕ→Bool) (valid:∀ p k i,leaf p k i=true → Bound p k)
    (t:Tree) (p k:ℕ) (small:∀ x,p.testBit x=true → x<8192) (yes:walk leaf t p k=true) : Bound p k := by
  induction t generalizing p k with
  | leaf i=>exact valid p k i yes
  | fork v l r il ir=>
    cases k with
    | zero=>simp [walk] at yes
    | succ k=>
      simp only [walk,Bool.and_eq_true] at yes
      apply branch small
      · apply il _ _ _ yes.1
        intro x hx
        simp only [inverseBit,Bool.and_eq_true] at hx
        exact small x hx.1
      · apply ir _ _ _ yes.2
        intro x hx
        simp only [Nat.testBit_and,inverseBit,Bool.and_eq_true] at hx
        exact small x hx.1.1
end YangColourLeaf

namespace YangPaint7
open YangColourLeaf YangIntervalTree
private def order : List ℕ := [7,14,21,28,42,56,73,84,112,15,30,60,85,120,11,13,19,22,23,25,26,29,35,37,38,41,44,46,49,50,52,58,67,69,70,74,76,81,82,88,92,97,98,100,104,116,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,39,43,53,57,71,75,77,78,86,89,105,106,113,114,31,62,124,27,45,51,54,83,90,93,99,101,102,108,47,61,79,87,94,117,121,122,55,59,107,110,118,63,126,91,103,109,115,1,2,4,8,16,32,64,95,125,111,119,123,127,0]
private def hints : Array ℕ := #[0x0,0x15934c63c822419b29b0d239e35999a664c913cccd8d96e32693934a0851417c11663a2c732c6899697914aab665850e82c9cf51ca21852322c41,0x3c4e84dae71d2e535285c94b78dc7740e9349626212d3c54a8a86f73604590eb4b10c319e58c0882944008461,0x4d9189e8c65225a39475a22b1bca4a469234a0959c2553e117b86d434e55116942e4d9b1c67a92c3080120063,0x145f352a939adc79ade562a3354e506c51023e4c92d6c5a5e6314874202e325d16a54c221401844339403,0x16694e6d308d37c67259a8644ea78ce305c9af7994f2888e742304c66c3b24d31de6431484ac4a8356a0142320c02,0x91d0554be69a9c35819454c895a3dd243a13a2a2e9a9916c0c54c908285675bd84021a22046039844,0xa0a6d1529111e93956628ca8084db23d2a23a572a28868152d945c87458d11d697826f8298b4214e4bd8a08c0619482,0x92f39a735a8706056b9b4ae4461173e4c91d7141c87305ac9a94b1b530795c45140048d0230825,0x24554852a4c1505c8b00424b9ad49351a8651d523eb16464b7b8e33c9687ccc9a108d020b03298719141681c228824,0x1e5161e4d61d2e5b0f2635a75820ca2c537b1872a692721c9812af58db36c4cc0ad82794e093a064a11050486528602c442,0x4d0aac8854a509529086a4ca6b04f3a9c94d2157121562e078d1635bc2a609519ba54420ed4986e404002924533c44,0x1a10a1a66699d32ca444a4cf58d0c7b26e725c5128865c1f1035aa7b44109c0839465,0x20a9504f8040b9416644dc0a09b18a9b2704724920861a6f32ca920cc7689c9628e6,0x2ba452ae4f91e52ab8b19148e1b4b16ca47ab96e3150da81437b22f0d1278d54e83db0334a448d2844d615406b9980c11042,0x11b2912844b1cd434912393284a6a126686d1ac5988a5a2857322e9b9238a0106bd62254903486c528f102c673982079442,0x1233ccd8b24b340697c1c444652519cc7a62d5b5704162f028ed218e650d254b182580e5108201a082,0x30235295960469daf990f194a9382e0b3152ca38ef185e3546247310968d0850440300a3,0x1134185a1cb061d89825a82298a3ba0f9ad663b5c03b252814a90b62851088580a813c2301844,0x8804686a9848b50c52ca08222e4a28f691ab24655356905aa7251d53139e9a34a603d8c42e0639dc461881182432a442,0x92a6e6cceb545f373d486292d9c5ce530485c28a3a60f54e2b9292f414e93520d69c91932424b9cf5314842ead2398b19841200a4,0x9ad6d8d0e66962f5ba8ba29915b5ce834c95d0d0754e3aae266a98f41647525908a4e38cdb46514e749e69aca64b58b3104808065,0x51c32c5b38d4459c50d395a96b24f491f4ad212942605982a62907711223c5b1628a479560490b0189c332021,0x11280aa4c92a91825491a72b9296496f9a1d19c26d92a0fa2844825758a4ee61a8f6a1050c964145001858331c03,0x2866d10b69a267515441cd034aad5256c8c174150ed71e8821a638cdcb9155044850641c77d54859926611aa9a5b10bd0d010af18802,0x1a43b66b99da45a90d210e92cd67735a38a4e8392093a8af8a1c4715846b235918b09ca01599eea258a2b5a38a62741c813310400a821bc02,0x1663ba27a99ea31e6773ab339a273b9ea5110734d6d7c1a7339e63ba2e8c92d19530550537a88c420e65ba51a41326c1b562d064b02011484,0xa9089252844b68f215292110424e8b4b5e38cce522e0b441044a633211cc830e68cdb23152f1aa3199d054116b7359283e14551272a82e00863,0x1e321d6aba8d1590d8d2b56e345ec9ca8b839ed9d0a3429696896e8180c605f1544e910144384c24148a,0x1297892c499308c14d84e8f8ae4a74cec11ce91acd0021f26b9a538c012a08311825,0x831aa7accd5a1a679acc629d15338eda0ce5344cd33e262a2076396e3a16d6c5cca40442be747bca972a2a8a20d19ce661a4baa54c5c88208c02]
private def nodes : Array ℕ := #[0x1615218000000504c9200000000000608881a40000141e1cad00000406862bc0000001610970a092880000000000000e0c51000000028231400000c060447000002008001c000000000002,0x16963f4000034564c3f2a29418000000a09d6200001800000b129128c908c9600000000000a108f26c807d6e0000000000090e8e27c0000203634110000000c8c2c400001c2e24bb,0x4645468000001110d5e000000000000209d19500fca60000203e3d588000000f0ec8600000000000f1c9a18ce0dc7e0000003635588000000000038665c6732310a8000000c0bcb6000000,0x91716d0a0000005a59038000001615d3a0000005655278000089514c1a00000052510a8000001413d1e0000004e4d228000001312cd60000004a49718000001211da6000000,0x7675488000001d1cdd200000000001638b70a5c1bc6a00000000001536b60c4000050d6c8b36a69608000001a19d22000000666534800000000004cc68475625d6ab0b010c000000bebc0d,0x8e8d32800000000006917142500001944c00b6221d620000008685188000002120d460000008281318000000000060fefcfb0000003ebd0ddf1ed9e0000000000173cbc104000000eee4a7,0x52d108e928c6a00000000001e50c91ee827c6a00003a9e9d448000002726c4a0000009a990a8000002625c0e0000009695488000002524c9200000000001c48c818400006d1f18a1,0x14f4c21]
private def node (i:ℕ):=(((nodes[i/24]?).getD 0) >>> (25*(i%24)))%2^25
private def root:=YangLowBits.tree node 8 35 168
private def leaf (p k i:ℕ):=leafCheck order p k ((hints[i]?).getD 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original (F : Finset (Finset ℕ)) (fam:OMA.S_arxiv_2607_23004.IsArithInterFamily 7 F) : F.card≤23 := by
  apply YangIntervalTree.original (by decide) _ F fam
  apply walk_sound leaf (fun _ _ _ yes=>leaf_sound yes) root
  · intro x hx
    simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hx
    exact lt_of_lt_of_le hx (by decide)
  · decide +kernel
end YangPaint7

namespace YangPaint8
open YangColourLeaf YangIntervalTree
private def order : List ℕ := [7,14,21,28,42,56,73,84,112,146,168,224,15,30,60,85,120,170,240,11,13,19,22,23,25,26,29,35,37,38,41,44,46,49,50,52,58,67,69,70,74,76,81,82,88,92,97,98,100,104,116,131,133,134,137,138,140,145,148,152,161,162,164,176,184,193,194,196,200,208,232,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,39,43,53,57,71,75,77,78,86,89,105,106,113,114,135,142,147,149,150,154,156,169,172,178,201,210,212,225,226,228,31,62,124,248,27,45,51,54,83,90,93,99,101,102,108,139,141,153,163,165,166,177,180,186,195,197,198,202,204,209,216,47,61,79,87,94,117,121,122,158,174,188,234,242,244,143,151,171,213,233,241,55,59,107,110,118,157,185,214,220,236,63,126,252,91,103,109,115,155,167,173,179,181,182,199,203,205,206,211,217,218,227,229,230,1,2,4,8,16,32,64,128,95,125,190,250,159,249,175,245,111,119,123,187,189,215,221,222,235,238,246,207,243,183,237,127,254,219,231,191,253,223,251,239,247,255,0]
private def hints : Array ℕ := #[0x0,0x59f5b1a9bcc0d6544d6d0af5ad295a18a7338dbe2a2e7447634f5ad664ca5e954974b96cc8c72b99ee76229f18e8f9c31c79284b6d2158e2f4aa52643263791b05c4aa9c34e5be5865ec98ad07080a410c21,0x5e9ad58107eb54770f276a46d2e6db3b4f3073bcd147d42f992d8b7ce926d9d2ab934accf8ae77684a26304888e5a45bd8351e90badaa8b6cc99df2ab9c9431474a04028c05088c5,0xaaae1994c5162ba2a2452e8950b93f0ab5b39ab3779e2132daa94a44d2bb512a16720c885bf0a53ac081254652675020c300233844d33e58,0xb79d6e2c02eb2deb7a5ed5baa848ce772ef84c68f845527bab263d9ca867ad729626e6f8b52dd8ce7c2250a64378666e746b202c2a7a18cb14e070165308851106933558,0x1ce72d43f373e5ac664f5a7d17c9c82f696985eed79bce686988d3dd4a9934ae32c8e759b0e529eef3bce415a8f12aec8809ce85307a55e83348d61151701842006230c292a54c,0x5ae35bad727a8e55ae558c78faae4dbc8890cd6c7c172ad4aba11cf7ace12ca516288b5a5d3605af84356d8133d523c1ee97ade552ae14c916d74e38b9c2d7bd467658ad59074a259799284186020c5828403,0x5816b8109c8c4310014ae2d64797145ae21832399196372e1cc3ca5429ea85d5a98c211dde7684af5c9f9a7cb2a50d87b3668a01cf73578be8d0dd0a9b22310a98f315612092110c0623270,0x3b39da9d1c92107658ecbf466e167cea977b5d9432517cf5153b065e2ca6dad42eaf48ba55a05297a20c3cf4433a131b56fc08ca9556943446080450148c1a0ea,0x146009577a94f86e2a338682dd468c1576ce317edf5a4139ceb12786dac56d865f9bd1d301a005bb5ca3a9e634e4ca12348213299c0e3110d111815946b13821,0x107414209d2e8960d74886730ce84e51b062529d26712123ad32915d58c0c6d4df06299978f1a222b5b4f2fb50d2606e529d696d51621a8d9eb13781c48454361c45598047081450c284aefa,0x125aee85de4ba08edaadd55ae5785967445486390b33e752d6db5af32862353d1a5b54cc7bc0e1cee845e1153141569ec33b76df0e82d63b5c24f03869c4ce83d1b215e13c44cccab245a50621043480256d342,0x753098410dd07899490f6b298c26108e70ae1e0d451a9563122bc83aa5ed838ea915b0854793c5345e78c16f336de5b6730ac3a50d2e1198cd645aa78a5267aca543da4651d451926406e30104009e63,0x35aab1dcd6eaaade72d22547ab9ab851b6b248c54d8f84757c5aaf9a1d089cc66c989200457256a50e8c99cafaca2b5dcc050ca14100810c27,0x459090da95b49b33b595752c342a8d7485094dad3a0799aaf55b9938bb95c1e8fc60bb8ce4425852bb5681be016232a526ebab1f49c22e71c0a4b0fad18a33142911321,0x38a07398e31359b1b071cf8197887b9ec610b25a6b16ceb333672ac757dc719bd19983ce0720851dd8b59149422d28e5a72be8a5596d9882918406119d1,0x9cd4fd02738de4a60db37ba1cd41cfb2a7abe64b650336b073722d193c70b2ecec2373ab60a81ebb7620bbc4b6c9b5cbc9ef6a696c642644e714b1a05c98382aa4abd2648d75110a1a140711d07,0xac55154d7163191998656567390a716316bac1718ce6c55669101a5645872eab59423872d93a321475f7843e573eacbae45168cba8d9184c8cb3db9355c937ba0a6352b20034091e680c482a5ba,0x170bc610bc6a484a90ac2f78d2098424080646156b0bda93711169ccb693990ac24f7b1a2c5d16cad4a599d18b134c3daa4804309ca33948933510,0x28a92d43084f99298a8c54b6ce423b98c5aa228a6152229189f723b67253dedde71cbeb85c3eb0a98060d853868624315b6548b5d0f3c662a752567a5a059d4d026e519428219c3,0x16409e84594fb45f93c5967d910c1def7117652279ca1a08d6890de9b94b06deafa535873c1ee22ee555631c2499b3161751089d4f05066d10cc51980914241,0xa54da1019087194a2914aaa90c691b13288663568110a6ab896aa5074114d6bd788ba0a3667055695cd2f1deb0d1e37a3b0ec6ce481360b760a5b162f31a575c2ae22af44a7213a0c4785201840313357,0x25c97d0047262e7492eb1b8d4c9d695234761ceb8e5c326527492cb61d27c2d15c96d6a774a4d2ad50bb6f2a7cde38b6755761d71a10c7d8ebc98cd33e14150129ac6a2a5310a18d10e0120aa15140723349,0x118ac3718d968c54b952cca0191238516c5f95529b85757be352c5f2cdcc487206911a64541917ad753cf32536cea544b3a881015e1298674a1b1,0x2d5a3d768b168711156bed64beabb51eba1a208456c4edfa4540ec2204b598c5bf488a9c4a0db1819158be8c4ee4f59b5a4cc418078d2ba951006076112812e8ae5abb518c3ef315bf06e694a48c7961d69928e5118a1202f4,0x3bdeec69ae949fb75aad1f11a749d28b64d2edcede64d18c38422a58c59583ac7c49cf735aadeb3294589a5f89bb45342ac71856b4560f7366a2836f9eaf88f247b199932d40d072631045a0869a920c,0x211861af9697ad396fd654c18df89488f7ce1469df2cd56e745f05a95695b0ecdecc38c35c4aae8a4979c1a9abe343b54a5cd890242b298444086829981,0x461076aab7421075dd234db575570741cbcddcea2e1231ad34b735b620e95dd65ba71a45706a18f9b0ad4c8d6ba6ce9c6948ab157b6105a24450d6829c46080e5,0x39dbae35873c9112b4e7936b953b5c8b6f8c9cf2446816b4a4d1df98beac94a2dd2b1873b1981d6886d465e47516df495b0c9d2328d02d6958483a7603a673dae8865e80aae9aad2d61c2b4a4435140621863,0xeae000ba5d39edaebddd290b09dde6e8ef774b624b36e7bbf35a3a68a4cefcb312cd53a868b13484482d2d0b1c5bbd6bb1eb0a39116e264214ee00d411a84c01906,0x6d8e6b370b6c6c791db66dcf83982792f8b935b881b0437228a9cedb29b62ee5cc453768967ba0b15f2583060431db8ba6c1ad774bc1332c9f97dac712c8a3b54653aeb91b71a46b14d029995ec836ce4221a22dafbd4c738b346234d5088364c050b861,0x298a53df008dad4298fc29a63bd4a6286d33d8fb3d4a6b5a6c9d907b90a5b6bbb2c64c346954a4743d51b3e0f6337a6553aa368dc38c688c92095173d567947377550956d9382ed030ee974040ccc2520a81,0x45244bb7a84a73b4ad0ae1365547893a165251accd121b0a7a5e4b2d5337bb38bc195935a818c04138ea795f491e2588e0f52dd14a1a92320930564008c2,0x144d022d42496265482654de12f84f924d68c4aa15a2a3a4c9cd92296de3383acaab9aade3af8993769ea109c72b3c9cc432d5d3d1b7e034624f75bd51534007212d0086430c81288a7,0x8c24d90070e3de23b5b1bc232942e6c5e55969a87bd40966ad0da1099db28ba0522de234a5b663979c62a399b4c372fa41775bd4e908a496d98b70f785a714468071d46ab4292274b2a0e4d26633080c09469,0x7c952505ce93cbc049f47a9d25569422a92e260a69000065e553ea84d1aa95245ab9d454660a57714c2037eb06d2dfbc91c4643253457344a35ba1736c0ecc35437dd890ba683a981b244118807290d7,0x14689f302db1c1d383d24fb1a8bace4d027147c197a4476934e78b98b6a2b1bcf2fc9c4961a9070d5251e6bbb5d2024cc5d61113ce6814834002829042,0x59f725c038c6f7591f4e22f693e67b234f860883e7204c632b3eb08058b2224c8b6772d148b9ecb91218491efde04fd494ecc796314d9622916a5173ac12b4e10d06897316a209f568db82960150c6170807a9a7c,0x24c5c2f25058f8c20b83969431705654778d91422aa966067b1cfc466284d77a2952e24eacc225d61b4d2de363b119ed025d9575489098d213d4c6c800c59280316c848444ab5c6,0x2b1b5516454928ba2d7d9d7a20b2b4e28add955a611cb4cfca08ac4a839d1ce7328b4ca095bd4698a2622ac8434a1830a70148010ce2,0x5119a2a959d5026655983a74cb5171aa4eb3eaba921acef179a318d204b8906abbdcc959955b8e30118d8b6700dd718152a48046298e2,0x158a0cbc42c8ab1f18d72e310ed5acc84456a5071c91635d66c860eab390ed504dc135287b1157466a32c8d0e3068480de5cca9de33ad328d2e92d59283ba3564d6e3931b79719519f064aed134234aca2188241c005b2681,0x2297a705246311253375d2f49a6f8466213d23951ce8bd87c45e69667754c0f0c2145f215dde959f35889c4d6a5835dd52b381654a03dbec6715790e1ac01b34204a8d54472310e,0x191c63633c62643231654630b1a73a114636345b1d5898d20320a9da0f9de72918963ee1458c294a9a7744d2aa00e829ec5d67acdd2d00737288881106f2e2ca,0x9dbf072e3504a68f7de58285ea3a1e074614669ef8253315e58759b5b83356aa69241583528c2856b544ef8266340af2c39957596310c3634888390ad8e4cc,0x216b72d0b9a9087216c86c4722e6a5d5607396e64f689a10e4050a59b185b10e82ab3aaf6c1b8f89c570629cc9bcd820774c226b0a9608b910d5648742d7aaa99399349b478d4c31b80c93449086abc649c83d9ef535ab4f18d78b25b0c01208aa,0xa4510a604ea46789190c4ca88962519ea878a99046a5235273ac768aba574ccd2a222dcb569c40f53da7125dd65428f59a546ccee6b169609078254cad62f7984878c442808100ca2,0x22d03a3023a2909cc2ab4a2a040e64c507441b36840140d4b8e0f6442c732e543462086028526b29aaf98ce1492f496b9d532e38a00e93bd96b4a7940d4dbd4b7719392944c20c207888f,0x3e328c22f88cf4656c88c2b4b4234b46978c706731116da103d2a8a8a8e4d9f981e7abd61265af88e1d9c1a8e322a78bdb059d52622a930a6e4c9ca699eca4e6b5a92a5946220c2028082,0xb1eaf5d431329d5b1ecf79eca7330bacd6fb282e38e267b53133ac753eb3d55ca9b3279670b2eed27becca61d48cd4a0c073849a92a657ce8b421d2c899efc210b290e800aed60c2430811,0x17441766cac67953040eebba2cd8aee9b360eb524d311281886b9c5cc31504bad317d0b6c268d92ed070eb76e4886b4d1d41f43a5f2a49cca98e6a95132204b6cd4b8c14161c4b528807300311428,0xb62e22e2ae92514b15dad62c665896255acd20a99a7ce105e87b53de5297588aeb01d25b659eab96719956b4b7593702ab1c03785971b2642c3055d4d08c1111cb74c9f7663dea7b152a0eb09e1d874cab5b487bc1358991c9181bb0df4c8542cb84b200e21002d41138,0x3df194a15449ef742ccabf2f7c9b28591883f12555957b9ce5bd16b3caa3eeacd6dfb44539cc2923be767175896d95a55aa6d597ba2106bcc8225f33a8ab2cef522dcd51e298b0c6211261804208461,0x846688a22d9cd718c2b19ab488a10f8b631acc2b54488436b45ac849a0d280e318d7339aa8a22128335ed8c6551b82b9af6aa1c8045b408ccc86c655abe10c0e939e68a0a88422974cdaa26e909418ed6c4b2abe1875c6c741cb9b194c05453dae4024ac29f601047279923,0x3e2d7d1f194551b5a31c463275a9271756ade518c66a1badab1e91d462694a4a60ca5caf314decf8d674be2188306f739cc54ab49b4a75d1f145693848ca524cc1c0c83ad6e395a8425a01844409041,0x926124c25c4c1524abd38b90924f1248e305adca93260423ddbc69c403c444ab157a6c68419a2448b9b737008a6348e94d201e1a8122a444c7357cdef2d449b29d63b700bc2cfa96638b99122e8d3bea2299c6548f74d8ed44f145d2e08060ccb90b9ec231006892b4d,0x4d2944cf554de7bc3d73b27259d3556a6da3bc6a5a2459d28eb55563459452eb89a32d4d8b2b4e5753cf183a2f32e746b52c41d6355f0c2dace8410019a02090a118881,0x2d6d0adb64ae0b0b168dbdaef83265dd456b289b965a1b8905ae9a766eea63437aecb081683b1aca208974646d74dab83a81805192ea4c533067bd4414a354386e6bd293d353218e901c6088962,0x18c86a1a843574979086a76e4215ce8e36f1505da0104957b5a13a6275cbf327c6b4c3e33362c9bdd871820d4a150dd316986ba4473b63e525b50240c8b214cb718ee515a3,0x1572deefb12f88def060d61008b45df178da7525733d60f9b56945b0609214d34b10bb9f10954eb21c470cc8124f179d936a613,0xe93a4ebba4e12b341c9d7771cebba522ce6d71e41739d2bdf60a399219604a18c8ac65c582573844ac464e9bb236b9b22861766f76aeb6fae67a383005260498e8e8b50769c2245ab0432512a52fa3377cdd78c12c95996f3106a104a1,0x63704b482c8430d635b88e2b601902986013c1aab39099cae4c45d3bbecda3632630adac376bc47a41161c9e0fa39aa529e7044c714dc85aeacd4ad248c795a469a1425208c1,0xfd948b50b725b54fbed9a7d84c5dc695304b506ec910d97b6122e92e8bed472cea9b2744274d942f9b9ead960ce88ca8511cb5bed44aaaccb033124e280d6a488018970820cc1,0x35ad6b76e6b1b0bb5b7699b553a13bdd23734ec2b49592dd4dbcb0545d785a0d6d6aa95ccca5598c8b514293146827c960d95b137d9471ce57a30cf9bd644e401591622184828d21,0x5cb7c1490296438e0b7e63180149abdcb0290b21e22333a6635cae70f71bc0b5392061c70dc4e7ab9a05548f7292e592dd14e07c7726dd2edc3bd1a810d5348b718f1848a298cdb488dd20c21a82156630e47e53734aa55ad78c8ace53a2d9b08253760106a87828d,0x84210896b7a12248422b3d26894c11aa4a486271b6ee93ac928c19154648589f4fd4d75de34b931e9826a8cde2a6d153a466d09e03759cc954cb85557495e8263376971323e8e3148788043104c1,0x18b96354a6f3ba70599d9b717275af1836159b977adc08833ecac25c594187d53215e74abe0d5a64b82d93339dacdb60b830f69dc64199f47454e6cca892652732907c2ab0910c7ae201044602084,0x1393d0a4015393269597052bdc97e647923022a9ee98ea511c0a61180906014aa6f98dd146515950b22a8f3c35c95bd3182d2ea5e42a89191919a1b6e5b48e0785d87320b7c6b1b2a64a2dea304c700884,0x21093df7a560fb99fb84b3081dd77bdb7c665bcde4fd2d70d3dd791942c99f09d8e8c41307dee5cd6924e5adb617052d953af070ca4e931e25162f6d92899a736c53152d8e71e9004045432002046331445,0x23753d6e6999855d7754d6bbb5ef42aeaab1ed72ee63322b5b045bab0c519edcd94bbd1a8541e8b5e9765e6d531f542c6b72a2b6084fb97146b1465bd0a7c97535e2aa3585bb3908546b5ccf545b08850fa34d3114b72bb5942a206c2e793bd0a55a3873ea37320753dc34944409013,0x9a970c2a2a5ae8a82dd56454b56a12b3a6b7c4f65460aa39cb8b949db26b52171751278da07569efa3972452c87d5a4665314cd933c157d3ef874a68b61745a9e818965690c709407,0x2c7a598899536b18e7b32888dac5a274e9acac4260d9b6e7620e63dae5322334da945955a815375b26d334e9be4f143ae87aece854789928860a13952593a9b16098893d36319d0d152bb954f324af512230d403,0x7cae9344d37bd9ac18ed54aa68a647448d4a98c99bd985be244c4c633a8d7b4ec818779a5532310779e596db0a4c4c434d26755ed3c90bb2e082ce514c62b9aa0930c8ea51adba2cc62eb03a9e71a18f3888508c03,0x1e7c3df02c5e73bd563c2871c0b8c1caf8b82add9f5a65f039e0faaa298ea90a16903a9ef3d849015da30545dd8ec8c3153ae1213e00c51710c686a24b3823323c1efab8eab5736368988947727041d8a894466d6e1f35a32ea99aa92ec731d9704d0d3324c185c9202e3,0x1cca1ec721dc621f2e839b449cec1b28c85932890e5cb859abae4a0da63a20e31c829628982991246d17a47261d3374dc72c2b5626a29ab02b160f596515ad2d55c851b1a6390e8a296e22028005e034863,0x3a6e969d243b0f74a681b538749d274f5acb852bc9c6748f6b3c72d25af923202baf29b04a72232935387b8c22ba7319a17459ebcd992895524990d79082ac20e3a683610d7015858c690392a00b46750962,0x8d1d555d77c9752b98b3bd6afb8b1353ef5dcae4be9567d0ad62aae9cef529df725f22360a27d8d28a9f2a1637a5d4db5953c56ad61213939eb44a2c6c12c3512a820e53b622238ab5a128395621900130461,0x49b6934bbe38000b651b344325652aded155317986bb7ea7a42b3aa6e6493dc61e58b2df0d8dad539d26615478310e8a16f82683,0x2d09baceb4d3923a18a466ef3a0e69a1294e1713cb1972494bbcf4521263a4cc3a6f98272f448e884cc86716342dd18c669821474e1ef5372caa4723d20e490f7418e6ddaee23e911c50b3456c9d5103dd524cd3381a34788ac73ed91eb11a557b73890ac24a6ed966cec9d1e4831d4d41c62204a1,0x1ea4aa4f42a528a50a9ad2994d085292e53e4c444db72dea94e73d21087aa4a2a8d06293342d29529e955ace6250b9322e30cd154efa4210b7a84959546cad450ceab0c18f9a20f952d8b322948cc61c5ca51ac7d6689da1106bf17ab935663261ea4e8af97595520850d4ba8208ca2200e5,0x6e8b4add1326ce665745ad6c44529a2e877453172cfa31b296e56c5a0e9ab0c98ae6c62231a2d69bb9132532b89e097517b5c8edbb168465312118635989a9d2f65246cdd0a79e714c2d55b9bc5b17b94cb5c685041b2a729e8cde31b409471acc6f2ac5ecf392658541b53a7011906011438,0x99a13384d2c9ce6849d28c21fb3a62c9ae73354f14d8a97c6139a30962213757076293841de3da13359d098b6c6824ac7bc6524ee48b2539c658b52b5c21905ecdb41dcfde1c6ad979e320a545b2b50f0e334f78f67426f4495da2114d82cfa310650b402c8821,0xaca0e6a6b51b9a52852ca464e8ca1a844cd4896c8a5cd728295b1e334ab41b9b395511b3cd1bc62d39c502942935185692f580acb5bd138a455839cf0a4ec959941a1ad5e5ca4a3040182a18814,0x568eab67bd5684a366e70294ba9b5deb6c9c8247df49a9ddb70264de02f6d0e8ac68a2b3555335496a619a5e369dce0261274f0dcb20fb2d6a3335b0a6247c4a369cce01137b22989296679892420e30e40228a0c,0x12846708a6545a957638fb81a27a4c46842b15b4e98cee91b98aa2aea72d9056ec74ad5481f11712155b7063969305e3c938628998943092a09484d14655ecf82e035b747db9ccddf199ae89366ba2168022af6e3e723f0527a2125b47831d35721db89b4c8940f81e23b01a1104a5,0x2e605665653ce11c94c5ca26569d725994c2d9856b1f1994f7cd334320f02e4cb996ab419458126c2b4f3b330c69de863e8ea38f25dcd72a62b19d48bc55023ecea19a7ad5724190e2b0af9cd444c8d30900218821,0xd3c4c879a657b8cd3a22d89e8f511266a90f31d030158644c913d445734f48cc2a7360a62aa94bdf431117462b89adb6050319e62a85932a984b1b9ec2b0cd439043b290382c3798e24925728404,0x20b5bd5053de75be4b62ccbc456b9a9b049ab412cd295d9120dec7c9735acb1ca9e7837094df15b6e489ded50b1d2bb1668933a68d45a1c4da2669c420573880535c3890e8104c1,0xf7ead3a3f0dd22cf7504656f0facc533514ed0568b65981b67004a8c34d7188928ce0f5adb15be5d7a4ca09d1b79990c0a5c75da0962a02418f1549557b5632852778c81008a5,0x3e71629b374154747293aa7428f336298e65c4d54dcd8c17276407ca54aa5030b987099653a326c2b0c2139d11a4ef6dd6bbea3665136c3c0a55092656c2434a8438d138d2d7ae6b0c0b032888736e3110f8082b3,0x19661c65a2d7ccb261b18f6e5d6655283a2c832ed842e279650695dc4a3dd892086131a23996d4dae039c689290864612d66ef6a5d65decf65166c4a600246865630294f5a6a8f72645958ca32db753482838ad88a6118481,0xe3f4e6d6cb6ceef79a0a3b5afabdef4b115b46d56b1456b5ea30a0c7a1ef5b6d2ab615b41277beb63bccc92ac8b46ac6bd35d370a1162caa0770acad6be0f7e7517aad395a30b3d069392d82522ab0eb4a0db59d5b55283cdb0e419976b66e488b164aba59ef1bbe0fa0dae6402008c4429315,0x1cb5acd4caccd5cd4b5b18b318c75ad73cd32dcd1798b26b318ccb2d69528ab9ad73622663318b3a294310b99b9a9cb69362d6831acd655674849364d716ad0a2e3692cdf431afa3a4b9cba4da458cb2d64420a451d37b60d8ac2e196773dcdf48c5d2b359a59f48428e2114c18c84410c011d419,0x1534267ad08b79ac6ad4ca99b265120551a8b3c415a9e15741c43188ba88f6b117373146ab4c37af9150a0531dd02994d055c17d50221c0e3cd36648985a48b89ab0c66ecb5e0ba137ad50220da6c3cb6f90debe455872605328cd6a1921b94db82232e842,0x310251638877bd11638ad11041c1850811928d8d894deb380c76b8c5ee81868a0d6703837ae88450121b4c94c2f016b6b06457425e4d8de1656672318ee5bd2f7242d30c72921933a4e0114a3,0xa068763f2b3dd0b0c41490686b34e7640342b1ed5bd7742477905b640246a1665081a179f0b895863b1d085b384d75764cf554262d8b0f586f155a4c7212369a124a9455b52e3022441063,0x16a9c2d75d47ab03205ad1a1c27a20b23bdca63423609a88d83469014860f5399457032c59d0f28701bc698b4931d54fb9cc70b432e61972cd564789a8516346867362d4d200434bd11,0x2348555180a917d56ac45da59d16a45462a29559d9b664a79c928fb8651156959d92a68f17816cc8ad0e3a12681487001b05a5e7,0x1661ef83af0789167b3105c5a7019ce145ee36b1679b4d06088bb61e74462759a74204684a20b55d97185aa38da929e7395f31b0e8ea9298a418855dee0bf237b4455cd5581d673192c70966000a22482f,0x13b570d99d0db505685e6d5d9f7ae43238f16389cd9d52d85ef8a16e2349926c1666aca80dab1b32535d1a155070608d23bea24b97342a118982a0bdc56262a4800821c84,0x2664da73994b3b4676300c78b6d34a6c64da759e4b47943660e6089b11215f5386d5c0926cacd3981c9761054d8f02b6347d6f1c27210dd5314dcc300747bd326c16a75515890aa29d8f92d523820323042,0x8a4934465b49a8f34ad036b57408247b16a43a8ae4c7138eaafbc2c7ce65ab5605b9007b971370e4a4b22d43d8b5a204c0deb109c669942,0x318c6334c631f6d318c7398ec330d5b59a669927259876990c31de631da6698d1b11d2b398763252a4ecd68cc63392a61cf52089660de83e4c972ced33206954919466cc4dc96e54f4b9ac41c6639ab511082a5a64a16b2865efe3f2ac316e4b5971c5103e8d5d10579e252b4c218d1680d02200d66,0x829887720c4d9d6529d542562571085338d84272d3af6a59ab12d1643e5c5718855989732ad1bd08428df021509a66a96bae53b4c3a29674db2e34624e2ccdd9665712650b1514beb9816a848e8f6de8b21dae219b7b66357d14954c3ac56398224cd8e9a59d29b4df3719ac696e59102b6104280461,0x4b4d63e52d32b96ad0f3b5cf92a4c619ad94193b3f51d219243e4e52d0d5b0cd3326fbb667948cd732b176a077cdb0659e67d9b49bd4862d12939bb35986ad5aca6376c9e4b6ca6cba21a3be363bf0e359db361635252241e91aaa8ba4e12d2238e1f0f635b7dd996ae5d08b58e114a408c05,0x5d5cb3514b56d4ead3f7a2d4b5b97256aaf351e65cea556d4e999ecfaa9f82b4b1557256dd0ab9e502e94971eb4559d95b268b5df79c1a5595b13a686234d394931ac1f8bca1072cad6216a6394945ac77c9883886320403,0x159820ea42888a5d50c950ecc0c5caa848a0f03c30ac22f4428872312ab41057294e8095169606bd0909b8a8389e932f293cca86492a3b90aa122e241d7a54ebc3446132f27d5ef5aa362a60784dc572284649a520c7109803,0x4aacb4315666109b2d2a3ad09454c95394cd310be394d3decb41d697550ab18aa33d797bd284a8c64bec963b478299272d2b429e75b4f572a3b408aa29917c26a8b515679df8ac6174c2cc64a495a0cb71946a561721e3b6ea6f3c75098992db8b2a628b6f1d55615945d29135c94144320c21,0x189638ee331ab4a59362e09b30ed538ed71a276259a5d8c9331b3ac26bbc5905e56e4b30e3b51161e87ab24d4a8c9b32935a22a346105dcce4b5d8ab251234f3117148e6077bef65b90d7a18c52546a49e64886329021,0x14f02c9a929ca73974e840fa29ac9515b5cb8e999695928a729dbab36144bdd0994ee514cc43ada8cca659d2dae4f373656a26af5a1b7841255172e98c8a924d4932cb8c3139ad49514cfab98e3a1adbc4cc41c6211021,0x330cc499ec130ce33326694e963d2e61886bb642619f29894e7d0ce125866ad31719d364da621587241a591db21490a53c4963d2e99a143c9ed43af1b56545ab17b960783d3689b062304242c71612632ac21,0xe39e117108e3acf48220776891aadc5b389489c67d3a2c390945c288b489044dcb71ece2b5142474fd9067aac833cc8b8aaa88dd895c2084b1c5c3a73918b1a20d68ab304bdef4d70e2b50d4124419eeb62d456b0e310821,0x11a3c9e832151622744574fd28f1499913a2a6548c7a59966a10a8cd178a2baba9f4ab10ddb0f29d558d12ca3c12641a7555aeb8250e33dee43227ac5549ca2629479c5e047ba55b35ae61d73aa96a4b528418875a08218821,0x1b6b848c63ada934cda4429a595483352d3ecd25986bd375a3a4eb368d5c4d70451a6a69cd2b10b9292f59549418e61bd78b567341ee6842b73b46d72e934c945413389c6127ddf67b9a5622ab62dca4a0c730e2561c6220821]
private def nodes : Array ℕ := #[0x5815a9800000000000000098244300000000220833c00000000781da3000000201a0651400000040580d650280960800000000801f920000000000000000a0212c0000000018049500000000020053c00000000000000,0x5a1679c000000015855f300000000521408c00000001384d5d000000404a0a5642408f4a00000060882109800000002007d9e00000000781d84800000001c06eae0000000068199a800000001805f860000000,0x1184518800000004410eca000000000000000821f19c400fd420000000000000707a1c1ac3c0ec2600000000e839a08000000000000181b86ce7000000006a1a3ac000001419865670000000062185ac00000001785d73,0x1785d0f800000005c16e8e000000016859e18000006800000302b8a09b1585511800000005414d120000000148518480000000000002c2789d1b000000a09a264ec0000024258843f128494c800000004811ea60000010,0x1d8758180000000741ce2200000001c8713080000000701bfe600000001b86d68800000000000038358d5ed00000000d2347d40000000338b0ad1986541800000006418c46000000018861a2800000006017cd60000000,0x2388d14800000008c22e420000000228899d800000008821f56000000021885fc800000008420c620000000208818d80000000801ff86000000000000000fa3e33400000403d8f4dd00000000f23c5b4000003c3b8d9e5,0x298a54a80000000a428c460000000288a13080000000a027daa00000002789da0800000009c26cfe0000024268998d800000009825e4e0000000258954e800000009424c3600000002489119800000000000044478fcaf,0x2f8bd5280000000bc2ed3600000002e8b92180000000b82de220000000000001816a5a4fc000005c599654b00000161625662cb02bcae00000002b8ad4480000000000005455955cb00000141525447c000004c539207d,0x358d5b180000000d433fe2699a51100000001a2680fc00000000000000338cd2780000000cc32d2e0000034328c9ca80000000c831f2e0000000318c59d80000000c430e7e0000000308c1508000000000000645f96d2b,0x3b8ed8f800000000000000759d435000001e1d2710dce839c260000000398e5fc80000000e438f1a000000000000001c2704dc00000746f9bccb000001c1ba603e4dc36c520000036368d90980000000d835d820000000,0x41905d280000000000007c819d847409011a80000001003fe2a00000003f8fdc580000000fc3ee3600000003e8f9d580000000f83dff200000003d8f55b80000000f43cc6e00000003c8f19b80000000f03be7e0000000,0x4791da0800000011c46c6a0000000469194a800000011845e12000000045915b1800000011444ce60000000449117f800000011043cae00000004390dd1800001010c42c4600000004290952800000010841d720000000,0x4d9358180000001344cf0200000004c9314180000001304be820000000000000025a9478d2c4ac6200000004a9298480000000000008493a090f4992544800000012448c26000000048921dc800000012047c520000000,0x5394d0980000000000008ca5a80a75294981800000014851c5200000005194518800000014450d06000000050941c08000000000000889fa5cc74f93d1a800000013c4ee2a00000004e9392180000001384df920000000,0x599654d800000000000094b1a99335896188800000016057d0600000005795d35800000015c56f02000000056959a0800000015855d3600000485595528800000015454db600000005495190800000015053f120000000,0x5f97d2d800000017c5ef0200000005e979a980000001785dd4a00000005d9756980000141745ce4200000005c9711a80000001705bd46000004e5b96d11800000016c5ac92000000000000262d2b41040000000b3ac917,0x6599550800000019464e3e000000064991528000000000000a8c7b19696398d608000000000000a4c5ad5e96298930800000018861e0600000006198562800000018460c7e0000000609811480000001805fc820000000,0x6b9ad4480000001ac6adf200000566a9a92880000001a869f920000000699a5ca80000001a468e9a0000000689a1a780000001a067e8e00000006799d41800000019c66c62000000066999e6800000019865e060000000,0x719c59680000181c470c220000000709c12b80000179c06ff1600000006f9bdc380000001bc6ed8e00000006e9b96580000001b86ddaa000005c6d9b5c48000000000000b4d9b64fb000002c362c83cdb06bc460000000,0x353baeb41ddc76cba0000068769d91a80000001d875cae000000000000333aada175d474d2a0000064749d18480000001d073e2a0000000739cd1480000001cc72d120000000729c91a80000001c871d3a0000062,0x7d9f53680000001f47cfca00000007c9f1fa800000000000000f7bc88d7b9edfc80000001ec7ac6a00000007a9e98a80000001e879cce0000000799e5f98000000000000dcf1bbd85789e16a800001b1e077c6a0000000,0x83a0d6c800000020c82c9a000000082a09a2800000020881dda000000081a05a7800000020480dd6000000080a017c800001c2007fd7a00000007f9fd2b80000001fc7ef4a00000007e9f9fc80000001f87deca0000000,0x3a44af821e24875a711c44350000000443106c400000010fc3cbd0000000000000021c86d5a000000086a198a800000021885d3a000000085a15e2800000021484c6a000000084a1193800001ca1083dba0000000,0x8fa3dc0800000023c8ee4e000007c8ea394180000002388dda6000007a8da35b580000002348ce2a00000008ca31c28000000000000f117c4cfd8ba2d41800000022c8ac6200000008aa293f800001da2889e2a0000000,0x95a551d8000021a5494c6a000000094a5152800000025093d2a000000093a4d62800000024c92d72000008492a49e280000208000010123c608f91a437cc8b224240000000000007e90a41a580000002408fe9e0000000,0x494db36024000000135cc0199aa6966800000026899e16000009099a655c8000023a6498fa2000000098a613e8000023000001152fc910d97a5d43800000025c96d5a000000096a5923800000025895cea0000088,0x50b4202c000013941d05fd000004d5033709e809fd1a00000009fa7d26800002627c9ecae00000969ea798680000002789dcba00000949da756280000002749ce8a00000009ca71da80000002709bfaa0000000,0xa7a9d87800000029ca6c7600000a4a6a99c68000000298a5f420000000000005152b4524694a4cea0000000a4a912e8000000290a3d0e0000000a3a8d46800000028ca2d860000000000005051344114000013d43d0c81,0xadab58380000002b4ace1a0000000acab14a80000002b0abf0a0000000abaad5680000002acaae2a0000000aaaa91180000002a8a9e460000000a9aa5c380000002a4a8f2a0000000a8aa11980000002a0a7d460000000,0x59b66094000016d65d782db2ac925800002d2c8b1dca00000b2b1ac5c5800002c2c4b0c120000000b0ac17a800002bac0afd3a00000acafabd24800002a800001515dd2c65aeab94380000002b8adc9e00000a6,0xb9ae59a80000002e4b8d7a0000000b8ae1a680000002e0b7d9a0000000b7adddc80000002dcb65376ddb483000000000000302d8b5d6600000beb5ad561800002f2d4b4e160000000000005d5a368214000017167d9c21,0xbfafdfc8000032afcbed8a0000000beaf9c680000002f8bde8a0000000bdaf59380000322f4bcf6200000c6bcaf12e80000312f0bbd4a0000000bbaed8680000002ecbaf0a0000000baae97e8000030ae8b9c9a0000000,0xc5b15328000000314c4d1a0000000c4b11438000000000001a187e1c07000006761b86414000019985da417c2b09428000000308c1c4a0000000c1b05228000000304c0cca0000000c0b01468000000300bfc5a0000000,0xcbb2d0b8000038b2ccac3600000e0cab29238000037b28c9ffe0000000c9b253a8000037324c8d2a00000dac8b21138000036000001ad8fe2015c7b1d13800003531cc6d8a00000d2c6b19168000000318c5c8e0000000,0x197e400d]
private def node (i:ℕ):=(((nodes[i/24]?).getD 0) >>> (29*(i%24)))%2^29
private def leaf (p k i:ℕ):=leafCheck order p k ((hints[i]?).getD 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small {p : ℕ} (h:p<2^8192) (x:ℕ) (hx:p.testBit x=true) : x<8192 := by
  by_contra! neg
  have e:=Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0<2) neg))
  simp [e] at hx
-- Subtrees end at references to smaller certified subproblems. The mask and bound of every reference are checked.
private def samples : Array ℕ := #[0x5cd0ffefffffffedfec3d7efaaefab99c6ebdfcbff9bef195fe9dff939d871c3f814,0x5cd0ffefffffffedfec3ffefaaefab99c6ebdfcbff9bef195fe9dff939d871c3f828,0x5dd4ffefffffffedffd7ffefaaefab99c6ffdfcbff9bef195ff9dff939d971c3f83e,0x5dd4ffefffffffedffd7ffefbaefbb99c6ffdfcbff9bff195ffddff979d971c3f858,0x5ff4ffefffffffedffd7ffefbaefbb99c6ffdfcbffbbff195ffddff979d971c3f86c,0x5ff6ffefffffffedfff7ffefbaefbb99c6ffffebfffbff195ffddff979d971c3f890,0x5980878ff99fffec7981878fb88fbb984081878bf99bfd1859818799799971c274a5,0x5ff6fffffffffffdfff7fffffafffb99c6ffffebfffbff197ffddff979d971c3f8c0,0x5f868007807f87fdff8687fffafffb9846878003007b87197f8587f979d170c074d5,0x5ff6fffffffffffdfff7fffffefffb99cefffffbfffbff197ffddff97dd971c3f8ea,0x1bb2bbbbf77777753bb3bbbbf67773110abbbbbbf77377113bb99bb9755171437501,0xb828b8b838b8b898b838b8b0a8b8b89ce7f7f7b7f7b7d117f7d5f7d7d5170437519,0x5ff6fffffffffffdfff7fffffefffbd9cefffffbfffbff197ffddffd7fd971c3f928,0x5ff7fffffffffffdfff7fffffefffbd9cefffffffffbff197ffddffd7fd971c3f940,0x22aaff802aaafd8022aaff802aaa598affffd52affff112afddfd52ad971c17561,0x5ff7fffffffffffdfff7ffffffffffd9ceffffffffffff197ffddffd7fd971c3f968,0x787878780000785800007878787ffd886878785ffffff1907855ffd3fd17040757f,0x5ffffffffffffffdffffffffffffffd9ceffffffffffff197ffddffdffd971c3f990,0xaaa8022802afdfdaaaaaaffaaffffd102aa802a802aff112aa88a7daad871c175a5,0x79f879ffffe7ffc079f879ffffe7dd0079f879ffffe7d10079d879dfdd071c275c9,0x5ffffffffffffffdffffffffffffffd9dfffffffffffff197ffdfffdffd971c3f9d6,0x5fffffffffffffffffffffffffffffdddfffffffffffff397ffdfffdffd971c3f9f0,0x1bbbbbb9bbbbbbbbf7777735777375551b9b92bbbb9b9b3977757755755171437605,0x1bbbbbbbbbbbbbbbf7777777777775551bbbbabbbb9bbb3977757775775171437619,0x5fffffffffffffffffffffffffffffddffffffffffffff3d7ffdfffdffd971c3fa30,0xb8b8b8b8b8b8b8bff7f7f7f7f7f7f5d0b8b8b8b8b8b8b097f7d7f7d7f5971437647,0x1f9f9f9f9f9f9f9f9f9f9f9f9f9f9f9dfe7e7e7e7e7e7e787e7c7e7c7e587042765d,0x5ffffffffffffffffffffffffffffffdffffffffffffff7d7ffdfffdffd979cbfa6e,0x5ffffffffffffffffffffffffffffffdffffffffffffff7d7ffdfffdffdd79cbfa82,0x7ffffffffffffffffffffffffffffffdfffffffffffffffdfffdffffffdd79dbfa96,0x1999ffffffffe6641999ffffffffe4401999ffffffdfe4601999ffbfffdd604276ab,0x7ffffffffffffffffffffffffffffffdfffffffffffffffdfffffffffffd79dbfacc,0x33f73bf73b773bd53bf73bf53bf33bd51bf73bf53bf53bd53bf51bd53bd539d376e7,0x33f73bf73bf73bf73bf73bf73bf73bf53bf73bf53bf73bd53bf53bf53bd539d376fb,0x7ffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffddbfb0c,0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffb20,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb30]
private def hooks : Array ℕ := #[0x1000000000000000000000000000000,0x3000000000000000000000000000000002000000000000,0x4000000000000000000000000000000000000,0x5000000000000000000,0x6000000000000000000000000,0x1c0000000,0x240000000000000000000000000000008,0xa000000000000000,0x3000000000000000000000000000000000002c0,0xd000000000000,0xe,0x4400000000000000000000000000000000100000000003c0,0x12000000000000000000000000,0x4c0000000,0x15000000000000000000500000000000000,0x16000000000000000000000000,0x6000000000000000000000000000005c0000000,0x19000000000000000000000000,0x6c0000000000000000000000000000000680000000000,0x1c000000000000000000000,0x1e00000000000000000000000000001d000,0x7c0000000000000000,0x20000000000000000000,0x880000000000000000000000000000840000000000,0x23000000000000000000,0x25000000000000000000000024]
private def datum (j:ℕ) := (samples[j]?).getD 0
private def region (j:ℕ) := datum j >>> 15
private def budget (j:ℕ) := ((datum j) >>> 10) % 32
private def top (j:ℕ) := datum j % 1024
private def atNode (j i:ℕ) :=
  let a:=(((hooks[i/32]?).getD 0) >>> (6*(i%32)))%64
  if 0<a ∧ a≤j then 2*(114+a-1) else node i
private def leafAt (j p k i:ℕ) :=
  if i<114 then leaf p k i else
    let a:=i-114
    decide (a<j ∧ budget a≤k ∧ p &&& region a=p)
private def pass (j:ℕ) :=
  decide (region j<2^256) && walk (leafAt j) (YangLowBits.tree (atNode j) 10 83 (top j)) (region j) (budget j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem step (j:ℕ) (yes:pass j=true) (prev:∀ a,a<j→Bound (region a) (budget a)) : Bound (region j) (budget j) := by
  have h : region j<2^256 ∧ walk (leafAt j) (YangLowBits.tree (atNode j) 10 83 (top j)) (region j) (budget j)=true := by simpa only [pass,Bool.and_eq_true,decide_eq_true_eq] using yes
  apply walk_sound (leafAt j) _ _ _ _ (small (lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 256≤8192)))) h.2
  intro p k i ok
  by_cases u:i<114
  · exact leaf_sound (by simpa only [leafAt,if_pos u] using ok : leaf p k i=true)
  · let a:=i-114
    have v:a<j ∧ budget a≤k ∧ p &&& region a=p := by simpa only [leafAt,if_neg u,decide_eq_true_eq,a] using ok
    exact weaker (prev a v.1) v.2.1 v.2.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c0 : pass 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c1 : pass 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c2 : pass 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c3 : pass 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c4 : pass 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c5 : pass 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c6 : pass 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c7 : pass 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c8 : pass 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c9 : pass 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c10 : pass 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c11 : pass 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c12 : pass 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c13 : pass 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c14 : pass 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c15 : pass 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c16 : pass 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c17 : pass 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c18 : pass 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c19 : pass 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c20 : pass 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c21 : pass 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c22 : pass 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c23 : pass 23=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c24 : pass 24=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c25 : pass 25=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c26 : pass 26=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c27 : pass 27=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c28 : pass 28=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c29 : pass 29=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c30 : pass 30=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c31 : pass 31=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c32 : pass 32=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c33 : pass 33=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c34 : pass 34=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c35 : pass 35=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c36 : pass 36=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem verified (j:ℕ) : j<37 → Bound (region j) (budget j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    apply step j _ (fun a ha=>ih a ha (lt_trans ha hj))
    have h: ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] : List ℕ).all pass=true := by
      simp only [List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,Bool.true_and]
    exact List.all_eq_true.mp h j (show j∈List.range 37 from List.mem_range.mpr hj)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original (F : Finset (Finset ℕ)) (fam:OMA.S_arxiv_2607_23004.IsArithInterFamily 8 F) : F.card≤30 :=
  YangIntervalTree.original (by decide) (verified 36 (by decide)) F fam
end YangPaint8

namespace YangCaseSpec
open Finset OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure YangIntervalRank YangPairKernel
def contains (n a q : ℕ) := (List.range (2^n)).all (fun v=>
  !(decide (2≤(2*v).bitIndices.length ∧ ((2*v).bitIndices.length≤3 → key a≤key v) ∧ v≠a)
    && tab.testBit (v &&& a)) || q.testBit v)
end YangCaseSpec

namespace YangFixedPacket
structure Entry where
  firstLevel : ℕ
  denominator : ℕ
  mode : ℕ
  groups : List ℕ
end YangFixedPacket

namespace YangMaskOrder
open YangIntervalRank YangPairKernel
def value : List ℕ → ℕ → ℕ
  | [],_=>0
  | b::bs,x=>2*value bs x+(if b.testBit x then 1 else 0)
def above : List ℕ → ℕ → ℕ → ℕ
  | [],_,acc=>acc
  | b::bs,d,acc=>above bs (d/2) (if d%2=0 then b ||| acc else b &&& acc)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem above_bit (bs : List ℕ) (d acc x : ℕ) (hd:d<2^bs.length) :
    (above bs d acc).testBit x=true ↔ d<value bs x ∨ (d=value bs x ∧ acc.testBit x=true) := by
  induction bs generalizing d acc with
  | nil =>
    simp only [List.length_nil,pow_zero] at hd
    have e:d=0:=by omega
    simp [above,value,e]
  | cons b bs ih =>
    simp only [List.length_cons,pow_succ] at hd
    have sm:d/2<2^bs.length:=by omega
    rw [above,ih _ _ sm]
    by_cases parity:d%2=0 <;> cases bit:b.testBit x <;> cases bit':acc.testBit x <;>
      simp [parity,Nat.testBit_or,Nat.testBit_and,bit,bit',value] <;> omega
def band (v : ℕ) :=
  if (2*v).bitIndices.length<2 then 0 else if (2*v).bitIndices.length≤3 then key v/8192 else 63
def top : ℕ := 2^4096-1
def cut (a mode : ℕ) := if mode=1 then 1 else key a/8192
def same (a mode : ℕ) := if mode=0 then top ^^^ (2^a-1) else top
def pool (planes:List ℕ) (a mode : ℕ) :=
  top &&& ((top ^^^ (2^a)) &&& edgeF a &&& above planes (cut a mode) (same a mode))
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem key_rem {a : ℕ} (h:a<4096) : key a%8192=a := by
  exact Nat.mul_add_mod_of_lt (by omega : a<8192)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem pool_small (ps:List ℕ) (a m:ℕ) : pool ps a m<2^8192 := by
  exact lt_of_le_of_lt (Nat.and_le_left : pool ps a m≤top) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem pool_witness (ps:List ℕ) (m a v:ℕ) (am:a<4096) (vm:v<4096)
    (dim:ps.length=6) (bands:value ps v=band v) (pos:2≤(2*v).bitIndices.length → 0<band v)
    (ak:cut a m<63) (size:2≤(2*v).bitIndices.length) (order:(2*v).bitIndices.length≤3 → key a≤key v)
    (ne:v≠a) (edge:tab.testBit (v &&& a)=true) : (pool ps a m).testBit v=true := by
  have full : top.testBit v=true := by rw [top,Nat.testBit_two_pow_sub_one];exact decide_eq_true vm
  have one : (2^a : ℕ).testBit v=false := by simp [Nat.testBit_two_pow,Ne.symm ne,ne]
  have adj : (edgeF a).testBit v=true := by
    rw [edgeF,YangBitCover.lookupFast_bit _ _ _ (by omega : v<8192),Nat.and_comm]
    exact edge
  have d:cut a m<2^ps.length := by rw [dim];omega
  have ok : (above ps (cut a m) (same a m)).testBit v=true := by
    apply (above_bit _ _ _ _ d).mpr
    rw [bands]
    by_cases relaxed:m=1
    · have b:=pos size
      simp [cut,relaxed,same,full]
      omega
    · have cu:cut a m=key a/8192:=by simp [cut,relaxed]
      by_cases s:(2*v).bitIndices.length≤3
      · have ord:=order s
        have k:band v=key v/8192:=by simp only [band,if_neg (show ¬(2*v).bitIndices.length<2 from by omega),s,if_true,if_false]
        rw [cu,k]
        by_cases less:key a/8192<key v/8192
        · exact Or.inl less
        · have ra:=key_rem am
          have rv:=key_rem vm
          have av:a≤v:=by omega
          refine Or.inr ⟨by omega,?_⟩
          by_cases m0:m=0
          · simp [same,m0,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,full,show ¬v<a from by omega]
          · simp [same,m0,full]
      · have k:band v=63:=by simp only [band,if_neg (show ¬(2*v).bitIndices.length<2 from by omega),s,if_true,if_false]
        exact Or.inl (k ▸ ak)
  simp [pool,Nat.testBit_and,Nat.testBit_xor,full,one,adj,ok]
end YangMaskOrder

namespace YangFastPool
open YangMaskOrder YangIntervalRank YangFixedPacket YangPairKernel Finset
open OMA.S_arxiv_2607_23004 YangFiniteCover.FiniteInterval13.Pure
def planes : List ℕ := [0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffffefbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefafffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefbfffffffffffffffffffffffefffffffafffffffefffffefffffffefafefbfabafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffeffedfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffecfffffffffffffffeffffffffffffffedfffffffffffefffcfffeffefffecedc4fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffefbfffffffffffffffffffffffffffffefafffffffefffffffbfffffefefefbfabafffffffffffffffffffffffffffeffedffffffffffffffecfffefffdffeeedc4fffffffffffffefbfffffffafefffabaffffffedfffcefc4fffbfebafde4fac8,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefff9fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefff8fffffffffffffffffffffffefffefff8fffffffefffefff9fffefff9fff8f894fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefefdfffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefefdfffffffffffffffffffffffffffefefcfffffffffffefefcfffefefdfefdfcc6fffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffeeffffffffffffffffefffffffffffffeeffffffffffffffeeefffffeeefeefefeafffffffffffffffefffffffeffffffebfffffffeffffffebffffffeaffeaebb8fffffffefffefff9fffefff9fff8f894fffefefdfefdfcc6feefefeaebb89468,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffffffffff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffff8fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffffff8fffffffffffffffefffffffffffffef8fffffffffffffffdfffffff9fff9f980fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffefffffffcfffffffffffffffffffffffffffffffefffffffffffffffffffffffefffffffcfffffffffffffffefffffffefffefffcfffffffeffffffecfffffffffffdfdd0fffffffffffffffffffffffffffffffffffffffffffffffefffffffefffefffefffffffffffffffefffffffffffefffefffffffefffefefefffefffafffffffcfffffffffffffffffffffffefffefefefffffffefffffefefffefeeefefcfffefffffffffffefeeefffeffeefeeaeefefffffeeafefae8aeffe8ec82f8a0c080,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffefffefeeffffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeeffffffffffffffffefffffffefffefeeffffffffefffefeeafffefeeefeeeeee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeebfffffffffffffffffffffffffffffffefffffffffffffffffffffffefffefeebfffffffffffffffefffffffefffefeebfffffffefffefeebfffefee8feeaeaa8fffffffffffffffffffffffffffffffffffffffffffffffefffffffefffefee9fffffffffffffffefffffffffffefee9fffffffefffefee9fffefee9fee8e880fffffffffffffffffffffffefffefee9fffffffefffffee9fffefee9fee9e880fffffffffffefee9fffeffe9fee9e980fffffee9fef9e990ffe9ed94f9b6d6e8,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffefffffffffffffffffffffffffffffefefffffffffffffffafffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffefffeffffffffffffffeefffffffcfffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffefefffffffafffefee8fffffffffffffffffffffffffffffffefffffffffffffffeffffffeefffcfee8fffffffffffffffefffffffefffafee8fffffffefffefce8fffefee8fee8e880,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffefffffffffffffffefffffffffffefee8fffffffffffffffefffffffefffeffe8fffffffefffefeecfffefee8fee8e880fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffffee8fffffffefffefef8fffefeeafee8e880fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffefffeffe8fffefeecfee8e880fffffffffffffffefffffffefffefee8fffffffefffefee8fffefef8feeae880fffffffefffefee8fffefee8feece880fffefee8fee8ea80fee8e880e8808000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem classification : (List.range 4096).all (fun v=>
    decide (value planes v=band v ∧ (2≤(2*v).bitIndices.length →0<band v)))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem include_all {n a m : ℕ} (hn:n≤12) (ha:a<4096) (hc:cut a m<63) :
    YangCaseSpec.contains n a (pool planes a m &&& (2^(2^n)-1))=true := by
  apply List.all_eq_true.mpr
  intro v vh
  have vlt:=List.mem_range.mp vh
  have vm:v<4096:=lt_of_lt_of_le vlt (Nat.pow_le_pow_right (by decide : 0<2) hn)
  have aux:=of_decide_eq_true (List.all_eq_true.mp classification v (List.mem_range.mpr vm))
  change (!(decide _ && _) || _)=true
  by_cases g : 2≤(2*v).bitIndices.length ∧ ((2*v).bitIndices.length≤3 → key a≤key v) ∧ v≠a
  · by_cases e:tab.testBit (v &&& a)=true
    · have hit:=pool_witness planes m a v ha vm rfl aux.1 aux.2 hc g.1 g.2.1 g.2.2 e
      simp only [decide_eq_true g,e,Nat.testBit_and,hit,Nat.testBit_two_pow_sub_one,decide_eq_true vlt]
      rfl
    · simp [g,e]
  · simp only [decide_eq_false g,Bool.false_and,Bool.not_false,Bool.true_or]
end YangFastPool

namespace YangFinitePacket
open Finset OMA.S_arxiv_2607_23004 YangIntervalRank YangFixedPacket YangMaskOrder YangIntervalTail
open YangFiniteCover.FiniteInterval13.Pure
def good (src : ℕ→ℕ→List ℕ) (entry : ℕ→Entry) (a : ℕ) :=
  let e:=entry a
  decide (a<4096 ∧ cut a e.mode<63) &&
    (List.range 4).all fun j=>
      if e.firstLevel≤9+j then
        let p:=pool YangFastPool.planes a e.mode
        YangPrefixCover.valid p (p &&& (2^(2^(9+j))-1)) e.denominator (YangFiniteWitness.bound (9+j)-1) (src (9+j) a)
      else true
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem one {src : ℕ→ℕ→List ℕ} {entry : ℕ→Entry} {n a : ℕ} (lo:9≤n) (hi:n≤12)
    (first:(entry a).firstLevel≤n) (ok:good src entry a=true)
    (F:Finset (Finset ℕ)) (h:IsArithInterFamily n F)
    (A:Finset ℕ) (r:Ranked n F A) (eq:code A=a) : F.card≤YangFiniteWitness.bound n := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
  have v:=List.all_eq_true.mp ok.2 (n-9) (List.mem_range.mpr (by omega))
  rw [show 9+(n-9)=n by omega,if_pos first] at v
  have b:=YangIntervalRankCheck.close hi v (pool_small YangFastPool.planes a (entry a).mode)
    (YangFastPool.include_all hi ok.1.1 ok.1.2) F h A r eq
  have pos:0<YangFiniteWitness.bound n:=by unfold YangFiniteWitness.bound;omega
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem finish {src : ℕ→ℕ→List ℕ} {entry : ℕ→Entry} {t n : ℕ} (lo:9≤n) (hi:n≤12)
    (cases late : List ℕ) (cv:cases.all (good src entry)=true)
    (lv:late.all (fun a=>decide (t≤key a))=true)
    (lst:YangIntervalRankCheck.listed n (cases.filter (fun a=>decide ((entry a).firstLevel≤n)) ++ late)=true)
    (tail : ∀ F:Finset (Finset ℕ), IsArithInterFamily n F → Eligible F t → F.card≤YangFiniteWitness.bound n)
    (F:Finset (Finset ℕ)) (h:IsArithInterFamily n F) : F.card≤YangFiniteWitness.bound n := by
  apply YangIntervalTail.finish lo hi tail _ F h
  intro G gh A r low
  have hit:=YangIntervalRankCheck.member hi _ lst G gh A r
  rcases List.mem_append.mp hit with before|after
  · obtain ⟨ain,active⟩:=List.mem_filter.mp before
    exact one lo hi (of_decide_eq_true active) (List.all_eq_true.mp cv _ ain) G gh A r rfl
  · have bad:=of_decide_eq_true (List.all_eq_true.mp lv _ after)
    omega
end YangFinitePacket

namespace YangPackedEntropy
structure Model where
  labels : ℕ
  counts : ℕ
def symbol (m : Model) (s:ℕ) : ℕ × ℕ :=
  let z:=s%1024
  let y:=(m.labels >>> (8*z))%256
  let t:=(m.counts >>> (20*y))%1048576
  (y,(t/1024)*(s/1024)+z-t%1024)
def integer (m:Model) (s:ℕ) : ℕ × ℕ :=
  let (k,t):=symbol m s
  (2^k-1+t%2^k,t >>> k)
structure Tables where
  gap : Model
  shape : Model
  cost : Model
  common : ℕ
def entries (m:Model) (bits s:ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,_ =>(0,s)
  | k+1,j,prior =>
    let (v,t):=if bits.testBit j then integer m s else (prior,s)
    let (tail,last):=entries m bits t k (j+1) v
    (v+(tail <<< 24),last)
def vector (t:Tables) (s:ℕ) : ℕ × ℕ :=
  let (y,next):=symbol t.shape s
  if y<192 then ((t.common >>> (80*y))%2^80,next)
  else entries t.cost (y-192) next 4 0 0
def build (word : ℕ→ℕ) (t:Tables) (j scale : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_=>[]
  | k+1,first,s=>
    let (skip,s₁):=integer t.gap s
    let i:=first+skip
    let (v,s₂):=vector t s₁
    let c:=(v >>> (24*j))%16777216 * scale
    let tail:=build word t j scale k (i+1) s₂
    if c=0 then tail else ((word i <<< 24)+c)::tail
def block (word:ℕ→ℕ) (t:Tables) (j scales data:ℕ) :=
  build word t j ((scales >>> (24*j))%16777216) (data%64) ((data >>> 6)%65536) (data >>> 22)
end YangPackedEntropy

namespace YangGrammar
def small (atom : ℕ→ℕ) : ℕ → ℕ → ℕ
  | 0,_=>0
  | k+1,s=>if s=0 then 0 else atom ((s%512)-1)+(small atom k (s >>> 9) <<< 14)
def expand (phrase : ℕ→ℕ) : ℕ → ℕ → ℕ
  | 0,_=>0
  | k+1,s=>
    if s≤1 then 0 else
    let tag:=s%4
    let next:=s >>> 2
    if tag=3 then next%16384+(expand phrase k (next >>> 14) <<< 14)
    else
      let b:=if tag=0 then 4 else if tag=1 then 7 else 10
      let base:=if tag=0 then 0 else if tag=1 then 16 else 144
      let p:=phrase (base+next%2^b)
      (p >>> 4)+(expand phrase k (next >>> b) <<< (14*(p%16)))
def word (chunk atom phrase : ℕ→ℕ) (i:ℕ) :=
  let c:=chunk (i/8)
  let width:=c%4096
  let x:=(c >>> (12+width*(i%8)))%2^width
  match x%4 with
  | 0=>x >>> 2
  | 1=>small atom 200 (x >>> 2)
  | _=>expand phrase 200 (x >>> 2)
end YangGrammar

namespace YangFiniteCert
open Finset OMA.S_arxiv_2607_23004 YangFixedPacket YangIntervalTail YangFinitePacket YangIntervalRank
-- Each row stores end offsets and concatenated natural-number fields.
private def fields (row:ℕ×ℕ) (w j:ℕ) :=
  let z:=row.1 >>> (w*j)
  let start:=z%2^w
  let stop:=(z >>> w)%2^w
  (row.2 >>> start)%2^(stop-start)
private def wordBitsBlock : ℕ→ℕ×ℕ
  | 0=>(0x129f1203116f10e310570fbe0f220e890ded0d540cbb0c1f0b830aea0a5109b5091c088307e7074e06b20616057a04de044503a90310027401db014200d8006c0000,0x458ab14d6c532b14b88e905062ac185b04c08097d0b6585b2c0995a8cacb654b328f57604808f5f4f596f51ecdf4c1f4c186c11ec1128084056b1f4b186b112a9f4a9e6a96ca90880851c90a0341bcd06b641a1106807a9728848804be3a6f8f1ac9a2dc78b8502a058ac532f74c804b095080e526b963b655eb145ba56ab149ba4025469145a2570d10a475f4910b3f42d054808a025f04bf192cd64afd5266144f8211496870d2012b0d5dc9109065dca90a5f5f0c97728558a100971a842a4167202265909885de990aef4b814809740fa296d1f01a440688d7438312b0fa380280942ea183e84b5ace11601e2128e8427a12f2804b025093f5c02b2f04223257fa6428356e3040256880fdb0556e10c19538814e2c584b10d1a40254aea5dc2121cb9992807084b4a3e0a62815012bfb5da91722c4440288bb59a9108cf500990096fae421fd081d5fc8908d14232d6eb25fc9900957fa874484bda1a0cb7d62fe58a21428378804a11c2a970b41928f6885a7ae65cba1a2e678804bf90212eebe6c69070ac14289588422a8f44804a8d42be408526abe588513ada5c84fea8140804b75c21492ac5a2ce64a8d521272b0122da64804ac4d0b254254540b85eac952b04234d672e40256cb96ca855ab90b2d423750add54ce9413a40252aead9e29c74a25928648a1d3216a68408a012ad7084b0a1412bd5c2f254a2152290130542012887425d5084b425cd0c03424f57ea442035009609a1026843ea12ba846fa15a2ab9321466804b5142d40d3313a5455d26c4600cda6b36b16d86b66d46d3683600cdf6c16e66c56a36f26af601c00c)
  | 1=>(0x136c12d01234119810ff10630fc80f2c0e900df40d580cbc0c200b840ae80a4f09b40918087d07e1074806ac0613057804dc044003a50309027001d40138009c0000,0xa174858ba974485a1acb6cab172ac6ca9d02012f01844012102cb90298a2762861860a62942012b8488610a15e685b3a14a6bf131fc487f0fd0128e55b090d10eb442cc40eb002cbc0b35a890095922582f145305f0a949aa51838897d4fc2a809782b7bd22a0408501a9348b29a2111aa3582012cb60b7855d445701398064a4de2ca40a2de20128b64bdd92a8115c0216611755b2d76cb99a2012ce6cba0e1cd60858faa958aa962bc58a2d72012e55897061561855061540f6a5829350a31a20129f58a2d421a08a75b2143ebf1bdfc547f0b9012fc2a6a0318a2a570754e0c75d128044be902012d18d85a3af74487002182e84c1af00b7503d012c02a70095540b5382d4a0f68132f64cb313201290c586d90b2f430756713394e153aa520108096608711b2e46caedb21a2487072a815ba06d012c81472039c8087200da8036400d660e5886d0128c06e728576e96e2a4306d0b1d42c2d0a964025301888f54e00c9806338a97c2442d757b3040259c68515a150c8517a12b684882fa1d7e9b2012d61d69dd23e09456cace41459ea15ee84b3a012a075f45cf4173b422be08b64997eba4261d0096206570195c03570053e01470199964b85c20128d70a75929d5c8500ae3648530ade0577809012be2b6f825be056f80970055c009620557025012ac1ca30128c029908a500291013f822bd08a025f2e97308b9822e60433002ca08b14369b01a02561eb8656c01b550090c026fd2217eea2821012a14cb953214b2bf071da2076871ce2f70021012f348a1942ff60add32b760a3182aa70ad582012eb70bad82fc6b7f13de68079855d88076125012cc4f70925c2406e925ba4468201a07d68181012)
  | 2=>(0x178216b915f015241458138c12c311f7112e10650f990ed00e070d3b0c6f0ba60ada0a0e0942087607ad06e10615057904dd044103a50309026d01d10135009c0000,0x2084a427a565ff0609be89f4209d4560a78d92ad357cbb540312169283300616078aa6f5b6104cb61446e218bad213ca82018d8454a8270a6101e921066a210101215c6b210a662c9554a0189af0561386421002821ace321cce72899656122682906b2a01882438a10ca628c3166a8542a1848568454ca1cc97610c682018cf77169b1257f41284e1a634ed953082b010905db492b0d00c622c8d080b19437adb082d693f40640da6db0e67214daa5300c4a784a095bd87ea15a5136a844e90b393de844c9c8450ac80628d2ec229424200c2422ad6420bce422fdc43cd68d0beb6c03103ed8d0660ad50907528877421d5a50eba753489f42265040311e856a5438a1528b6a0f6c686f4b610067210eab28354da01885d3908a1010b14037f41844aaf5d4aa47d4c21b540ebc300c69b84d0896db61b14d0924b34158030be6e34830ed08b74900c4a268d43282b4c318d7f2ad5430adb419adb08974109191100c449a0b0d9b2b1d37eb75c1c8450b4b0973ea9960ea1d73e80624f491844080840b848426ac8432edba18f6bfe0910412a080623d062b2543d84108484139ca7c41585722dba11daa284158063f5062b112daad4d19b36ca98413a5a6d23ea55c59842aac8062898a6b3951aa55aa2b116ae8432aca69362a5c5ad86839180626dc8528863501a2cc269d2c206c252aaab5e483158892140311c829536bd7550a755b2d275e6933543a7ac2544255fedcc031aec535acd27586d1b564ba759ec3f47f014807e264053a64031f4a95f3c56eb95230514d94cba5fcacff12a025f0c2fc1d3d4897024514e14eaa423a57f35a025fc72fc1cbb8e1092b5b8897c3a576c17c284025f0d971153c40cdf0339a990c235a878e8232025907ce41e38078dd2336ca2d236598817801a025c8588b6f5bc76ee22b9c4adf1637c4adb22a025e4815222421450b395a816e8123a016e427a0258c9ee31238c2ad81236038f7aa56e81612640256caae142ac64a707db864b3542ec54b888d012e21b6a015861b735c211e68518a9054a2972012)
  | 3=>(0x1958188f17c316f7162e1562149613ca13011236116a10a10fd80f0c0e430d7a0cae0be50b190a4d098408b807ec0723065a058e04c503f9032d0261019500c90000,0xb694908cf3967a665502145742e7d0b5d69466bbb09f34900c45ae050b171145a3c57e40c840b25d5d48030b4321096b6900c4fa0390e00590c17395ba00942a85b7eae2d56982b5dba4100c54094a0aced852f9c86033186847a84b78ca41b22a34c59806375882b8d61081fc2b6d56d68523a0ad9792abdbf6ad9bf68062d9ad6842fb0847284a25882bf20682635f584cd84a5124a80623db5ebfe0853398f2a0d152856894a5c42986319c841b8080633d48c2bd76c2a9c042abc054722cc23970d24ac4d62614c031f205820945d841a809fe02305b490a9d56da37c2d853a9880623d8d6a53c15a45401850080ab57d6b3d71685caa48512908062124259cb8f427c4c51ded8c2abda421dce4263da421b5440314de321a0c42865a0a8d578685d4a698715a98d3e6154ec2018fd6b6a9e41ba98431a1bb2c290b0b68330b68a5c0a8d1056018d51190c637156ab1356f8534d1adb0e845b0900390d041900c491b884e36d848098845aa08609a8859bf1a059dab15b2a8063e20d02557e68415acb151ce86d215a1752d84528ca6d7668063694ec2f4d052029ad00ecac345f6d1299f4229c6505e2ec0310562ed6cdb552891b5f685950e981572c8542e54c4241da40315bac4c233d6506bbf424940423540428cc050c60ac206ce403103e42c1404a150cb212be42104ac282b7f6a8554a14ccb60188e661a8268aafb52ea1f802c94f7a6873356114e1284b6060189a305611ce269b7376b14f7ae6418a13b6d290b5b6101c0a0189000945685b0d07d35409a30877097c40b0085f294399db00c446acb258dea29d2d8fe03221841587eb2d845b8ca6dd9580624041584d784a0b5ada0b4ad8657b4a0bdd9a2551a8475b48062e54842b55a5446c8d0922cd34871504e96d66995584d1540319b62cc25ed043f5b6c20ccc42b90ac22fc6429bcc43545040310ca1ad05e0ad38acd47f009972bd5422642536ac8dfcbd94031729e943c976de2d6b4242cc51a2b6dc4b81524e96d04e00c0312a6f4c3012ec21132d42eb8d102c6dd4a3b422b5c5089334031b29eb42c448580933421cda422fc85f904a02d996d0ba0ac0313867287622aaaf4a683423a10c292899056101612134e02018)
  | 4=>(0x19091840177416ad15e11515144e138212b611ea111e10570f900ec90e020d500c9e0bd20b0b0a3f097608ad07e10718064c058004b703ee03220259019000c90000,0x163a7218abf6fe4e8a10be22e15482fc4ce21aa2c2167292018d18d42e3527ac4658a05ba81082229c0536a846a5a0500cd0189b04208a0420ed5036e8455b8a8243084640ed363ece9040311aa9053aa9653aa0750eafed1ab79509256c33d3ad0da2ac031f2c2940ee58b2ba68d81674dfccd75fc92d41075ea0c433a031360641649b41e81841201841f4c16259ae81143d41e6674063390e2820e8041f4b9440388a49362bf54da81f0cb6c145a80630508ea0dda5ba9b42859a59b09c59849f98bad2fea9d2fa80632d862ab11ea81e22b410a2b419c1f41241f7312ceb2d6628062fd20c84864e81d2a0420c9141402e41042e417c85417c1f4062443ef0a1fd5bb8310f37fb08872356293d41b86303d13480c5e84505e87d04380dd54d8a05b269e668aa8968aa08c8ad018ed6c20890a21021c20e462b948e942d1dc42c9c8410e5f2031d6ab4122116e147e851f8485859cb314c281c87e419c8a4063390a9f4af4bc043b0b664396c9d6c349608a44845015b900a49005330fa9e89848a28a4805140d5ecf2f98057998f281daaf41123144e2a081982b416e96601c0181e80b4062c912f02fad02ad08d0b801092749623a734479c356292300c5222256122e5522e054fa11549ad9d0aa73148980354085300c47229a45c5dae556da710628531a4a2949ea8168685b38480620dce422ed0519e0ad748f343800e5b8a9056ee0053e80240311e99953c9b74214d85989835fd02317ae96d4ea0ac24fc04031186b2cc4072d1ad929164ba0729518b48128b4bca9d51aa01889d1d69c4f7a190aa28070569e50b6915c5a117a42c2b4e6018d74d8a8964bad542ca15076abb68d211d262143e12be7006018bb3617f40c4096f4172a23509654109af6155ad7509252900c7c962aed2f284865ea8511a860c88bc94da852cb4a20cd18063b54aa84ac84bc9b22bcd7d684e3a5a5d112bdd3388436a08062c3da5c68f556ed064259c8421fcc421d0ac2fcd8408504a031672420710458968da7f818480707204504505e045066915018af42a0fa33b36ab6d0da48c2710ac201cc40f352b288214031472b280467a9cb3b68bf4b6155652190a62af15b6d18992018)
  | 5=>(0x18d81834179016ec16251559148d13c412fb122f1166109d0fd60f0a0e430d770cab0bdf0b160a4a097e08b207e6071a064e058704c003f7032b0264019800cc0000,0xcc04b88e4711c2e2055bd70b7a0b6ddc2dba79013b747b6e056c91ed5a25ab4032ead65c16cb8250139056b20aa6402ac52a98a393140b6280ac29c90138535b5aa7f584a7f562a8b51094343e18558496d562b5f403138a8c5389875bea8c55c654c31554c203c8434156c341d8c031a086742345043c540d0262ec28d14c2c12ed10614d1062ec031b29761b2b861eaa061eae46ad41ca164ba61649361648b6018ae5d30b15d34fe9530d75bb60a2a508455b42219d4b08b300c69a19d69a0e508e4630837fb440bc344089b0914eb08149b00c40a2da0dc1586098485689cb451528631b0a814c687f36d80621948c213da5148ed420514d14d0640fb3ebf0a965d4be94031f4d66911e2a4656dbb5200b29116a46491a9149ea9140480633958681f89f41ac736312b6857ea0bdd0a2815c5f4210b64062d9408f172356a8534108bb0aeb3103d4e68c240349a91d00c57982b02c8f0e0982b08c30975a1154d085368d6990d067100c4f686b5fa94553aa194ba8055f9b130bb37109e9297b232d00c73a0494e35250d0dbd0c2139652bcd0af3416521fd5c28d500c61284bc5c3e859ab1b314c6a0144a85799cb2d2b6a29c1c806285338a5115a8577a0a9d61a821ac3461084b3520cbe14968062e94aaa6502c81e8a5446f80814a1c44f225bf58d685a69c806201462a28401a312d6860d988503a084adb4be517aae1a248062b12d68412ed8466a885f9b8be500481e88d67d024b3959a8062b5ad6aaa5bd84f9ac848fa884f0a8add01ca5d1da8686b28062dd024a1cc01be51168686ca82305441f0d741d69c41e8114062f822c9a43945a80950ac2103d15efbadad0ae55903cd4080c7e23de17002805b5a8052da8b5b6af563ca079abd0730b9018f84355828b34ca80d5c34114ca95d0b0b3108bd5903cd6e80c6625a546b8017f334d47b34d0a577b73210d59686b0240c080c68a59068a1106882d061a41076b4507b18104903df2676a018ed518a123e2207f22911aeb2045111959056b7446a074341018ac503a87f0560832d99a676aff818407c115cd488210fe720188e61fa08c19d05b285b768e2dd5d8a1a125a0771d19f66fa018)
  | 6=>(0x15c51519147513d1132d126611ba111610720fce0f2a0e860dbf0cf30c470ba30adc0a30098c08e8083d079906f50651058a04de0433038702e3021c015000a40000,0x10c08b065eb0349b030fafe032f76aaf7452f4512029e2067b968f72cdee49bd4b77a13ef400de26c2027b0037543ee3a41c70337a9a6dd44dba4db743a02768976cc0cd8a7d9707326066403ec50b98a0720270c06639aba82329e423205423202422aa2421e19421e0940621611604ba604b46042e6040e5fc8f5fc095f4d84053e99ef9b3df359be6a27c402f6b01eb00bd489404fa80af0b1dd800b9e0171c0ae1845c04b37887404ee804db21db61736c116d81cda23db4013669e404ecd2cd9805a204b440568804cf0519a15b3409404e680acd0099a00b2c3863c22c497d890730e19404e1c04821c02821404dd2b654cad4549acfd652d7570a13d00c7cb08d0c237103999683984c8390a2846140845c9884358c80c43568c157cbf5acbf1aebd916bd532bbd5cbbd2480a75a61e433bc4a175c1eeb045ce28b7c996e022809da1f9055a850458ad99472af849fabf586a07225d08c25d018872a18606d8602182add7eb557ea417e9997dae5014f4633d2af79802f22dde2463ae6675410e3241013c40db88116fd0adf999b750b6e116bd2ed79cd013ab462ab0daa843aa100a8c22a8c00b154930547a029fa2f7e902f9ab9f350bdad77ad78f42fde65e2027cacb75c88eb805ce44b9c4472c22e1a05bf00a0276c086d12cda225af17b5c8f65810c782189042027042f4104014102446e50c6822e73422c8b421aae4218cd406208bd608075f8cc5f6d65eab75dcaa5d2085c2d540537ca2af4ceab8a2a600ea2ce6a14e8c5d12c118680a40810bf108be99abd562ba996b9170b7d7cb585e80a66a01be1035e896b540d6a2dad33b4020644c0809c20210410990400391e6f06c1570ad161fa835f5acf6b2a018815c1a105ec28963da1212b2de63dade5f5a0819010818f50188182d7d82d7a0f57a0557a0257a0157735177015014e96a3d2cb7a586f2b0dcc76b98e8731c8e602d013)
  | 7=>(0x175116ad16091542147913ad12e11218114c10800fdc0f380e940dc80cfc0c300b840ae00a3c097508a907fe075a069305ca051f047303cf032b0264019800cc0000,0x1a00a74010e6a25cd24390a072062e400dc544a0278a2371436dca81b63a36c036a914d0151a0242027402341401f41360e41302341301f41301b411203604dc18062c1e0d6ca975f3fa2510e68d06a68c37d68c399d2d708f5403126a075f49595d8a1f431556d02e1ac28d40c2c140d58b3140313ab595daa535ce88d5ce99c43112cc2c9f0d0fa32d9ea7d40310dac29271568372068356461396c282b4c6da418a10aa220188613b6b6487a076b3114ae969357f6aa167684d0d69a66ba0188d33d615edb61346528f6b5a08619d08607d081ae107d87d018f8663e8ba7d112f6a7ded483da067410ae6225013cc26398387213ee4241c41c3829f7050add25d013b842b6c906d818d90619f0fb360c65c70c48190139c496adf743aa3499ab0499acdb4668076969db696b7d6c601884d7a61f1d3a12ee32825f5aa6487aa66b5a9242cab342ca018865f5a105642be713afd66bafd6c0ace6c0a896a5ae06c0a0188d0ad8599d83a59839f583901813217732d641f5014c333b86187052cdd201ba15b72966e51edc8f5013b547b6a846d4fada8adb133b5a8a65830c788d0138f0ea08f0c20881ea08815a0801c20800c27e01192ea0340317ea035da95954ebf540eb483c2a0d57ee1a5dc8f554eb714031d69651a6b632096308461ece61c6060a1f5fa864053d934f8abdea6bbd0927998ef2215d722b8e92404ee81482c54282bd0882848a82843e826814821856ffa59d00c59e88aad5de85a390bdd866b3164e81d2cd41d24b41d23640627c70c64fac6414c5d34c3c14c358ec198ac181280a41810c110ebf806bf05cbd508bc504bbd0abadac80a758a1e66c3b0097585ce6a4dcd43b80a070130809e0029c001b7ca26bc3ed5a4da20534011668da809c98290429b50421d181549a8f549a83509a112f46e0509a018ff4bfadc46baf848728ef2b6ee4c3aa0d056e7616ab3b3a601893b2c68376168370d69d70d69db0d6be402ace5e6ace5cba0188330d68ab3761c0ff61c0b5608ca4108b07d087af5087805018)
  | 8=>(0x179b16f71653158c14c0141c137812d4120d114110750fae0f020e3b0d6f0ca30bd70b0e0a42097908cd0829078506b905ed05210455038902bd01f4014800a40000,0x6a89dd106398927305ce609dc4153789f6f10a809dda7dbb42b6e926dc54d9249b21533e2a64818809c71150470750470310470290450a904509d04289d9c5d0a018be46da845c1abe5c5a08589508124908123908020108003d018fa493f46a7e12cfaa25f261be4897c816f4345013d144b869270c54e1895be05b7a846ed12dd981013b64736c276d84acb09d9612b200b638c0c702d0138913a08435208012b76af759ac27594b4b51aa3151ab09403178a8c54ea5140f166a0ef5120ef43b1fed2dfe98b5b8ce34031c2a1f556a865548d753e99c4383555ceb1c40f139a0f1362031e25041dc8672945eb398c281e2c341e24f41da8642346f4062324c61eb660ec75f0605dcd85d2545b2605b0544053603a83408a8c56336ca11d56ab4b0fe74b5f2bb57da61500c70ac3d5719fb5be9fb51582b49c93b49cb3b0c453b09770900c5321c55a78b309253b482ed54833350fe50b41a8bb44ebcb00c45093b54a9e50a97cb47b945086f71457bcb4c7a63098f2900c4c788a29dd9845bb887daf1ae947aaed4c2a5d4beae167e8062e127ea816daafd50cbb952ca7547ab3183ea9156db07d6d806277d840f065a0f05e3f904c011a49211819a11004210757203107043055d3054daff08afd6cafd682fd0baf856a029e2d77b524f5a25d908bae1f74022e726dc808a02790086e924d707dad1c342336842ecd84592242027fca73526a90d52b155cc841516e68d42b595b8a195b8a8e40319aa01500b095c2a535c2a3d556d0a56fa56c3a97edf8bf54031f897d510640deea825eef025816fec294ce5ca97d4289fec031e4a79506a76dbe9d15baac95ba87b514254d1edb55f6c8f4031202ced46a9d538a9755422cd32d12576b7b526a8e526ad94031f4d0859b678d5c678d6fa78df2b395089cf5386ecc22b58403112e1289404a07691908b8cd08b86d088335086b2108686d01883b1583aa983a61823658226d7f8217f80d7e2e5014f866bf00a7d43ef8a61f06b3e0a07c01ef680d013e619bc2b7784c8ec9d1d60fba0917401ee8039013)
  | 9=>(0x177f16b315e7153c147513a912e2121b116f10cb10270f830ebc0df00d240c580b8c0ac409f8094c08a007fc075806b406100549047d03b402e8021c015000a40000,0x46b47155a2f576a0590be74103d944ee262d50341970a02100c7d341166200903d168dd262d0c19690ae54968c6c9043c5680c7b92579b61678ad8898187af9841158324983151014fe3520f308a0ea68a0d10fa0d108a0c713342808594b314031c2b7955481255497f5f8b7942914c40f65c20f65020f543a0315e6c410e67729200bb16aaaa984ebe56e2850f9cb957ea8063d96e83d19c8394d6c3b34d046d00846c1484605c84459c80c4455cc3866c1582c1578c1538c1470c019cc002280a7eaf5fd19beece7dd72faad1f456bd6d1795b4809f2a71da053ae5475c66eb8b9d10439c9c73866809e30e1c619b8c2e70414df201bd043722e6d138809da0cd057a710570e10568b904e08d1f07caae41da849486018824bdae64072da4c5aff4b5a13e2a2b75aeacd501a9351aa018e14802bc4802a55e1acc597aa750fa148a021fcef6df655a018893776a9667aa9635a13da42895c2a10c2a207a1d107a179018994c5af847aacd587acd4b4aaa70021c18b2a7446a9196760188124507e0bd079b150799890799790628ad059a3d9fd166018b36b9a9165ba90418aaab0b6152db6198282b663ca08d8610188d8518ba498883d86b4586af586aed868cd842090148403d8224980359802e1800397e2ed7e0a97c315014f84c3f0827dd56fb861f6433ec0e7d116fa209013f36b3debb7a97af32ede1483c23375854e8a2d013cd4939a8e7151cdea2dbc50378866ed04dd83d013b8473702e6bc5cd5a49a0153306f6605cc90610139207208e0a208e07a08b15208619b9c8f9582a13502b5f4031b8b475b8cdf5b8c0f51897f42b948563ed6d40802428d18c031aa966b243da93b6361fc9361388061388d61babc68251d60189b72a68f53eada411a19cff6079a150799cd0798f9a3547a018b7d486b2d486d6509aa946da1aae76d5546ad54d9ab453d6018845f5aa173d6c7546a18c6a208b249088b310860a9084229018841f981aed81a49819518189d80229800757d8b9014f7623ee0a7d598f9b55f3623e6b27b9a2f72f1013)
  | 10=>(0x17a416f8164c15a814e114151349128011b910ed10410f7a0eb30de70d1b0c4f0b830ad70a33098f08eb0847077b06af05e3053f049b03f703300264019800cc0000,0x8904589019871e18710d82921828f5802bd8008d0148006d7f0157e8c57e06d7e0157dabd7d06d7c845014f902be0717aca8f5921e538bc8436fce2df8f5013af2a209b02bfe8f35428e5570b4b57e87f556a635f88e540313e98b4343674298c840a024a0a00eb14845542e9052eb474031836cadc28cb5c298357e8bd5d8a255d8d1a5d897b5f8b6540317ee82144a82cb52cab54adab552dae19502a745ea08b901018fa48a0fa4120fa18a34190d2be68d02e7ec254c2564dcf403182d01508d015acac75ac829555636d23614d7cdfb42455a4031173c31721b125531233b0d2a30d21afd66afd5c2029f42741f2d641f2af41f2ab41eac341dec741de4567900e806334a8831c32831c30830c4e82f88682e08682bc86dd240100c4cad657c294540235d4023a546ada546a60d55ada555a00900c4fade50a530903e998ff2e85682d854d19a34688034b9bfb00c6131ed5269eb4fe9eb631a5b4da8bb431853431b130e612900c7f347d6eab1d0a965b54ab1d54ae2d44afa504482c84308880c43078c0d86bf4fcbe920be820be514bd090bd08080a77261ee28bd24075490ea901c34fb86036dd30809db945b71fb64a56c92cd9121a51334a1667c90809cf8f19b12b361066c06cc075980b3204c64090809c811190213203c62884c50fd8a1e30a5161478809c099a30a35a356a5b509c5a340bb63682e0d51b47d0c276b00c612e9d5329b55337ed5268b34edb1309c7134e26655b29b500c4c354504486884482a842d8a84098a84098483f51e83f46880c7da25f9403f21c7b58ef6b15ed1e3d0a57914a809f20f1c74038e1c71500e28d1c50ab848f70900809db119b61fb6c3c69468d28558f1fb1e3c62478809c01190401150400f11c0e969351eaca529aab50caf7584a0189d584af64c1a141a02102e460782f9cd58ea934b7a9349fa018bf4802fc58e2f75472f756ca9e500607c051ff58e2bb4a3a0188c50ca934bdae452ba9f58e2b5422a1a0acaf95aaab0b056018994042b8613a07c17105b141fc80b0ac50b6ef58daef525a018)
  | 11=>(0x175316a71603153c147013a412f8125411b0110c10680fa10ed50e290d850ce10c3d0b990af50a51098a08be07f20726065a058e04c503fc03300264019800cc0000,0x40c8cc09acc0970c0896c087cc0522c0516bf0c280a7e175f52dbde787bce6f516de638bcc64788c8809e296d05c1c504f8510489750459e180517aa0465ab016260188d52ca0812f5af539a1292221b28c6ae916612a2b2f55f5a018d75e6a87663a84b626af68aadd68aaa964bab6729a0863450188380d82ac982a4182915812b9810957db457a371014f465be8677d0c8f7371ee66bd2d1789a2ee0ed013dc163b8257701aee00dd11dba20d73520e5a41013cb01b886e710bee216dbd5037a646f4c6de96d013b73736e636dcbedb96db23235ca06b8e4d41e1013a82da0a012a09032311e8cd38b2b5216e8d142e8dcf6e8c03109ad8d4cd15580d2759cd15512e53410b68a10b32210761a0310727b035e30356b03553034b30344afa6e2fa362029da637a198f4275e8353c85a7709eee081dc0e2027b80b74500e8881d10e3a2157411ee623dc3352027866370cb6e1969bc4eb78586d8b4db161ad35202754a56a8c6d2891a505b40156749ece8ad9d1220273a20658d0cb18d8f3a31e6863cc8c798d8f2da0271e58624d8c49a98931b0864610b4c01d180362027005a446698a01456a6bc01a291eaa4d1e6a4d176aa94728063d96e281f8937bd6ce857b90ab1610b8949e81f6316292fe806265638860c94a5d432a010a2a012cead345981e6c772156d806321415a8585ab2d46a850cb481f8ba41f8b741dec3629c2c8063711d28220c441dc4441dc406655de85a08ca5d4b6a8117a8063e9200ad52febe52ceb35310ae1636be9612bb5612bb547a8062a31640fd5d20fd46a0fd4220fd1c342bf5594c1d554a8640319c6b207f2e107f1f907f01107e361ba5462f85472cd4bfa01893525a07f20107d2d1b0536a1aa292158a02a15b7aef515a018e1515abc612a168692f9606a147a1207e18d805b6a80616a018ac51aa07db5d07dafd07da310773190632297f8188ba40420188a4cb2994092cd506a8c587a8c530aca5b4aca467aca60ba018fa612aab474aab60bad0658aa570fa8e563a08c10d0892fd018)
  | 12=>(0x174c168015b914ed1426135f129311e7113b10970ff30f4f0e880dbc0d100c640bc00b1c0a7809d40930088c07c506f90631056804a003d4030c0240017400ac0000,0xff531a8a501aef57ea8d5a1ab84c3aa466fa8a5aead3454a018ed52b7ea47532b08594b7f5c2af35f8988410c18b408f3403198b6d5cea905448a956ee0e5568515dab6757eafd5eea5b4031e8d673509eafd19ebb52d6b9d196a459a6821c0e419a88406335068238ce82383082201cffa14549abf546a33d0af30900c73aa1944b8eb03b8facd334d5b362d04788a84787484784a80c45910c4998c496ec48ccc388ac3818c34c2c34ac80a434a0c344ac2d88c2d6ec2988c0d1ac0d10bed4480a7da21f441be87c7b9acf7291ee503dc837a4fe809f2b61e548bca7c78944ec141d81d3ac2573134809e6261cc46b88a2710fedba91a512b4050644ac809c6941044115044095044031041999041829c147da9c54ea018f34cca834cca8df626fd4ccada66ba08f1ad08f13d08f0e50188f091892f18915d88955888718697186871860e50148135581209811f17d35d7d3557d239799f176b71014ed4d3d0dc791b8f2369dc1cbb82477032ed0f5013da1cbb06b760aeec13dd70cbac5c758aeeb155013d60e3aa6b75432e5a39cb3e386a070d22e1a39013c3413867f70cf8de22dbc3fb6c916d8fed00910139b2e3365766caacd0719a0cb306b660aec8971013911cb1c576387ac70718b1cb1455608d6c115d0138227a2524a5e68794202cc57090c548a555dca4b57497b403114e0c5489895dca5140f450374a1f500a595eea2f590a16c031075e21022a36e99c42c0405c88bb4380bb5ea8595a48334031696829d4acacc45ea17660218c61208320980479a0832dd018832b90818e107f1b10639b1a140921812e2f85a4a183292018ef4c42aa4b4aaa616aaa58e2a4619a1b497608719d082b5901882ae1082a2db758e2168262a04072082a5dba5b3a160262018e4479aca4adabf7002ab52da141a62e358b20812bd88f176018b168aa05f99da14c42a15b2af84b7a12de62f7479a082311018822c907a335dc5b6ae45a1afa52baaa465a16d2720822d90188e8f18b98183b5983a45838f18322d81b1581945014)
  | 13=>(0x1c0c1b281a441958186d1774167b1597149e13a512ac11c810ce0fd40edb0de30cea0bf10af80a0c0913081a0736066f05a304dc0430038402d80234019000c90000,0xa234535226572a404c1d4f68b1a8ff071555610521dc1c542aa55a01ba81031524a656b1747455148d8a85f21350ea00aa19436d4a4886a01bc04401e4f292ea401a48a1ff848444cacda44782ca3fc8250436b02a01c9c3023491304f48ff59954ca109d98132ec8772b9483509f486526b403921672e84809f4a160a0cea60440443f82c80043695ba115a3ea843680ca01e83730842c447ad08973a7422855dd414220102bac36d488410083fe491000f7fc906082b2cb5f822600fe42904318d4a803071534e472b67438500de0195aa141e24281fe8488dd4878483f8894010c293284afa6ba138649e807af54c1d086f56542264e0d087303157cc5d21090b071421849050ae90c9403d5feaba84198d9afe71215842a84fa07f2184042a838a11325b68ffeb00801e92b5b9505e0628f8408748a818a825071512e572a0bc60543b94ca01b864082e0ff22840fe0a5001b4a8158443818a17cdc78a181080812825f2807ba9400b84da8d8ab010021058a01321292a968526948a1ff2448045ab0ba01e86f031425740c564aaa5647fc512008ef1375408a1040aab1b142a8484500f7fd18100d2039150420220206c0e508015274336c6cd7c9fadad92cb55900f4ab8caa9408201260120081232c528466946a1216366843084fa3fe2c08007a36545d082709f534e7091095745347fe58081f814a000d043e9084d3e9403d34e25a850ba1fa15fe7b2b25b2ab21b4f0158a55041e18c60b287fc981001ea24201e9c4082e403a3da4e19f5aff0a2404db87aab04202eff8a42001c8c3479468a200f09f347941fe44185402005032151ed15515040220cfad00f5ea9f5a141226e86908d9a12ca74eaa040024c245c8c8f34082e146e762807b1651ed56fa93a1b4d1f422ac0180458aa8084a99010053201fea6406ffcf283c87283bc7283a94c839c72838d86837986dbabbd00c55b4196eae1d046cac846c4284319084316a8318ac8304ac80c5c98505a959f16b2ad95c1a9a5c1afd640a08f18108f1550188f01d8e0bd8d9818d01d8c95d8c85d8c1f58c1ad0148c1558b95d8b9558b8bd8b1c98b0e585b41812ed0148129d7d33979b2176b3976aad7429d72359722f5014e45dbc2d07859cefb41df643ac397582ee80bd013d003b9c7d73872e4155c139382577040edf155013bb1ca0af35a0af2ba0ab2aa0a7303f0bf7554983421114c0315ca2208932daa60ba168212cd52fa8c427ae457eaff51ca018)
  | 14=>(0x1dbd1cd21bdf1aeb19ff1906180d171b161f153414421357126b117f10940fa90ebe0dd30ce80bee0b030a180928082c07410655055e047a039602b301cf00eb0000,0x137a6d6909eae6909ea76a24e8327896ca16d8ba315a3683aaf130234072804c235306b11b02622492014db5208ca455c4bf4b2fb4903d82a289e80ec1588894bbb42945eda14a75aa920914a39e8acb1024b7490f55b9b88880ec799828c51b87ab71281eb313c28e60d028e21b81ed8a28dcd08d41e80e48a6212122e1848731b83d2ad246545ff840ca8051040ce4102e80c4082007a1d4fa5508280102e148a15408070081a5870f15a5b0432845fd09a51cb403d13a9de891f2b55126603d3164bf513e6c2e998802a251ba3ba83b145680ec11813003913e811365c18a26f4dfd09d338f42c44ec50c57016461a444680f5119c1a6805292ef689154eba58a40182cacc400c5429a4ba5fc81ca01ca7b31649b318112b0c4413c5243e4d041cf4685220a83a1c7a971e6f2807628ca0926f4a0926f4a19234c32562a7c70a2ecf8d200594523a4ab500e4428107271ca414c19856aa1ef4162a3c46d010070bf180a89ffc44200e7a2c4cecf93c46a2656052544e9d206ce9d24553b520cc1c52154eed00e5c7872a4fc9f3a4861e0a4860e7a1b043826f1e875751c011c75081101ca6f3cd48bf38951663282aa743f4ca130853e421c3aa741c2a3544b4039676b9692e6962926cb509f4de1d668680a5132ba292ee8f290baba2807241c90d25df8995e2803aacfd80d25ad12d3724671332cb653a0984680e60260a544aa83a49a9dd2cc479316e275e249f93ea4c7b0da731408d01c903403d17dae04a03160081213e9c842eb0fa18ba3668634b13a07fe122007aca42a56c23007275d2dd24f531d200438d2bc56c50d409e90d221f100e4039c2a3ff8a041a113e262c809240f94daaf429e143ba25a5eb9fea01cd409c112e271689533a75076381122bd15513facee88973174852f15101ddd5d89c8402b192179a6f28429a76a11a6c128415a76a111e43685d1e8e101e8353cf5145c18a9411b34a09453491112149072c34caf1d9489d61740391e6822acf75f343ff04488752ad4e1d0715fff41089b74b1482f0594039ff820c13227d2aa08049007f21880d74802e249080b8537a9ca15667f6807a83cbe5491818aad301653a60e2a4444155e78c4a9d74994fc2320006eb95028df68ce2b83e1c3022c56aedcae568a5a9290c43750caaee806fff884482d0b150bea46a1d4c1d5d48e4a8035e5502205ea2d495d00dcf881dabd707154ea5ce9f846804cb858a82f1b151fe3d69fc431000dcf097ba913121524a7b2a8742b547584fa9570c75aa247e8fc413000dc53828a4369eca4db9e6aff0a50040384fa62c939a6a8ae8a1fe860801c)
  | 15=>(0x1ddc1cf01c041b191a27193418421757166c157a1487139412a811bc10d10fe60ef30e000d0e0c220b300a440959086d077b068f059d04aa03b702c401d800ec0000,0xf53988de2439e15e5845a5e8845a412a4ba6e69a8a5648bfab83790101cf762971b8439e18b2e141da3a075694878ae25e18d41c8092490880201ca775ac5f6be2e2ccb35949ab51a5984f11abd1100480518b5686628a0393563129785a11b03628ad86b30a8bdd8a9f5f6d13ead14c075491887680efda8056b150a2b5ded53c2fc5b9ad8192c569408b449f0ae07aae4c1bd01da17ba64d14310186b448096d696e9e867202d14202959994a0924e90280765c525d7aab8e4fc30d0ae892414a095205214d20537dc13d200573d00e437b0fae64840e415a40a413a69a413ae7a432ae8a419ae7a46f9c5a01c8ff0595076b1115f19888921e2f28a015734d82f151271c92d3b50a514076f90a655eab432aeb6427d5ca4ce6c4188634bcb189458ea20a371e02b00ed71bc96c3d7a4c5444c132873612d319403298c24aaa0ec04b25e59b7a01dc3510756dd917a4d49bfa8535931ee4d1add04d0994cfa07ac1438f901cd6319514ea8c4afc5d0adc54905db7500ad9b37011d049011f55723501cc654022d044915d6b6503687d2a368700230e741ab82871eaff9304003977611abcd5c9b57b69bebc5ae6b579e83a948a062be186147e15e604073644c145788733a441916a2edee893410a5150a6d263163e9516b1b09280ef89b07ac0d0c54608b9282903a0712e9501eb10bc38608b6282652805101da790bb4c14c185383ab694356c415125d28a7d208e12a603393ffaa040077cd8a1d70d401d7d5084c5d8a81595244aca605e1d522a4a09dee36480725bcadd30d403861ab13328a390c5431ac98bc57c4049c93794fa6082901dba398adcc4215153b9faac14f911543134a671ac2a41aac8a5a78d9a01cc0b03948610714cf754b485d577486f0e358c9f07a8a75e357a860e20398c9007b7a842639c9007abdb0894d05007aa033c14f975a252e310e2039a721e296e9207b03210e15d2084c95721ca986852f27232db263a3c1480edb28462f8af084de21898e7a3c98d99ac98a754225235d7cd31843c500e586af9a5724cca9948c2c4d3936f458d93ea5d258ba9788a3461e5d28a03b405011a87339417a31446a7ca2234d11848519488ed5c180a0c19301d4077a11474540530ea8a3b0b5451b488c0d70935305d1c2598a25a339105880ecd1786abecfa6f606c747b034788d61a7c629a8e6f69e2bd2e29a2e0d501dbc438f98f2d08d484943aea4f8adfa3f1bd501a1bab6398c56f2482901cf451071c01e87542aac2a1fc84c045bafdae25ca3dfd459ada1248c501c842e945fa6b18dd62788dc35008dcb4c07545199cab847975993389901c)
  | 16=>(0x1e201d341c481b5c1a701984189817ac16c015d414e813fc131012251129102d0f340e3a0d410c4f0b560a63096a0871077f068d059b04a703bc02d101e600f40000,0xed66109ed660c9ed631b1ed579cded28051eb66259eb5e1cde96b8a101ce96a149e95f99546a75e2e955231e86a9a1e8398dde66623d5fbb9d201ce26a1d5e2589a1e1670c1e15e9a1e15ca15e15b949e1228ddd73603d01cd7250a1d53403dd4340a5d4228ddd4228b54ea8812ce3f111ce250a101cce1e8d5cc44909cb410c1c64f0d5c4340a1bf4b199bf3e999bf2503d01cbf22865bd41111bd3403dbc41199bc34115b94803db7438f5707b6d201cb643941500a98ab63f1b9b63f149b63a8c1b6398c97005272b14112901cb1210d5af48111af479cdaf449b1af42141af328c1ab5093dab4f0dd01cab4f08daa481d5aa461cdaa250c9aa228dd9e228dd9e228b59e210c101c971a05196340c196340a59239865922503d90329095f6a19a8c398a101c8c3603d62aa06a8a3a8a18a1e8c9893605187328a587250a185340a101c84340a582398d1823313d82329417e371117e3413d7e328c97d340c101cfa66192fa451bad045142cc3d19286d4ed5bc8205c8254b1484b61d40395008204082f4b143484a35082b1b3426dd1e5089925d421f549d093b527403d2408404460220111408804082543f4200ce0d414208102154a3508a51b1403d0ea366847f9c1a11fe36284539d3a80a408204808d9a105a51a844a82ca01ee04082e119a4fea29a0c42804679cbe969ab2110ec4884059afa1016832807b48451d6ec923242f54bbd09e92554246491d09270cf42b448e509d7255403d3ae1ea89970164d44c00e28ccb1d125a482224b233ac14a00e70af54a80ec079f5a9018a000df4a00e808c2100e26e15113560fe84d499fa32d1645407bc57aa54aa52324ef6b9e1274432d41dae314cd45b244ba2d222b0c51d00eca0a58a0ffe30104d59fba1a1ecb48fb6e0c51b8e015a40524002191403807a69d31d4c040820224cfa5082b52f40d211e908a663042b2c4310b84fac403d0da0628b8722f45f98faa8933446918e2008aab0314fe5ba450d841e900ed648b4a2856ac9138e4a28b8708b4b8499cd2b2c225435743b5eecb26203b5761968a371994463865a782c94aafd4a04606c34624ea9bfa228cdfd00ec611e455f8ae303125f83d79a6046c2d8a234b1351f46b1a3ba2a04b1d00ed0b2d42463928a4638042c73e875c34f8517c395d249b89b2463943201c9750af48df19949a751f485f51f48052824b9b11058e8f0eb1e5a26203904ac52912ec5293bea3e904ea02933e518b45164057f289a957630680724549e53b98a6f4a17ca04404845a23a4e1540d224c5648b3c2d53593101d83af880c1d00315e2920221fc8130228c0091056b8689e127d50f5b9e101d)
  | 17=>(0x1dba1cce1be21af61a0a191e18321746165a156f147b1387129311a710bb0fd00ee40df80d0d0c210b350a49095d08710785069905ad04b403c002cc01d800ec0000,0x3b556937a8ca507918e9f79174507851a7352eabeab60e619760e435407360b84a760a01c731003872d0e4a72c823872c6a1471d3c3571d201940731d1e5a71cd60a71c521c711261c7111e237111a5c7110038710621c40730cfc6f701145c6f53c146f50e196f492146f1345a6f11a5a6e93e404072e91e736e91e5a6d9443e5c230ac9c2b8acad90c6c5c18712ad13e284072d120656d0fa506d0e6346cd3e346cd14406b944286b90c656b8de194072ad2c386ad26656ad0e6b688680a67c621c678823857b21eaa4cca0a40724c920a63ce614634d60a634b42b61cca5061ca019600de4a5cc68144073790432a09c9a52194f3521955a520cceb52404f352174e1d7060fd300e4610c72630441b24638b4a8ba2464c5d026562e5d24b153a075241541900ec39784b61cab2230d5b1b986aa046c34d61d616bf1f30b570d982b0d2280ec15788b60ab628b05430d1822fd08c1172266089224a7c39d92812185880efeae05efea18cafe3382efe23c3afe224bafd35858fd2fd16fd2ac6480e7b358c0fab1912bbd58c97aac4d0faa64c0f9ae540f9ab896f830cda80e4d69a3a4d699caf023099ef6b981ef5a23def58a65ed6b919ed6b8f901ced6b1b9ed671f9ed5f205ed508c5ed4c18deb6592deb628d1eb6186901ceb5c1c9eb449d1e855a49e84c1b9e836931e25b18de2390c9e23413d01c86751c5be6d11bae74132bbb3275ac721939c910bb9c8b27b9c8b1320399c8923396981638ca01338a8f3438a8919386a11b3867e343866d11a0397ea024a9bd25b57e8425a9bd42357e720d37c630bb7c5d223786325a0397298133708f31b6ca11f284f54956c862eb6c813a36c6e23368a0132039688f25b626828b5c981a2a0d573556a117b569935b56991a3569224a039568f343568931a839231550a0193506828b424613342460bb423e1a2039326b0d3326717b32601b3306817b306519330631a3302611b24740ba03924652329695b55226324b225d24b1e631f316721931663132b6b2694039126328b0c6827b0c5d24b086e1f3086d263086d0eaab93515085d1b2039f8d64c4721488d1947c32460258b182240340416af0a461200f518398a101e8731032c396e2861cb62830e58999862d8dcc30d00f616c43724cbe5d201d85abca0c15aa3460ab71eb0558a4182aa8a093562f2a06d411b035f91101d812086ac0898296044a0a2fd55a3d7ea1468bf4fa665f6bf4f260d9e7a01dfb588b5fb578d1fb421a1fa5fa29fa578c1fa411b1f46a109f4670f501cf463225f45083df441195f43e9a1f36725df367215ee5f83dee5e28501c)
  | 18=>(0x1dde1cf21c061b1a1a2e193c184a17561662156e1482139612aa11be10d20fe60efa0e0e0d230c370b4b0a5f09730887078d069405a004ac03b802c401d800ec0000,0x2fd0c65537a2f2af11a426e8e40a6e52c306e50a3d584e86ead9346e4072d9345e6d926755c29cacad902765c28d98acd2c686cd24656cd12754072cd0265521a6de94ee358abd2c616bd1a6b6b91a3d6a134686846217407268d028668ca2c648ca4563cbc45634ea04624de42614ea345a3681e8073a8c42e9c8700a4ca4516a67bae1a8ca40bcc65201e4b873515174818d01d8c710c44638c428b14446c3d981961ebd2130f578ed86b1c4cc35804a40761ab139b0d3b075862d0dac30e82060cd60eb066a909832f496c19203d40760c8b163046c099823110ec116e9a6089320b042808d81b1c5ac0d7053407606aa4d3034d0797f2a920bf9546c5fca01aafe4f8b57e3003abf17a844077f16ea27f1689f7f1629f7edb06d7ed80a07ed54a27ddaa747dd165d4073d58e5d7d1b0747d19a9a7d1745e7d170767d0ce447c59a417bdaa444073bd98937bd8e2c7b98e2d7b8da447adac267ad98517ad404a7ad3e4b4073ac76367a16ea07a11641799aa387998893799346c799261779554384073953428578f764b85145377d8067760d819760a21d758e623758a61d407354c036754a220735342673526417350e4a73126427312619731222340733116537305a20544a4d2944ac36b1d205e548ebe6b1cbc35559231080731126677013e1e700e81d5b766a2b0082195a08c429a08896969205280734193cd5ea68cedd27ca2dd0ec5adc2884cdc268badba1cdada2807680e5a22cd8da228e8da22850d8a7c5ad8a606ad89b096d89b084d89285a80e5798094d527c70d5240c6d521cd8d51cc46d51bc82d11443ad11403280e511285ad10f43ad010470cf9105acf9103ccf8b440cd1b42ecd1b03280e4d19c58cd19c4cb5c50c54c1b046c99d02ec99cc3cc999c82c999c7680e4997894b4e4d454898094afb4b652dace25451d850c39cc6cc399c7680e421d03a8da440ea301285a8ba530ca22dd78d08810f74218c0ed44a2e52403d10b84884daad0a13466ea8485a03a895c2a48455909a459006f50f5e87101e87adcb8c3cd84061e5a1a30f280658630092c30ca14616b42830b5994101d859bc82c2c941460cc40cb06481012b3444141914284acd37b506208d101d81b0d26c0d8040606bc4d3035e23581ae89ec0d6849604d81f302638d501d8131062c096e31604ae46b02468a57f2f0b49736c2c9fc9032afe3587501dfb658e1fb43865fa6c169fa66235fa5d27dfa558e1f766201f73986501cf46c071f465a1d5fd9e3af45a279f4468f5f35a1cdf35a0f9f355a8901cf16223df14b1b1f139029f135905ee61a1dee5e219ee498f5723dd7201c)
  | 19=>(0x1dc11cdd1be41af219fe190a181617221636154b145f13731287119b10af0fc30ed70deb0cff0c140b280a3d094b0859076706730587049b03af02c401d800ec0000,0x1156366ab743f549a8b6aaa11855026c16a04c11d605908a87d4e540370fa6c684b2a3da110ead6aa01108013d2c4e841ba76a100e9ae84e1b13a01e82b627442aa6ba21553b510aaa968833591519481312e1c8d5170e2208076326e1da5c3872a8c9482ec649826630a21f24518832228c61d114681a80762c930e30f6701187b3080c3d7a1e61eaf1ab0f541a187aa098c319e37407618c73730c630e1861789ac19aa4c60cbf0bb065c811832dd04c15888640760ab14bb05588f982a4c08c0d6252606af4d3035794d819106ebf998824077f97a5c573647ebed9c0f7ed5e847ed0c377d9b0047d98e667d9504d40722c44097a33d18afecf6d7a2bc9afa17888f8afd2ef8abd3ef8abce680e77360b8f735cdef733888f731d04f7210dcf533038f52fce6f4354ea80e743103cf42e53ef4208ccf3360d8f32f49af2360b4f233c7cbb16ab100e722f4ecf22dd26f22186af21cc62f136038f12e8dcf12b4def12886e80e7124c98ec1d42eaf2c3956c1a07cec1707cec1006aaeecd556b9340880e6a9bc3cea9a062e7a482eaf94441671344ce62683ce6210a4e61345680e661106ee60dc1ee3a08cce3a082ee39b038ab2c61d6228838e22106e80e5fa18ccdfa10b4df93408dea3088de9d83cdca4c7cdca18a0dba4cea80e5ba4c80dba48ecdba08a6d8a7c84d8a5c6ed8a08d8d79bc76d6a5c6280e54288a4d42883cd424cbcd424c98d41d470d114808d10f86ed10f85680e5eda06aa126899a1268119f268ad9f1b83d9a2d0dd9737879933987101c93340f9932f0ed931f071923b011903b0719030079902f1358c3983d01c914bc25145c29b0c731bb04760bb046f1db046f0bb046c223046629a039b89a044d8440f319508d18ca3ceac61346b6308d27b18468f58c2146880ec518bea87afc08c3d727261eb61630f57995879d42ec398e1761cc330a03b20ac18a1c6518b0b5d1b9265e02b415b03460ab34b24d5a07a812fd1a80ec097230604930eb02469097f3382ebf978814b9b04f4fe370657eb606880efeb3c08feaccd6feaa070fd360d0fd35c62fd2e85afd2e50cfd24cbc80e7d23060fbad8eaf9b6098f9ae534f9a848af9a18d0f8b5ce4f8b391e80e78b2c84f8b2c5aaaec91578a487af6b5c8af6b3d02f6abd34ac0518500e70ab142ea5b175ea461adea40995e96b925e96723de9670a1e957a2501ce949065e66c05de667a25e661a35e64b185e5449bd5e32d42e15f9d901ce15ca89d8358755e5a18ad7328c15dd8bea5dda07acf47875ce4d0a101cce4985d4ea986ace42925cb49875cb46115c7328b1bf5105dbf4d06501c)
  | 20=>(0x1db01cbc1bd01ae419f8190c182017341648155d1472138e129c11a810bc0fd10ee50df90d0e0c220b370a3e0942084e07630677058b049f03b402c801dd00e40000,0x8235470c115c346089b13304481258213060c0dac38606c51a2fc2e8e101dfc1308dfb609f56559fbaf8661f5f862209f56626d58f814af46826101cf45d261f45d0f5f431071f162a7df1621b5f15f1cdf13e9414d685da01ced6b1b1ed66219ed5e9d1580ad7aed500c1ed4b9b5ed429b5ea6814101cea62071e160905e159151e14d8c1d630951d536931d0480f5d03e94101cd021099cc4c0e1cc3e8e1c548071c5448c1c5448b1c536071c4500d101cc444851c43e88dc1428f56851cba50c956abe32905ba3a099ba3690501cb950099b94c0c1b9481d1b93d9b570a5a72b6311057096e72b24494501ca0d5af55c862a330300e3126121312500a30c65282fa731c2da450e203984a21c58484345648238542ea5a910e012b302681936a3a2905e3a280722b56a54108eca82150d50a699aa2941ed45b804a8b727b5f01c9c806e85c84510aaa10a347e15b1a358512ed4659434d64c616b918b0762a1101d83ac522c1d5a2960e9815b046c8bd8230c3a95864bea08842a2ff58a8101dfc6c8adfc680bdfc60981fa6c8c5fa500e1fa3f08d6558b3af55ca5901c937e3c5e6b92d3e68a3a3e686263e2cd47be2ad503e29614be27214a039e0c547be0c314be0b136bdcc318bd4d935bd0d928bd0d048bd0c1052039d07e2a3ccd9133cc9b35bc891333c4d9223c4d015bc4c31c3c4c139203901265eb64e431521e4c2b410c4f74108297351e2370cfc237054040407305087454f2846b04fc4459c6756ac522666c5224c6bd362f5456b0a80724e41ed2a196154b0a446c79988caae4955359183aa5749ed20dc74500e4328e3a06904f0841ab4ba178a526ac517212106a52ea29cd1321d4ab44807ac500ee6136a6ea8431921a1042866840192ca176a6ca91a220a54416428407a18c83025da75d283a5c50c1d204460e84053071603d8193050c09b22c4077e1ece97d34120fd304c2fd2e920fd2e50afd1b046fc2c52efc2acc080e7c1807cfa21098f9ac898f8b309ef8b3050f8af500f8aa858f89cc5680e7897450f82f488f818052a6b50a574b0ccea35ecc174364baf43205280e74304e6f42e52ef42aca8f23210abb1cea970b410af0b20d8af1eea900e404a14ad048111487a14acc1408dc848171c8428adc83603dc8300a501cc3338b1c32e8e1c31488dc14b981c1400f9b24d8a14e4a0ea4e4822a01c87b3f5487b0e549595075085d2a300612a293b44948812b748775d3403921600a8430804a10ea0528455814a1156712849a81ca9e6ebe5861593ca01e82554b5042a96a00552d5e2a6ba8534d750c29aea29c9b545baa5a01b)
  | 21=>(0x1dd11ce51bf31aff1a0b1917182b173f16531567147c139012a411b810cc0fe00ef50dfc0d180c260b320a3e09520866077a068e05a204b603ca02df01e600f40000,0x11463142e4310eaa6f293488329d4883299486f299495f047480d185403924a31289ed59b44528c2a8d2808ec69245a6346e1f3106298d882fce880ec41685a61ace2a30d5b1d586ab46ac34ee2b61a401c3076301183af88e80ec1d243d60e4615b0562a2582b047c9356a14a0abe0bb0464249823050e80ec116e12608b629304490818223482bfd68a05feab31aff438a57f9f4dc80eff9741efeb586afeb4062ac5cf1d2d054257e9f4e0fe2fccafe2b4d280e7e28470fc3388cfc2d0e8fc1d408fb35840fb340fafb2d88cfab191a80e7aadcb8ac7d2952c7d1057aab514faa6cc6faa6442f8b3922f8afce880e77314dcf6b5882f6b3532f6a18baf5b4008f5adc7af5a24a2f2b40a280e55b8056e468245e4558e1e443151e15fa35e15f9a5e15f999e12e95101cd6348add62e8e1d04c8c5d029011d028849d0230adce230d5cd438d501cc8430adc83703dc648995c6448a5c6330c5c61885dc549081c54697101cc5439c1c13e9d5bf469d1587a84abf3e9ddbf328f9be50881be4697501cbe3b849be3291dbe2e08558dac2aba370f9b7431b9b73a049427a84a01cb643969b643945b643105b63a8a5b4449d1ad310d5ab491a5ab449b901c9390c754229103405409332310bb30631ab247707b24651f2c5732f40392284a088937119224ba46486381011b88c17465208c5981082805428e8a01e8351ad5a860e2a2b428d4568d6a87327b53be0e2a79428d4579daa01ba6f0094537abda263d51d114e012a34a127b1a439c98c22850c60ce264076306627b154099d8a99c58c41862c61cc81430e5d13d8719c88c38cc2840760ed7023074113d82b647ac15823d60a7d1c3026b8e1812b8a8bfda8144077fd785d7fd1e0a7fcc6287e9a00a7e96e877e19c967e1683d7e15c724073e0fa5d7cd90a17c55c8f557683ebc524727bdae447bd7e607bd68964073b95e727b90e4f7a1ae547a15c67799a08f795a096794e4387857e8a40738514637649e1450126f6b5ce438588a316b412c0a7410e4f741044f4073409e14521e6f6b407a2c739144f72142047211e637210e6b7210426407320fa63720c02c720ba2850fea6290fe882b0d02677052c5d57a26fe8072d1144f6bd2c666bd2c38527e892927e896933e45e933e2b6947aa0e80728bc9a5256ce2524449394518c9ebe974a8b90d428a2d587d2a049b500e46981fa8f5402a843b96ca106a45ab7521e728ad0078841298fa10de082807a2dc11d105a172a34611eb174d8b18ba4038c5d125062e49183164313101d86b3068c35886561ac41c30c628718614446976b544a0e900a3073d94501d)
  | 22=>(0x1db91ccd1be11af61a0a191e18321746165a156e14831391129d11a910b50fc10ed50de90cfe0c120b260a3a094e0862077606840590049c03b002c401d800ec0000,0x1d6c532bd6b61f28d53aa5d2981a3d0c836bccd82a3ccc837bc4d83ba039c4d04d3c4c1302aa76bc5c2c7383c285343b274193b274183b2602120397961e2b608417758ec1c758c21c758a81274130327410e28741083e407340fa47740a60a73d362d73c8417735361273534347350a34734a61d407320fa61544ab5295ee9de95eec3691ae756b1cd00471544347150a1c407305443e5b76612b011474700ee0a700d03d5692372ae534046e522764072d944516d130356d122666d1143d6d1123e6d0ca3e6c4cc42688a2174072808835680881d66cc228668e004668cc2d660d030660c617644ee12407244ec17644cc44644cc12644ca45644c21c628e812628c651520cbe680727acd55429945aa92d41d421c07cc2198a2be9c08abe98498bb8c80880e76140753a0c82e9d0601c4e04702268298112794f950fe21282349707a03b1a498118d21ce6c652e1962ca226316498658831cba999a62ca1ed013203b0f6612d87b10cac3d824161e4b1630c681198631c68c318263618b922203b076c0f983ad120c1d680460eae49b074d0a58336452c19aa194acd31d403b0655a6d8325c68c0d9087606c745afe6a9957f2f438bf8ce2c5f6d930203bf6c143ac1b4615f69332bf0cc223f09f07be8d90a3e8d832be8d04d2039e8cf0e3e8b9513e8b63b3e8b445ac214415e8893b3dad8053dad53b2039c8b558bb580737b568975602ae2badaa677ad70977a9906c7a1b2504073a1984c789a0447899e4c764ec0a764e60f760e61c760ba54754c65440734134297410e507410e047410c2c73d2e1c73d12417313631731264b40733116447213e1471d3e1951ae4d2b114419710de1c54f232c9b762b28072f5444c6f5441c6f536636e1342c6e120766d9346c6d9206357a24a68072d12e656d12e3457a2662ad116736d116266c51673533e11aa88a01c4072887c1c668ca0a668ba1965cde1965cc6346408c1c62cec26624e63140736118389856ac2a34870231a390518d17062c684c146329b143154d07501d87ae4d6975a08a8bad18950b600752ed3ab941c8031604d8263026421901d81218a899f24c29fe851425cd92fa7f228b8be9b2635f4d90a2fa6821d01dfa60a89fa5ca4dfa33051f842901f839051f75c811f74b0754d49b7a01cf36c919f36c915f364215ee510a1ee43101ee39051eb640a1eb60a5901ceb451ade96c9ade95c8a1e160915e14d075d9230ad404b4825e5822a01cd04d0a1c8510adc8510a153d930ac343075c14d17153c9b6abc4d19901cb9499c9b9431c9b9428a1a2260a1630a18a5456e726b8822a963305101c)
  | 23=>(0x1dfa1d0e1c221b361a3d19491855176a167e159214a713bc12ca11de10f210060f1a0e1e0d250c290b3d0a510965086c078806a405a804b403c002cc01d800ec0000,0x354d6147447c2353aa30e93aa4a2b387631500a4c2b3104547193e384073191e667191e6155961dab11186f5a277b4af8cc406f0c242584e9868072dc80316c904786b4cc316a10e786a0bc5465cbc3858aa6e2a00cc314072f7534d0bf92115f2bcb3b08ad0b94245451d08c711048ba1456a2e3b1c203d16491898b24896c590c784a145ba50d6613d869849ec21ac1d610b842a03b08428f52f0c5e54208c1d608bc22b04570e18224876c0d240f4cd4fac403b9a8b50bf15c387e1aa467e198987e198867dd6e827dd5e66535248a8073dd3057516240e926f674bcd30667cccc427bd982b5c29f60b99a23b407385a2977450c1d7450a4b516e574b31244b73124467308438500a81e8072b248fd6298456de25ccedc248aedc1bc76dc18456d00ec70a5ad30d00e51faa4a85258ad43686cacc0980642fa5ba437a67a429a94a4cbd90201c9953a05045f911822f492c09ac50604b32a30257941811f8a8bf17a9e4077f16c907f120607f1126f55ca3b2be12c0a7e10c407dd9a897dd9a3b4073dd868b7dd6c747dd120a53524b2bd96c747d18a847d166967d166654073d16649799a24457eac58b918a6f7916678790e838745164474512144072f4ce406d8c4506cd3c5457b2316a00e83857876385186c2e92ca902807279529d613fa0b28507a58a11be9028439a40a1226ba2842fa69a115e9da807a29416509095814254c3e544a36c84203cd850f546b84211c6a109b52f9403dfcbc5434e2a950c20bc05508271474862f8928b7700ac81ac524a06801c203df4cc18bf47e1c3f0b1053f0ae1eacab4235eecc1ebeec30529a930b4039ec7e393eab7203ea9f24bea852e3ea5c253d2d124bd2cb493d292392039d0cc2a3d0be4fa8054df5866618b7c80332e065404bf9067483339740390c629687308a5a13fa3668507946a15a2902a60221003f92103a406210001e89738b50029daa18587d430ae7a9973a150fa1faab7c3f549d87ea01bc036055642786ac852ad5078d8ab4f059562692e8d203d14f4a40a01b980484004e1a40a104eba2848a9c5a10aa9a6842aa3da469444251a510b501e8d18c08c65366d6328a28b17510d58ba10d0918e11aa20cd093106382901d881d024c40c23d61ed01430f5b0f986b3c98c35903261ac00eb0d5b18501d838f460959a2dea0cc50e3046c8c1823602ec118245608b629b045b11d01d8226c60c111232608530bb041a8497f34008967a3d69fc7d332fe330a101dfc60a11fc589a1fc510d1f85a011f76b131f750075f56c98df56c19901cf5451d9503f162ee678f5ee5f111ee5a1d1ed6c0b5ed60179ed5f28901c)
  | 24=>(0x1dd51ce11bf61b0a1a1e193218461753165f15731487139512a111ad10b90fcd0ee10df50d090c1d0b310a450959086e0782069605a404b203be02cc01d800ec0000,0x106490f983228a2959a4aaa06d8142604ab8a81ae8a2c0198874c6b10e403b8d6204bf9aa6b7f99834567a55abf9789f7f9781d5188b64bed74914073ed74287ed66927d9b03b7d9980f7d5989a5269f64bcd8e667c5a23e4073c5982b7c57e577c57c9f7c57c417c524737ad984f7ad7c667a988924073a8cc4f7a0cc517959e9179578a25796010b548c2b7451a3e7450e3e407344820f731240f7310e286fd44045a2aea4af1341d6f07c236e924734072e8d60a490d21f49a358754b8a046a44762351a4114244c8d4a8ca480880ec64b85062a9122a5d6845a265eeb9167a9228b9b31d45729c7a7d2ccd880efc33d2cfab0d0afa30d0ef8afd2cf6accf0f4af880e7a00a8e1a48c480e619b028df21480dea1892b83cf013838f014b1b446c9184928d221d100e4f49c5a276d5ad122680aa368b2e31b2d11d8c240e891461daa22b30e203b115703d88ab4cec44b84b6225a2030e551bd2414009120a6aaa1ac613203b0d5e18d842e4fac15b40f60ad6283055ea2d82af130c11b447608bc26203b0417875802e10ec00fa635faa0132fd3e9bd7e9f460bf4d8195f8ce47a03bf8ae17bf887363f880363f0ad312cab41f5f09907bf05d07beec633a039eec62d3eea0203e8d6343e8c6503e8ad45be8870ca937e285e6cd262039dead363d6d62a3d6bd3a3d6aa283d68f3a3d4bc50bd4bc343cab327a039ca6f25bc8b3363c867283c4da3abc4d14cbc4932e3c2bd43bc24c182039b475023ac6f0e3ac6817bac632839c8f25a9d540d59a871338c7d1820398c6717b8c671338c300cb8a873637aa125b7a8b2e37a8b2037a873a20397a7d2637a630cb789933b78992d3788b23b78620eb72901eb727d2820397274183726c07b708028290d00855c8f25b5a8b18354a128354872a20397b6312a84963068496265462ad2a64de19594a1daa64ce30594a112807264601964cd004640c64b640c44c52b6c82a3cc64b59966a2a2cea3040722cde4062cc64f579e116a1cb454600de4b5f4de4c5f4d0505d05e1d4072e12c609689e23636972f31b461cd228c401460b43862c8f2f3164395101dff72a0516379098b1789ec588038622cc2131163199889a0089a526b280761cd10230e591ad872a070c319c54618bc2f30c5a1518431046c212e234076f0ce054157c3b60ab747b055b94581b5c62c0d8c384c092775035ca3d01d81abca8c0d5a546064018b005b9798027c28962e3728b173974fb68a0901dfb5f231fb5c8c5f86a979f866051f84f909f7569cdf754179f56a9a101cf567115f55a27df554231ee37901eb5b9ade468a5de4429e15dd876a01c)
  | 25=>(0x1dd71ceb1bff1b141a28193d1851175e166c15781484139012a511ba10cf0fdb0ee80df40d020c0e0b230a37094b085f07730687059b04af03c402d801e600f40000,0x78b58a0f8b4408f8af530f8af4bcf8af0b4a6b4d0d7721856f6af50c80e769b88cb8598c1732d926f0b64d8f0afd36f0ae4a0ed19414ed1782e80e6e6878ada1f08dd936109d936051d935851d92d0add628081d62807101cd627875d145109cd44941cd260bdcd18071c8431b9c549875c5468ad01c96f48958a6e1038a2f0eb7e981037e980bab0f53b57aa30a2b1d50940397a62262a5f5494d4701648e92694e0e14e5146b212a3527d5144217a0390c500e2780b8512f14040c6d3e23636892ea6679aca8d27c56c690a2b4076ed4dc5458d623622d0023116613188b10cec45644c622ae33b101f0ad01d862d8a2c219085610b620b085b0f98423408c20fc4c4bb68d6d075e0f901d83a3c8a98128ae8c0943b5035c8c58035446c01988b600b63f3004299501d80204cebd96c3e5ead922af36c82979b10cebc5882b5e26b1f2f06a8c501d9ad08b5dad142bda921f3da5d18bca6528a809016480935548090ed40393ef015b54962b521ed20b30a223721023171122237111a6b6f91a414072864e5d5f21492df18492a8056bd5b174a2c68f856c59bc82bf1bc9880e41d86926045011af7618757aadd2cbd172965e2d14b2ee48971742e0a080ef42dd229788b489705c28251fa1ba296d2dd46d424d6368c3b26678c4201d8d91438c6542506329c0524519b8a88b3c14c3d9c5161ebe2e30f579e101dbad42550e599e18335ca2c19729c60c8f0eb06260a182b688ac15343540760a85143006b981802e544c0166a15fcce482fe6723d7f2844c973686280765d16897eb3d1efeae84cfeac520fea106afc3390afab60eafaab89a80e7a3181efa2cd18fa2bd34fa2bcecfa2b544fa210d0f9b3c3af9b194480e79ae814a4df2e978b6884aaec95d78af504f8ab8a2f8a849ef8a3cba80e74a30f0f42e4d8f4230f0f3368c0f33604cf32f544f32f10af2b3c6c80e72b1cd6f2b0544f2a701ef2a18f0f2234f0b734d953735c096c1e03880e6c1d44cec1b084ec1a0a0ec17450ec13050aeecdc56b9806ae8a683a80e68a3414e7a7014e7a08a0e7a086ae79443aaf94ded672184ce72146c80e67210a2e3a844ce32884ce3234d8e3218d6e09d814df268b8b45712100e688aa32bd50935bd5083dbc51075bc5091558da83aba4e029b9421b101cb34e075b1508d9b1481a1af51141ae469adad4d1b1ad481d9a22787501cce918846748cb2479d83aa30c05050a751b284288758da883ac6d2e0f4076e1c4014459823622ba023115b981889183ac44881d61ed10eb0f5f8f901d87af8aec3d78666186328b08638298431028c21621d610840eb065f25d01d)
  | 26=>(0x1ddc1ce91bf51b091a1e19241840174e165a156e1482138912a511c110cf0fdd0ee90df50d010c150b290a3e09520866077a068f05a304b103bd02cb01d700ec0000,0xb250125267c14522cd8445166c2025038e7a40988a8998803161ac72e203b0b6691585b1062c2d5e545fab1502fd448c57ea10b4918e54c9ea9b2e203be6c7413dec7403dec447bde8439bd4d42a3d49b2bbd48f262fa68c4c039f4a754ba104547993657791ac54588a02c938e61ab3500545a149228072d922734b12d131244ae4c44af87da149a50eb11cbab2350272d841aafda01e89326d5126a02a2fd1dd5d4963aba938b515a8eea17c6654378cca01b86f26d4432ae7a22dc9b5449982b624bc333125b1b1892d8c2c48b42b407618c72e30b6396985b14cc9f09f78a04c5482fd6a9ad25d3e9912e9f448077f598897f56c907f51e66568256e9269f78940cb60bb98a8f500a52080731d1e6651ae3deb1ccc2b715205c7151e6671500666f0b44c51d272e807249d12d07f90261888e759081b3e959eaf681086351f42094b1d09b747b403d0424daa08540544ba80a8011995002a02a5cc0f540994ca8d13754037676396a5dd5954ae936a9e92c7506ea3ea0acb1d4139c5a8275fb40374de74e8853565443ab14a20b540510baa02a36a10d266794728da24bc80ee6792ca8c240eec60de4b622ce0bb115c101889d440c44ca474ccd257403b105f18d882b8dec40d6426205c183086b869842e884c1db40a60eae28a03b074c8c583a08a0c1d042660abc4db055d13d82ad938c15381760a8928203b005c2858019428bfdae284cf93494fd6c9bd7eb4512bf5a2195eece45a03beead51beea10bbeab7402b1f3db5e8d931be8d043be8d0203e8a3202039e8650a3e85c25be6b83abe68725be2d73c3e2ae48be2ae35be25d28a039c88b5cbb59c9c5c8e540bb4bc507adb4777ad7a4b7ad166b799749c4073992065798f020795b278795746b7953867794ee31768c64b764ea28407364d647764d642764bc4f764b8517648031567e4fa967ead2b453219407344801a7442e1474100507404c147393819739202073896266f9421740728654bd2d251355ea8440de28c8ede26434de1dc28ad759052c6d6bd00e5d270b8dd208d6dd2089edd1b080dc264d8dc240b8dba7028db270c680e7094a625b244eaad8c65055ca327aae489955699ca0999e52ca36860e203b1b2105d8d280a0976a1daa22c50eb115b0f934a5859444c44c620af3c203b99a65ea206216250a75e286adc5ec216e864bc328e5076d11983b589e80ec1dac3060e981630717829822fd14c11742c6084f0eb0066a25802dc2880ee359c0afc6d081fc6885dfc5ea8dfc5b1b14589a5af65005df64491901cf46c9d1f46b071f464281f462a35f462995f36c979f36688df16d17901c)
  | 27=>(0x1ddd1cf11c051b191a2d193b1849175d16641572147e138a129e11b210c60fda0eee0e020d100c1c0b280a3d0951086607730687059c04aa03b602c201d700eb0000,0x1dec449bdec342bd6c345aca68c4dd2c3503d2af52bd28b3abd27d3aa039ccc446bccb1283c4d83abac602839a932039a8524b9a4f11b8ca20220398c8d022acb2075888b37b888733b88821c3887d1c3869333b868736a039809b2d374a028374a020374962d3747d3ab746d20370931db629139a0398c2312926750229333901429b492c651e4c632572a312328512eb580100edd6878a85b1862c2ce614604b42a266a75922313ab93ed1e235e6c643203be69b30bd69832b8c8632b8c6518b68572a29c92904a8e5d051e7311a03919aba2ac100600a4402800642ab5a17e658e8555963a10da8ee8403a3ca01e9a11994400963a8c24494c61165048a317951743951892e4c4c497204407624b831b125719d892a8dc920a5dea1cb83c2482a0ea2415035142ac6480761aae27b056b12582aad36c155649600b831a635922a802ac46bf99a1d4077f9541d7f9166e7e97e677e972917e95c62516244abd9888b51620a28073d916727d59c9b7d58e5c535a004bbd8e5d53a2d20bad9a547acfc784073a9866e7a942547898e5c554cb6093aa504b38fa547350e54734942b40731d240471d165c711162b70cfc6e6fd16456f8c6496e4fc786e0dc454072b93662533e50492421769456a12ab4fc5452422f6aa936636a90e784072a8c654680942b552988495284a09b9285a9b926ca93b2d209f8e4234073f18c929f8b8544fa632a3184d9858c2287ac499c04624cc0a3125c96901d8919856c39984961cc33630e5b93d872a0f0c38c25460ad52a30555a5901d82aa13093566fea0a901eb036b9117f33914bf97e9f5f8a8462fc4f8ad01db84fb25f4cc43becc34fbeca50228071b25e0d53c3e0c5483e09f27a039e0853c3dcd73c3dcc543bc89b2d3c4d73c3beb952bbeb43c28670f340390ce0249776116b5cc254754bc54731183d730921471520236fd365a4072e52c6c550a511a6c1e88d212d3dd4613c4548a772e4482b0028131d0480eff32c14ff2d904fe2d112fdb2d04f9b3936f831108a6b4da57823c8a80e580a50aeb62225cb4c08d5ab9532ae4f15154aba727fc88606b1963a01c90726d5174f93d8ba7c88918e4a6a2e8a20317429258ba04a8914cc44807624ae07b1236051891883ac35866661ab22030d5715186334a8c319a4c407606c345b033e9517f3583abf5aa6d5fab73eafd592817ea7c1ebe9ac5d4076e1f8a17d354ceae13eb97ab0d3efa318faf731940f535492f331d3e80e72b0cceefb1940eb1b088ea99c88ea92428ad2d12d2d2c73d66a049280e4029472cc3e951c7459b1c7459755239d5ac73e99943fa84a4e499ca01c)
  | 28=>(0x1de71cfb1c0f1b1c1a2819361842174e1662157714851391129d11b210c70fdb0ee80df40d080c160b240a38094c086007740688059c04b003bd02c901d700eb0000,0x7ab1914faac892faab92cf9b1cfcf9b193ef9ac930f9ab94af72f13080e771bc7af4b447aa35a3137134480ea92462e8a287ae625870e3a7c5680e62a0470afccc3d57c96332bc4c175267c8e5204de49624d1023122e0c501d85b1470c2d7c73604c51c2fe5b2417e210d8b2d303858e902e246b9c2a01d9bd05145a3814a8e228c0c71126f4bb516751a420f98ca24e8c651251407620c03931060101883007ac41803b620b3392666993a87b047cc1db05040760ec94330764a1183b1108c1d868560cd928afc60a1576b250abb580984077adb2517ada4897ad82977a16e98764c63b7250a6754f22ceae1443b4073d9d6995c214e4dc210a0dba10a2b2147652b14b2d245d30d365594500e400a35a2ed45e5468c4506343b18b175288d231c5f5449a0046245a1a203b10669418831c08c4186146205a2030d2808d83a4476c1ca0144ac317d403b006c979802e540c0154235fcb93f2fe500d17eae8fcbf4b4385f4d931203b70e764be18e5a7d5b2727d5a0455deac509deeb64bd51273535a7ee80726b54697733480f730d0cf730cbcf72bd4ab914ee975364a0f33648a80e732e8f0ec9c828ec8ec62eb14046a71c5f56196846dd29408dd1f4a080e5ca448aabc76384c5903151a3f1e18d1747ac499823618b91eb0c390e101d81b1470bf53e385f4ae33af8619757a2e4e4957684a9e0c33f2f0619b101dcc200e1402a19ac33608db952811696a19af36288df35ca95f05e26101c9d11834e84b99d8ca847c970e83ea32923a245194628c2347c914617a807629f2994495c3161ead3c25d680428797892c398a6f61c7307b05618c501dfc6c175fc6c0adfc569bdfc42971fb6c179fb5ca89463e512fb58a8501cfa57a89fa460c5f76b9d1f761a05f761975f75c9c9f756a61f74b17901cf662a89f6428f5f161829f157a59f1411c9f12e8f54d6993aea5f9c901cea569cde96b9c9e961979e950945e9460f5e85fa61e8571d1e6601c901ce651125e6429c9e44d8c1e44c1bde4469455e580b25dd8012d7390c501cc542075c04d97158da1baba491d1ba411cdba409e1b1491cdaf390e101cae469d1ae469c9ae378f5ad51145ad4c1bdad429e14b4a9da8d2e0f901c8c390c53154c9d179a65e8bc4918319501018ba5cc0c5d263b624c02d203b1260029892f8c6c49746d624ba052453d962229ec99449680461ecd2a203b75a6f68a176bc5066322d8331104959aa14a0cbe24b064b0297eb352680efea8808fea44c0fd33470fd2bd0afd24ccefbb3480fab60e6fab609880e77ad53277bad32f166901f163011f161a09f15282955d931aef6318101c)
  | 29=>(0x1e511d651c791b861a9419a118a817af16bd15c914dd13f112fe1205110c101a0f210e270d2b0c320b390a40094c0860076c067a058e04a303b702cb01d700ec0000,0x1f8b9363eccc433eccb45bec8639aef7ca65ea9f11bded1203d6d145a039d6cc3eaab52225cad145bc8be4faaa71325ae7318ba27d263988b15a039988615a5a4a24a2d255752e53e3d57291302ae431c9491cc1ec614a044076dd4e8141dae454f85aae5025ba493e1d6b9118a74c88b12fd4f46319d01df45008d329ce811548b6488b75b24c45008d873301e9769d6ca06af44a03bb8e3648fd688113cd98234475a80a16a635e8426b0ba21d1403ac08048001ec6354b548080180bd7591540c0a00091949742edd31d0a1662042dd16b900f5ba9d32862a8dec1daa3160ec542b0757a5d83aa88a976eb5c8acd508403b065ea6126ad4114097a98604980eb024805133548a13f1a2854cd7728403bf68b37bf68632beab252bea8532a8052225e8ce4c3e8cb45be8c5302039e8af4f3e8aa52be8862e3de902e3dcdc18bac6522b96900a388862e20395e9e22a53bad3221ec401118e17aa1acc15b0b660c583b0c62c1d669640764d48d91e6c54fa391f8b108b71b64243432d088f581548080884c08084003d346b9e84d1ac0a1236a2a844ea8aa175292ea21414008830900044ca3ca01ebb4fa25075925926acc2d3d162a54e445ba445b8d42272460d13924c680760b4fb5081328f4252501509753d342504a350b294c742b751dd4844480003dfc9201d20312000ab347b51090a000825591454a280742420410229c1c500f409408202ba4845080732b4412280714c8a01c212d1dd1068205c300d25d00f519a4ba9104900241124002712403a221041088445000be4500e193a74e807a004e0d085f527505082080861653421d4e5d40c2082022ad94d4052081003d05aca68ffca4203e02d0005f9823aa810a6891b4b17546136265123409901e8917052bedb4685f6da2e2f55726d7aab88898429229e096362f0390a501df036111e56d1c9af4d8995159c2a48c818a667879a667828a667918a01c8da5814c6d0c496367e24b1b339018d9788a9148b5ca22c32d3115990101dd2917b450b2d8286b18709429d74a1a7315b0d260bd821007097364ae8077f982a07f9166c7f8fc2b7f8b4347f5706c7f5666c7f526047f4c4344072e1ecb17bae0eaa6a4a597b9f8eafb31c08fb30ccefb258b4f9b214080e79a5cc4f9a2ce6f7b0d24f7af08af52fd4af529468f524876f11bc9280e6892428e38d014e318868a9e4145609788aa6f42ed5e18898ad1305e80e4495c6f6245d1c30c629bd81b0c62c0d7e966069815b0349125819246280ed9ea96a59ea8dafd68a15fd660e1fd5b8c5fd48999fc6a8e1fc5e19901cfa48875f863185f862a7df859259f8528294d48b7af661999f64f8f501c)
  | 30=>(0x1e4a1d4e1c551b621a6f1983188f17a316af15bc14c313df12e612021109100d0f1a0e280d340c420b4e0a5c09690877078b069f05ac04b803cc02d901e700f40000,0x2181104033910438ce4408e8244404201310203d19a964403b9523d13c4c407b42776954040700229168921ab12a2229cec91f8d411a76b35209dabe42a03da087c4d0c569512ed3ec1126a4788935232462c94622b354113f1ae604077500f6d889d09b4454844a85b3070c0d00314807e3245fd93ba3e9c4d900ef137070dba00dea0e48e520dd2652dd96c1385dca9228ccc5228c40900e4115a8a5ecd533af666a6d7b2e13eb8972844acb3315055ba59231f8c100efb2a136d5a1098a85daa12dd3ac97eb7008b91c4d92fdda912f148a100e4499a1d624bd33a482a8d2822b908c11081d5f8ae47af462a79281488900ef731500bb97c9e49c7147443d8a3a22a41154499631618c318af355a9501d9f358142345605088358b457208271449401c2bfd31d510830002a9c66500f493ac5a8351995142c52a35573d415b14a9ed58b514cc4ca29cec100dd0ad53240d86926604010891082040431a63a175251aa211020810063b2807a00d62d40994ea94958b51be9a6ac4c6654919c1a82552750e6aca806e09d62d086509f4219562d4106108021d562d40c21011028840816c8409c03d01484201ff950208ba7c80a2e962ea892f8aea0ed61da83a1880a0a8b22a03df48b2eb07619f98324098c0964544b852364403b9e229249bd32d204c4076b2c419139246289945bc50b669312edd6c13f59a845fab64fa3fe830801d82af4fabd966575e6af4faea5e27d26ac945118a4609eecb452f75281101d8b11064ee528c5216d42d41d869060ebd4b303568e1391a3134692457407606d72a3036b925812fd14c096e875fad93024bbb9220d209c9159a61680766acc351586402a048b22afb6e0e1231dcc93ed40235e8ce45af165a4101def591e177a14f0b392e3849c941746e275922e148c930d3e236329f15a03b70e2d6a328c39319461b187b4480c1d8c935fcd1462f76b9cd7bb5ce480efbb5cccfb2e93ef434518f33451af234534e8a3480e8a308ae8a189880e6324ccce324caedd248aedca7c62dca68dadca68d8dca18d8aecc70500e6908e5b4653e3d48c701250f62975285dce9415807d60aba023054891501d81b0130c09807e5f8ba2eaf765a2d7b9f4e6bd5b05d4ef77324f56399901de965a61e6589cde2601c957b956ac54f88dc04c175ba411e16a3845a01cb13f1e18ca28e4970e010a1ecd0ea5ba2d128631cd6c30ca314bb5aae403b35630ea08b1452fe688757daccb8bdd9a9749a934b440291922fed24500ef72d0f0994ee489d6bd52ac7328298c22cde918e2b2a2e92393173608d01d872f8e6c397c5761a572630762a4983ab90cc0d723d6048626266bb99201d)
  | 31=>(0x24a4237a224e21251ff91ecd1da61c7d1b511a2518fc17d016a41578144f132311f710cb0fa10e750d490c1d0af109c50899076d0641051803ec02f001f400fa0000,0xea4deac4856b41435863b19465ab7d1fdb986b31fcb1848b1c44d81a08728e81a08702c80937dac2a3ea552367e2a5556621aa5520e7e2ab4581b2281b2032d285d980ba681a8075da8092a14ea90c2a14ea8cd01a3a62cc2a14ea78d309231bd5282a9e78d0ea93e42d7dea16d8c049fc0640a01002722cad6ee5a678c345f6b5f425156698dfc034120102cd11eb42715061ac049308352d750c8a965f51b258a2cd88efa8a95369071b35308772d7524e2aab3550cc93db40496263203a0d94e20ab1520629a854245cf18542b5521a79ac6212a674645fda885984e18092892227ad288952755f406870019cd830055066a0afed92a3c232cfc01a55012ae51242c049f40583801c7a12cc750aa00871550caf3cb43398fa4ed92dc128d4261bab87572aab00540491eabd1eb40d405e0c58ad954b143759fadacfc034210112657e58c381008715c7a128a940499eaf6a46e2d18f3868af5c411a9546a9daa158ad12b2a210971d610f2a8aa2c9685946a024807655c2a15a220202b94508e4a1ae9e74a6d44169f6a15d678a62150ad5166b95558dca02482f6456d6da70b70a691f24418ad144aa92a05a29201e133a98252049a8404ea85f38d9a024a275f57868bf3934c6cc50ff246da70ff2461c7a9ca469b53a8d9ae05a68dfa1109a520602494410bb3417a5a7dd0895c9bcb415a3e93b57d84eb6b4aa69cfc50e2d7b5230c068c9ab0126628f29230c96378b30bb70d7136f265c2c502ca4480754f884b134da4952ad0f885467d0124d319cf8d60080090b542354ee56c21d4e5d08e5c686341b9bce257f01321004c6beafb501243ab0b4bd4c6810b2b4da41c1650a853442b1f0816c6b0f8ffd7750f2655b135f265c52d0126ea8887c588c7d19f43e3ff2f540d089933505a55e2ec31d6b690d1222267ada886138f40493cbb7385528ba93d1426932de558eb912775f402c84013ae93e42d2ab954ab425576e9ac04930801105502dd7445426123618c3e593121592a12e74d36ad52cd42612361ad622a1e56c0490a6356b6d1667cecac2a11aa2cc25dc1ecc42674644442610c6c2d50be7067572a00a774049aede923b5bae7f48f5a567ba48c356555c259292314343255522cc2a124654c322c4548404918217e74d3c827195533a98268d6eecca54d4cd83307546e3c670d36bf32d75092a9ed8c0498ad4f0c94080b3003d376226fed33a93ae0d30aa72d742f916e5f4224c5db6c322c455c40495f6236c6c38f42548c08171021d33a2126ad0c8e12cf50ae95ecec2a150a2cd98a14adcc049c32c4658c22175e40c225c5d0ad98a1fedcdb4e156c4c3e26b5dd40c0b0805c269472d440494cbb564a04248802efa01a0504cc50037868b311b3d6879543166ad71b81ca128fe56ba024c8b3d32b605058401eda70b762604409041e05759041e00475a93a00824820e00a64900e024b08004101b02312123e7068493a1fa8c048042221201082848102083202001e81848040b64820e804c808040291e21a424828403b5e2158648e8514946a01eb04082e221020b8b24410e21d10138425963a2bd1043ac080108a408410007a71080b8dd4408e84184080a64404e305102384aeb13a10ee706a281102001e)
  | 32=>(0x25592430230421db20af1f861e5a1d2e1c021ad619aa187e17551629150013d712ab118210560f2d0e040cdb0bb20a86095a082e070205d904ad03810258012c0000,0x1b0b6484ad8416854a045a8104e04758210e9270a5246045a8102e1288f4e5afa0160a00024c1599a2aa1186ade1213e6c6612150907466af46cab8a0408aa02e7e00d088085557d2a6024df5b347d5a98d79e360087b335425b0331d0a8542a4364b1bc50d0c9637a43594bdb31d0124c218c6ad0287548274aae54f4d4598499eb0a85598b364588ab5b4dd8f08fb0202c082701267aab380b99ac28eeb25246476a0996638eae506e786a5134e7a6a3040bce9a15c6bc59809325408465a3351442da6744245da5daeec36b2534259eb315edbc686a33950ea954e2656809241b4689ab490ca38eb0ac195f1addd0e4f1b11cba0b2a475444fdb22cf4c5db4cd9759580929247b4f5b111ce51ab4dcf747db1d262bb6ad922ab32a924794f5a9242bcf5aa14ea192809315cba362acec72ce9a82c00ce9a12d8133281c0c36c6b7d05a8eeb7d0ba716b992027168093990ba8ee8733794dab6922a332b6915671686d381332a6d35eb5aa51006a16a5114a8728092304274e9b25400c65a6ec44cf5ac94d99f2a3d73235284ed8dc9c851aa8dc1a3bd324fd80936577ad6d0ae22e90d82cbd389522ab545f57cde726942a15aa54dfc04c62015289b20540495f61263ad5f60e63ad65a3ce7ed4499b5095bdebcaed40e81188940a4058155728354ab40493c89377613cdd486afe026090019d6aea021232086229973234968ef4c96c6146b8d6b6024a35d790343b2ed41d716bdad7d69aef530d0d65c6b5b41b9418637f34cd7b509c3023590124159c9a630be7fa2450fd73b4dd4198dc82b430855b5b64a8109d35933fc5350a368795b0124418c890a55d88c59a3d3be902a6136a8d6a6136a1628560b34acbf80c82401f806814000928922207eaf913640aa5d47b4f58542b55198460aeae9a6ed2bcf584d78802aa124774fd8092a1445af4225d70c251ee6b50d5f6a894d95508d527b4267527484268dc01542094c0d440491ea2d056b772d32a618ad7d2a614aa89216162804e3a144c9d7f6906688f5a8253c42ba024be5c9a6308f7e208d08f7e20c50c8b3d3110c8b49d2142ba56b3b560a81b3b6958f28fb0124a7921a8a63c644d1a035514f185332cdd9a419f678e862e9da9c844baa4a0843093c9c80925115abeaa510e621ea510e64f6a15d2b4f1a04ca8dc1ac16661c6ac166699ab255a65f2809255c66c59a1daa656e867b17d8da68d3459184e2a0c3187ebfd122844a75c81a0b4424d58092bdc0e89a8542f9d21b255a6646abd38289aa6136a576addd0e519868bed9cab45ace9ca8092e50c64868542f9d19a24567cf584132cdd98512714f585135d4f586fb814da86fb79b2280937dbca6d5cce1d56b42d9c0a6d42e506e40c279386ecc3258ded8d18275274d3763c27ac049a6e3427ada563ca7ada562227adaaa151fb4208566ce4315c86d8c31599278d1dec86d8c0490fa3c6c6d02d532b75fac8d023422555ab6c32524656d1221aa74d92a00232da6e3422cc04912d0f2b63900eada298d5a43aabe48a970ab94d19baab941a9baaa5544a6ca14ac73646024d1692a1fad15e29ecad15e2a1fabe4849f5a8537b6b2a131afaeb6059d8801e100e74622024f15ad8a1a1e2b5b4868252f949611522f682115211ab212ea4444a12eee4c3a100a47812024)
  | 33=>(0x29ff28b6275f261624cd2374222920de1f921e461cfb1ba11a5518fb17a8165d150413c0127411240fd80e940d480bf10aa5094d07f106a8055c041102b5015c0000,0x4f49084d0a0ccc036a9912296abca911e886adaa24c248fb5bed1433bcaa72c610ee985f2a8060180a3fc09428003fd08900580ffc30270007ff10918001929232009d5623b614a109b746d2bb4f8116010080154039060dc86ffac80c497ce13eae690b6b829f29fe850802c1fe83092013510ea3003916a82291280a2b54842644d5910347948c35034b14cb553156d4fc4260c0115fe324a90c25152b003d23e4a07c6c051fc82901180408817871a07f818401a3e02580408404e6ad00c49f025802080139aa228f6aaaa20a410402a8c10033db508ac03c4548af5532b74c2b0553ed4359120f6ad609545a9b49f912327949a53c54cd4051f086802021fc8231e002c54147302a41c820e3590a613640a8f8834010507f80c428023d0b43ae280a2404d02685a2ac82165daa510a7242a41c820e8191fe3d6a5e9466c3a15287f017e01312229aa39e80a2ffc647cf584059110e8bfe850940111de57e4f6902e7feb6e9f082c040407e819020106910ccf9480a27e52b4b251ff0520026248cd84b25282c294f3d47a918715d3f901a43205ffcc83b0b21559b501501470258174b50ffc20c30006604f2cbd3780560001400dff5281b9100660337ec7c10b030021869c118a34055d0a20c7c8c2492c27d8d00260337ed2be620b18c211122758caac22821008b30bf547480d0e74dd405180a413a77456a8886e6b1068c15d1b42d4c78416507e419020197ccbd30e251ffc40c600022849ad6f5015512444100f27a431167d88d92a905947fe10a1800247555c3257e08c80808081f079085442d969946a02986f46b009485f48d0235fca0439a94aac288104166860dd3f4ff40c40c41ff422420094498f0405c051ff824404a0ce6758032efc0a60101804d28e58c0a2714d032968112a481bb6106e792b968dd6a02e1fa02af842c010092e294600aa4f41755257f20a448089bb26f597511e722476a15c48c0e5136a444382027dd4185e16a864988e97a7f2188080c62ea2da50a7fa10c38001fa04c2400ffa21450045608d0a74a028dff52818911de9928a283e40580410450863a98a60294476657fc89118013ff4c08c008895022c4fa029df4a48c58affa10610048f5410e1ba845203e29a459883833adf5ffecd5a984ffadeba3f204c02c00289c5d7902c505a70e4d289b6908cb3407a398e8aa1d0bf2bb4ff82840161f9032020643cb2ba3da0278f5051cc0a9b6910c2ca1ac9905ff63fe06102503fa08c5400113a40c3828772031b463fa0c80058028904861c9b09a345f0195f8164020180216d6107642b8cd6c50d08b328506740d252221c109152bb09f4055528ac19c147c41603008ac1503039498d06552d58eb4119054d371a129148c11ed51b43e40680418051fd062080203fc04a0291f0158020827f0588000884dab1480175555050208043a28ae0ed089105f0394055e0168000820ff4224100874222975a503e40d008187f910a100208731c15ed4215c7854e51868c078394055042421392469b04a26a44885681ca4198219d5affa24210047f2184200c924107eaeab35504ce3a028885029ee9ad64183eaea8d31807ff610ba4213623fe0892400875244ee4a956844d6ba86488acfaa02895d0e13b94399412396c8571af3575a2d891601d68a680b6ed5ebdfb8db5ff44482008ff420c1008051fc1460202012766407f0df8162020400245130758dfc16100024034d380b3ec2364ecd1450ff428430080551b258a5ae8986844d6ba11221265ae9ff248420040fc82901022aaaa024044355402fbb683f2094040c02afc0a900021046c9f98d8a0263c424ed800408aa08e001826101380043e8500e01f803442000c474e454a02a)
  | 34=>(0x29db288f274425f224a7235c221020c51f791e2e1ce31b891a2f18e31798164d14f3139a124e10f70f9e0e530d080bae0a63091807cf067c053303df0295014c0000,0x68a580ef6543e9d21ef751b9d21f7743b8829f230a94c81d630a94449ceb0be444afbb20051c532d0145e2a339f1a894162dc2a45996a833a67fa64947ad54c0accfa6acaab9f4a1f2058020c5908eb858a028c032b54e9555245040840fd016020212bebf29ba88833bf0854894922d1fa217410cead213440d72980a615c7846152e5526591d21ccafc9ed0be4468fcb47a312676547a15276d544a0b473bd4538e04fe301444a8ef939a553ac1983a4498fd811a456a78970a45984e98aa52495f93da4d1a398e8add41a4edaa0288ad1245a06e64c84d64a8990c89fc6400a39a86a5e2a39a86a8a51819a76fb4d04ce3a409999871a028d3366903f4ba94e742f49e54e742f42712893d2d09a2067f4d1084479eb4a1751d453433d31073ac051229183a7d486f4673e3436930334ed0ca2833cad129a4190f487527153f48ab27153f48d9517657405116615a7a69582a062429fe82521141f082c0c040fc825060136913a308295822063f6946e8fe89280a2b7d1fd12567a460e9f55ea8aa7def4f48aa7f6f09c4922d032f153447ad214d3ecf1d214cf654ad0144daedc802f08c10991d943f909408060f8434020502ddd1bc32509a307908553cfe4e5bcb03a9205b1ac05509a205b1ac40b8816c6b7f0584080802b0440ca350d9d1915c744a78c41ceb19e8a83ab7437bd874bb50155688c27def263c42535d3fd0910c023f90520c021f1058000a25cc8547ed25cc854d5d0ae4d10fa30144109b19e4a85d1a21f4642b88b8b6aa371903b8670cb11909a1528923ed640095fa1da8f4a11d5ca02885549f19556c9621c614381308b98c8b312506748c1097539480709f5bd482d1911d548014670194051632250bb8d3c8f4ef8eb0c8b1152e146f317420171288771003c0947f2400f1ff460440083ff04482440157fa14208041fe848840107fa10a0804e861e85a5989a4e82c22a122ec15aac8b191095ab6203c41968180aa03c41963586ca441e3184a08ef1eca06c209fb58602641631a5846036a98492481f7186b24c163180a24519073ac0d043e242b117e768d3fc3ff0c11c000be4ed90a843554b4470d0ffc2123001f816200078015431b30a63a05eb9084cc83fa0c40c00145234251abc02d0000880ff8244300095449ad00e3a1410fc0680aa47c7652dd6578885e6b7333dc41077fd14200742aad13cb854298628fcb247555c6c50aa92083f10144f299a8b1a8031033ca6100e4903924088578dca1fe05206004dd88981fa1fe06106004599ca833a028dd418cde0a11221ce3b28ce4c22ddaa3f542137968448839b10a2f74a20e75b3d579aea02112a8d28ae80aaf74f1534d4078831f23266d77ce3d23bd26c9ed0ab32109e14daf9c802f257cccc38d356440cfa50144c78c8ac8a6ac8819d3a57fabaa72a3fc0bf808cc54d08808e3fa02c01484f6adcadba3fa01a01900288e5501f730f34c22e6343249166e53f901a41a01ff0462a00263427586d7fd0c10802216d40d6dd0144e6ad00cb320944a0fe18e2b5e95b7450584a8e9a3ff0c08034339186379eaaaca0884001ac9a03ba6029fd0320300692194c0075429082edb24ad6e56dd4159088c5b20853549dd21e550d745392439d8450144eaaea02c48ad14f74d3440daef95ca2a9c08d9d513d2d027128c592c157b41fe02512003e10b00012014ffc0a47000ffc28401a087d47f4495fa8465bcd48ab4a302953ae0873cac209308b98d129db1005c05106a141a4610f2a8236211b2a443b29b5429002ed811e240aa43caa1973a1fe029620062ca78814a028aaa08a61001b00b382727fa04a04c0556045308042da37a28a7fe04c028442ba5682ca45988d833a028)
  | 35=>(0x2d982c112a9829182791260a248322fc21711fea1e611cda1b5119ca184116b5152e13c2126811110fb50e6a0d110bb80a74092907e00687054303ff02a6015a0000,0x89300a7c8952a99b46f0b1408932031be35182f69174f3408ff0253c91531abc85f2b9409cb021bc8f41142007401900613b679200d3a07cc02ef14213ca0527922845580ccde0a115e04ab55a9bc9970b16b6112e10737a28455824cef9a02e9e10887e0357f03d20340485088a0407000b0103030c0809e92650981c14923da200b912d881c372107fe6c08480402fcad2809cb7408210463ab95308953b3269408a71a4190f56c9935411d145558522e630408530651c55408331a21acd40611fe00b7a1ab69d813363328208908c80320105e10737a29a2430c274ba8105670231468115e0c8ba5a811fe0897a1a80c27fd109100261226ce74f955608d09ada43028a4684640702edc88a6b9d4da4946bce1d0277c448f12d02494421f80d01846a89a0ce0a04258849a00e04bb8c44c63a8350a50a3626084302e009808dd0b749b796040e8506daba04538191e25a030d809a48381940dd90c13921535e00ddf38f5928e75c11b1588ec0a8127d425550a732c2c0b451251cef409af20a3981406100644a39de854235551459a5116ebea5ae81042023739e812364247762b3d57938a58ea74ced4ad459810a6444313e80c2a1246936f2d0ae3c2b0e78c082518919bd4089d18a58b9437fd6b514425ace3bef4d73408371295aad536c6f28339b4061056043b3de8460bda45ce98169e041f91eb004a50063b282a02508502138b444478c65a63569ace912812164d6006b80c279bacfb3c7453265373598d3699b2d30b1426d336a2e7ac25112a24ad6c0827018dd3b4091111139cf408551251cef406144602a739e8132e083b32a811aa62075ca8a85308393748da4a90dd6a8b11d79226a4682456c0f440b8120244535ce80c2c171a75e6ec269d2fc6a4440cf7210989f5b4e20214d6943e5935ab1bf41110a184841008272115c5140add08b1de14061be8214d51cf4b7d3013b003c09b761900e9c09cb08939214086d08c3be34084b1cd1701c08df2650981c4e18846f7bc40612c2641358695d2701f40178863300bbc58864b655954f19676700750079282601760078103a041f3deac913673a7ca80c2406444510112e6402f37e903a0c0faba949a50170f6903a441791e95d2701f0f6924e0807b7a8127a05a15280b38056a24f18df42e8840e26da2430b2bfc289000243ff8c04c0007fe181280007f8094a0006908a2b10a02aff0311c0008110b72d74493bda820702f4c920685e0168001041dcceb0065c3fd0850c000ad14f74814055e0068000f81509171003c6d20b484071288931003d55550100880ff430450002bec1ccd7d0a9f19119940553e6c6670693f25520ceb6122a180386c2d91803b7d3b62803b7d32e2803b7d55e2803934a3be87e80a21e55150fd091d5573a747ea50a6eb5110b003e5f42ac475d4057805600024033654dd10507f4128280005523acaa6c284c68dba02a2a514e1403842da379f4aaaa8a0810405f7a819f4a1ff860460003fe0c20c0002a9bb4af03f5452342476b16476ccad5138c8814a9753d30675122566422a47555ce0d44884981ca027ac11a11b1500e401bb6c35bc842665ff4218a009a69107cc3487318f2c748571af0594ac159505940517aa50235282f193bac681710358d6ad441fce4a7158709dca436870967a493afb9c5a4d183ca53a0288355f703155515102220089109d03943f1068000c0a091315db433147b43dd0cc51e50f7433142bc3dd01554f884a3ba8871455b35b3a3228eeabad4955955759e295ba8130794a7512213a422a15d2d45b5013c069ee82ca30931073ad0963228eea8ccad53a555795aa74a91d5113835582b2a362a68529d295013ce9a49ab6a2f74422fbdbf86c2040203990723a6289af08a5f76c5d38d6b5c814a90c9ef6069a441e3180ab59260b052936ab1e16286fa4327bdb75305321aa00c60669dad904d3a1298561fe9b2a4e460669d80a2093213592bffcffdb010fff3ff6a0407c21600030101aa8a30aa7193e32a02058244563184a9a828e4a02a)
  | 36=>(0x31532f972de32c5c2ad5294c27c1263524ae2322219b20131e871d001b7919ed186216db156213da125010c90f420dce0c470abb093407a906200497030e01870000,0x7f910c180640187325140d87885116613a10e3f2c16cbabdaabda91068d45c4f29b47e41482818206097719d67f48f40b94159482dab01b7c301f301b6ae9048c508659c94a0921b18a916634ac2bd9c4f652a15aa600f0ce8ff030a02c00b0098401af596ba005480888010a01aff82940004407c02b000104fd4548188dfa07fe2c08001c07050d0a9aba07e02c8001080c00e0431400045584c8cdea030924c48221000927222189f5289a71132d740d8098574574093d05d0c01c08a71cb1009c0aa860a050119292343513740612a91f2b33d607808d5ca9da05553104080c04758219de7acc57b473a1fa06908e9ea9ca05f99084d56a046a8503eaea030e0259a09b2b4bfe1d221937428938a93a3ec0a330e8194b5308350212d74095126b0035c1c040624181026d24a95e2cc06136925281059409411813921409a55411bfd4160400ac02300d5108959bd40877021bde5410c97419701c096508a5d69406150a421ba76a6154e0be982b510ca93e32ab510aa93e32aa6d24a7ba0b2867aaf35d589842da1cafe9c810da061786e80c3111ce86a26ea05b8a38289abf98d21c259e84f2094afcb184a23d3be772812a6107f392b111ce3ba476841328c314d580c20ac44567d50da5b24246650954d38899eb5f7881b2ab6308c15d4e59d34608398f29d3025cc604e48502d14301e0e50186030640890206018248890202a0456071ad022bc4a462c503fe142800124db7050f4aed03ffd00d509015a986d8d7b301857322c71d2250824629aa1c502584682671d022b446172dd0200451267650217c06972dd0200c482f23d02294682671d01847f8a24ceca85566d50f2b61a4de53795ba1928e750b486cf55e4e28a5a9e41a8579c2aac10e76336761066cb62120a03082f04101b1c47a640eb1b6c20b465cad92c08491f7f86755821ceaae2cc08251283ab740899108bd07408650235b9740614abdf4bb4cb55e9c15ed5bf5508d519b1b351220e63da7ad0ae3a6aaeced6a65023362cc3251ceb828cd928e750b1634061a807159308681a80713640aa2cc49474cf5a03466d50d9da713267c2586810e615835da8113a05a3b7e8117e00afba680c21d44c474bd024044a26ead022fc4516b850225c222e05510022833c32b4da66d45d95d0224d9d40197022645126765018452828cde0a114a023778290de9ce5217a44ba228e09cb691913b92e216c9c09fc6493699b43916664ab4d5f4fd80ba604208c8210172a088f3d68114206337828104e1a13942810c2059375681156221ba7695543c1431e2bc9b8ac4a38280c3f5329b18f6604198116dcba043a8b02e96ad2401a7d9e3a13c82f49b796059d8065f28a9bb1116693d69bb1c51a13d603093d02d0c01d728752d337555ed335ed5bf42797cc9b27b518214aade74c093918139214118200b400d05f268d6ade8c0612460317862864aaa55f4a9a6ec2bd304dd8100e086b79a810aa212b4d283021107040c03408205880605ca6d563db180c2e523632e56d728271d7376b94139579bb105a3ae200b882d1150405d08b3551d196dc10c92b5495e98a194aee80b603c5a06809081d43d244b363a7750d46fd0221c40ded3509b51930c541100e290b6ec94e264cf8550513890a58d7130186fa64c31427d0be5da314f7d0e64c9a5af7d0234c7eff1150221d6245c0703fe1608000e623b02a042a54c2a9c24cb5d0184568988cd5a9548f86a9f8a04ba8899002e04048fc02c000c090f8026006908d045c0aa046e84c8801e05789041d35a030a2917019301c09a1011dbc1409170b09d73536ac54b505942a11aa7ba78c08370329d4940bdd2483ccb409e901c5cb740611b21cebd6b204528388e97a05148941de1a07fc2910002c04e28889ce7a056a8126eb6aa264ea8ea29ad331032152760308c17b6569d30451081900644db42d324165022ac3066eed024045486e6d020ac0e160a5022dc188f18504118419006401862a39d325b1a69c71428d8d81adea861403810ea3223146a2444455bcf5a5523e5027e281a80728ab66812ea0be200b80c2b14a01673d17aa1853f8f10265c113665502374004c00f4da66d7053e502f74d2074a54aa714eccfc5022bc920e0650184f68219de7a05688258d6da9548fa5a858a1a8ce649ab6a13086d11720605bba1c8802e0a240125048415091749b796030)
  | 37=>(0x369a34f6334b31942fdb2e1f2c762abc2900274d259323e7223520791ebf1d051b52199617dd1624147812c411110f5e0dae0bf40a41088a06d3051a036701b00000,0x3e40582c08302144d750c079f69b51934731d1588e0a69f678ebfc08c4148052459888a1c833a89111156f039518212a22e71280ce0043e519c06559248aef840ed57248aef840ed5528a0ff6382558882abf5b74d0d54c0fd524854038a56f0afb5450818ad5682b01a45098023ba768da48d0e1e811a112238a95a07289bb2811c059f638036e758e5b58662873a21ae5affe121841540017f03c603a46b203698d0992894d9446087a77c200f188e1e9183a7d4ffc1121890224188e129285b85478a417743cc8d4cb8ba26d5fc4420d4c0c31427d01b732ed96bdf4bb421b51d41ec27d172a2c0732cc547f411847b8e001fd0253e00980031a58e59ad48d026d3a6a9032cc4daf9c4a466ad01b4aa5fe624cf59202a2e9aa4ee956255ed023ea8716bdae2ff89859284a41963590b6206b5ac2eb1744436318aeb40c01023778280d3608789bceb52bf0834234010202613daa5035ae8b2d102fdd546638056e9a66b2ebfc88c018c043034cc40c9067958d14e2908adc4a036ffc3fd8891c000954f09814caaa04918caac63e587f80c424c013006aa607ead0f688964caf3805ae071e9b381440383410e906795d2036e061d7d3f47ea5249f339418637fa06844481121d013b1ed89b947f808e00d52005ffcd538499eb04aa47cb027f1a334aa068a076406b04e324b5061ac64b65544440473f94543414314c67264c4866b0d09cd5115e75a9464a39d42c400f128e6513058295fc4190189062001b64a40d95480475ca1b4016f43509e5f206569a52244f759e55ed09232115c5161355401c65d1ad5430e410e6f3d23052bd24d5b501a459888b329f8a6a272c016f435112235ea7a71ebfd098011c04606fb9f3aaf8caa215c48d8dc0e51c921ceabe8a68209c3277ddcac06bffc442223008c03f00b254091009f32055a051891ff006c118300040a7346c06ee51a88330625bcd47426740a2eead12891b1095a69406d308955221b894230444440cf350d3762353544d454245ca446b2d112e18774eab94fe40c824c013014426c9a21b875fe4620446011801b7fc13042180861f901a416088004a2714f9c400f10ee2a37d8ca15ff429014904241fd00d41308800924907c905e33150cad2911acb406d1e9cb0a919d54408829a89882a9772223a203d110f2a8a33a75690ee44233c670c13cb64528c87a4daaa4c1466b51166336ade21a80d7fc8460a2408907e219021a00681ff82445060418200c31e69d8ae9fe8290912044804c3edb0433728954ff4dd99f8a06ea2d4fe589280da03474d3a46cd3fd0c2003600d1ffc60804580161ff031013200c809e4138642cfb13691f54119b34085b10359018909e911d54d3b9406d3b677e87a10a8b95378d40de1afc20d08b004041a6994436c434e26d3a6bd64013bfe8a100630188112215ecf2af6bf8862027008c00369445384b0ea3afe81888980260130fb6890d6ba41a853886b09a155610a724202172863110bb86ff8284f002c008e4e80c70967a034bbbbbabb9db1113e213673a7ca8207c850eec56442b8e9aab83da925b06d102d0b246cd00e65882a274c286828784f882c1405101403595488ac20df8a4c214c4386aed13f222ec86b6aa456c0f440b32c9453a9106cf7a4f242c2a46755201c43c71b52993691f2b32009c06b308212c11bbb486f24619762baf840be40b655510b6206b5a7d292a91b1485d294ff821486201883f409864091022a14010a5394280d6e59c841d9954fe812819402500954839884e6b7fe061043810a106e441b2e9ef48f4ae1e94a1daffc052843010c1fe029054805200d675c4696a0c3589134a4262df6af8216010684180d24198434ea3a04c22b4c4163187f80c4146011804e18862d032d83e8068f003400036fc81608a4029041082adf2b0ed7fa0c84448112027938830d9ef48c15d4ef9800e3fc0a411480523fe029211804613c8732243bc7406b8eb00bbc5eda7e20b00d2014801b48cb9fc56da2cd1e1f6c63de9752620b420b32ffe12213040c1046ca8b881afea7fe0a1054811200da02ca02e1ecc44f20cc90a6e3d034512a680732cfe4250b012404117e44872ebc75f8432013404c01d2031c2b69bf442ba579c07dd301b4598f6ae0833a15c6a9e86a1928b66e38238e2aa61a107e107795bfc8851803200c21e550c28379d8150a098bb52127fa148421808600dad4c6bcc036a990ae96a601b54c4dd8e28d0a22a6aa8cffe7231d7fa11258046010ff031003a00c9fc8460603100c4da47da2c801701ac12ed12535928112ca4162ed4a11a2792886b968fe829005a0148ffa182485021414ffb47fb1eba6ffa10a70054010d55c07df8863a036a865a9805de37fa182380460109416915ab1215ff842503200c82bc49ad6e577510a6932cc6bc289bb26f51d4535ff84488a10284035)
  | 38=>(0x398437ab35d233f2321630362e562c7b2a9b28b726d424f4231a214f1f6c1d8b1ba319c317e31610145712ab11020f500d960bdc0a33087a06c00506035b01ab0000,0xbb31c102c3dbf5061226809a022814de590f4807eec241c0db6b9d3cd0919577028dbab5180a1b480c01840aab028c8a080402fcd2a4112e7ad01d459b498c48cdea249c552ff72ff387ff17fe1216000a1051101a804a004f082d6eb8ac2a921011301a00130401831dde7a47a39913130353b5e80ea01c5ac6eb54c556a8895c894caaa0827202d89f5bd42c122ab228b6c2aff07a106ffcbd5044b8255eefa6ca3ffcbff48300c102194c2b682178580ee40c44402c203083d560a740a7ba6a610421014a050890a1880011c0430ff8832294040102cd541f44130728bff1ad31231ca63fe20c8b10100400eb1bc02efa0c7fd4578d21cc21d81a0ab11096821a2d423d7a43520375a85429835d024fd30ff9a42060518048a5351bb011b37420cc881660a78580ee2dc29ce75548d4809c42d442c5ca600700ca60488102f5ca49e808ed58216d7ad8cc8047248141a026801e041229b420c018404c6b0278478d8d80ee16d0e57f514424236440d6b480474304924a48212094220266019804608d90e75481e355410850c14200b009a55fd2415d1b459a483e481e32501d4c79df89a0e7ca08d94392013bc3498088f021c083016080250023808607fc8851803400c1d5d40522200520947da45ca11731a9d44a8e4a0e90d01ddfc80bac0b8f20a12324843109b98d56622cb228b7fa83544238f8e548d07fc912109402504902904108c02302ea4c29e8217e9a4e4e046606628d01dc4300c3024c083120e431f420b02aa7e4aa4c01ec00f2221622108804509d3022f8227af548290452094805207f0464158020220fe03d02b00005803b8931095a6952341212326209b3a2a3fcc446844766d05caa778053e44a0aab028aa082820127a0ba2233782821bc86ceec4b6d04aabeec9f292ea03b8213c49a841a1611ba006107321a85538113dcb818a4ffe214450414104eb81180b4ef1a11b258acae4023a2532e200cced7a1216045b4d6b7a80ebff4908d88b0025ffedca8922ee3273564076c47dd7f29ea69026515216d0e57f4804f282c00c918715d54aaa86a886f954139288d208c2b01c5cb79236620770c828411e046810a022b51444d06705080730ada025ef60c9559f4c12403c127a05a222b7129142089622488124859038d030c5ca03b9a3303ba019fa610ed8916039601c18b21c21a2359ea05c40d640b69ad04058655c6da6ca80d1d3200fa00dc257c911681165d847274066c0638501dfe04681580201003e04680c121048020dc0cf6b9c7d50209c2466b2d5a505b2f4def0de1c56833d58fd83d6dd253c820e682671d03fe4448624089001e5be97b4e1a833a4608c503040205020d3a0336031c28237425ca0c6f452121601009a02281069c459c41a9d5092206f20672c6823741bc32466f501dffc8890489122011a67807680732c160a481fabe32a85749c07d005ffb4059945d840e47a88121838383a7d4121600eb9264d686b25c0e4c0f84d01dff85820803a00a12763a073c66c6b25552a9e3ba8cc67a8809340ca5a69ab01e901fa5502ffc666d45c598131abc8bf1801c0e089e396d414a03985b1035113a7456a20ef64c7fd7fd130220c0830623af217c30071ff006c1185000216c40d444fa515f60e631073ac0d85b2644300701b4c2254f5d50470954bfcc4e9eb0954bfcc5f9eb0954bfcdd49eb2364b152b46c54e18c6ad026f54aa4451bc80172ca425549531d01a5ca18c482fe184da5fc6acc59a6ec44c301e7d8fe0131e00580213440bf75519953e3221c2772a88476c49177186c381248b37280d2364b1448c6c53fe0893c00b001ff0309e00680013daa903592925cb45c0c4e73d05d9b00333782bff0c8044a012842d881ad6a3ca035bef6331033ca6ff210c81904020188e5d1819a76311d794de1803856f870aad967a12761c2ab659e83f80683c00b003c5212fb1e2c680db990820363b8681649883c8b1d617aa1c2a6a772848c870a9a9dca041b8c277f6318c951131c03996ffa0c200d403409650d87b540ca036e64cd4e6a36d417848cde0adb44c826df2af8d080114499d94147b494422f41d08f4e04fe208d67201d724c9ad1f40583a0078001a42b8e9b198c2a06c37922248038128dd4c84d64affc3fd8911c00042b9408cd8d9a22846696311b68be45daccf8a2a0d043d01497ad80da2844856ab4158833120d9ef5b610a69f613e78eaaa822814501143690460353b669fe84c00c303083f20641c0830203f80983c00b00036837184bffde1a37d2b0356a9d29fe83081350454ff2034894080201869c11bbb16604568922cdca0889709139cf0562251da34f27b680da1d545d7f51e55429d419175ed34cc40d6ac6fd0cc09cfb3c769082f01c3be339413868ecfaf054cea608c82c6357a1d8771581d01a403820ef2b6d93899311499d141fa9c09fc411a0da4a0cf2a0c57c21601824209026172a20cb40c9a4b21e68981a5f22f5601410501ac2d969b078dfa144cc11c059f6d7461bccf95ca82f09139cf5b617c9b45dc53dace472ac04956a894b02e96a95a42b8f0aa283da034)
  | 39=>(0x3ed53cc53aaa3890367d346b325a304a2e372c242a0b27f825e423cb21b81fd01df71c251a45185e1685149b12d010e90f0d0d2d0b430963077b058f03b501d90000,0x1e290b9b991e7616a54a45d448845de304da5fc635474c5995289b09e1c8d2055a09057d0f1047a060a34aa2dc69d79bb217c341f464ef5adb55303b30338fa4ec0835a984b9849c757664431946511cb114b8dd4c25ec3a3a83da4126516611713d31881f15079e33bd63628dc3c0f56d2e58dbfa052680560148041186ade3feb72b6e810a190e8bc169e29e68b24915df08ceb06a075240ef754774f18817103d9e757d3f6253c620f22c75a129a29e039a03dd76e6069a541e78cef58dbfa0c40cec30100e8042fd4c16e82862a03a426881deea8ee9e321dc512f3451cd9193763ca196f3ee634d6705750309ade76f820fe20ef6940f52b743c0f56d2e58dae53ff7236220f70c083c2230c570c5307688010f93df4a9277506e3bfb54a846f8efe4b11ca11f2cbd306fa41e71b479d29937638a342380b3ec172863615120bf86a64496c486ebcb3b020d7251eef1168471ca09141ba891dd3c6874a45d448845de369a541e78c441ee1a053c073407baedcc20531df26886de26201c64cf8550427d09c4944cc98864f4810670c4136a996bdf41142241bb8cb5efa0d671c03c4500f2569225156314637caae54c08ec086474850c9515b8d11158c6558b044cd2863155048b8ca7c631d5d98106a9d2bc900f5058593c8271db04599d9572e06c08c093e25a0947da48c23169e53e80d0f002e00b001fc04cd801e005800bef1036551027fa61a4a6107250726b9020cc6b02784920f32d4f22ffed916233aa820bc64ee79cfd58c98d6046a9181e24a4da47c74cd086eb504a229540c2237dd9d08aa3e4541148948351173ec411af1a0419cd5116196635e15fd00d4190019806411e9cb0ab39d518145b2644efc08d6e5d3013a0b380b71a6ecff0131d003c00d00032596a31b37ea79442b8d0bfa14672950217ea45970f4a0ce6d4d2506e5066e459597ae4247762966ecd3894c5baf10c5a0689d1817981396331133a2120f294e94a916696a9661193ecd808d458c45c4f4c6041ff012c0a29c0230022593a2a6720a8969ba892bd8d4fd07b4134905bc731dd3c64a225441c8a16e15442d416c416e3431a455cd7008969bd945588eb9dfa89b27a041c9506f18f4f11b94ae5854d814dccb0b37fd6b4faae80a68409012a218a7a26fd249601b243f54c91512b881b281aa81917f40c87008c0204506d3af263c7345c070214a2254354a816015064a39d42cc066fd9208d43abf2bd43b550a85300fb00bc6667a4743a0792d73500c0a0c4123048410050909122048048802a0112584861208041bff99c55821bd61fc0c3024c000881248c120506101804e6a889052eb4a0aab2885a085e263810093c2030130b043ca53a89882a8910d519b5453d603cb131cd1d01acf424643843506b3d4c040b482920848aa860a01118442092720319c144d5404874819206081552649b4093b8c5ff8f018d598b301d5248889803c33a7030c886c5b4ed268c428e418fe9a5534e15e93a7ac67584a8740ca5a924e012483020c1552114028c0a225534eb3e93a7ac0735d2301fb0e2da82934503ea2584504038c98906d61a8cd22b5a025d31417aa0a93882b6a837f89ff0428aa005ff0d628918d8a0aa70f41dc51c1407706abee502345a82274610e411f91813e2086145338e811260460363b66863fc8ff820c3002fbd42d53c775198309340f34079c2b2596aa9e3bac6a80f2abd56417073a50f81340105201483fe45202250890428491aa048108889d09b6455bb210821150bc5b33743494722e31c0651209f779ef79c1407528100f003600b812031680560078002ea4314209e7250218453662c476503fe460822488902445a1060e269054f21bc2949c54fd0221c0e8608d6cd01e4da8ce8145e83a45387ba9580f6e43a8e82dc6909ab051f7fff43bdedf4b40cac0d5aa4298b01deca95a5508c07ec38b6ac35605c605c3da038bb7150bc5b33748731a439a41b1547c107baf28facec1209ef7a2d0ab7c086d0e599c7047422fced18a97a6acba9181798159fb53699b51710365740790a10468116007808a70d4b80943745b205a60566f251868c178c13a1b4269c590f344c0d09c319d98c704145ea8da7dde7dcf1b4c9900d980b9c07531e322348321e8fe0618001e0058209329bd28c5356aa518158c1fa454132212cb89e7fa8218464c4326745045b84b9ea38e7a09b710c9e2d651407706202260198026020b432d6f2c9a50ffe40696082440026ec0fa66840fd02b7c740e78cd8d6733ad24d10d5b50282c2dc518715d063a086e085e6fd01e5558114d101440a493e0918c540747ff2034a0c1044079a55164516a6d1ffea04a82242400bd53a30983a5f49131e8b994219086ca445e445650d01deca445e444e58d0572688e680e90d33d38b77484598141b94186af7c1c5029d473474062250201c740638493d0fe63889a3141c5138a7114499936901e41aa7dbc231427d0224c445706d5dd18ba380bfef16c5033dc40b6d349ad04ab8fefdba2f6f079a71066506efd050b8fbfdba2def0492086e085e6fd01e4336246c065c070d221d890311bf4246546430963154902492121841606fa08c06a605a73ff8bfe4c0800185ffcd7fcdca9eb09252083c9f195407520304b212c00f0113261674123f4c2aacec40956ab55048b0824200c10d811a0c3a0c1e909f912308c5a794ffe6019244202815026b076103c6c07564a36e6143352b01322fd8d193569205a106040148045790d3c54a9ba11b21cebd64027a5084b490820940114e441357e4f6846e84b8c48cdea03a)
  | 40=>(0x492746db448f42433ff73db03b64391936cd348132352fe92d9d2b55290d26c12476222b1fe01d941b48190016b8146c12200fd40d8c0b4108f606aa045e02120000,0x40529c123041c10304431070a1c2030a0c20207c151eaf4051f0ed0204414c6a872fc6a5480a9c423101c403104230843a10a043810a041aefc4d464d0621520cc52a650a74f4e3d02457aab062b061b8670520d41e8616865156cd60067c01d006c019002a9c2d0f1fc0d0f12520cd4a07054045e73d441807881a20588122219462f662d6c8c26d40c8cc432104c41210024408619a066018a06204288918a4221188422317464966486a0ce6d4212923208c123008c4c100e303880630188218c922e822f2ec055054a6a866a072fcf0d207c905e901f20d14d02462045609482460908207408c530440a2eadd2abc1dd6f340d473bd4b88cc2cc82cc42ffb4860c2120841c406104128495125009502501ff3284304e8031042265c171782c07173cd0244c683085581c4eb9a049c8c0be1aad589ba43b8a8ce538a0cc82a08d50b0dca3090db5605ffcce29d9ac6964a07f20d004b412c04301ff206498818036008808c91c246011c0460048b297b5f00d700d300e804c92c20b012c00b0de4ae2ca62c8e2dd2a8844c263018826201870e86caa40c0bbc9ba3e02c8001e006a01688611c1950208132044083512739131ca5e3a0489a72583a183c5f27d4089107318f3007bf15301219284481920448aa9121b9213af90314086109b08e9e2f14d480f4eb005fc43005bc919265007b805b9ff54062c82a208c822208091042a8f092420902181090b034c0c103440c10290a582860258086111091384460138046102303700cc017004c10131d207080d2030810193118846111804602aac0a3288244481100910830c6230884621089018889c223009c02310131d2070819206081c095c594c591c5ba554088c983220c1830211051b20648132044801c7ac095c594c5ba5508489c823201c803200911222160850121208488bf22218857b931fb5041ac90b040c90304085504d58495de72695021897024c017004c1402ab50950214028408ff290ba10bd8d4375242122648190264018091062061618482160849090998846209880621402ac84a210c8422110c0bc3490818146040924c412492120c482140c25c0960078017001cca406b405bc4a6b504886981a402980a40091109310a842910a0428df73bf7bbe7bbf085490721eba0c3d493e3502327528c4221011080caf1165c3d28339b504a06d019404d0114104894d052410d0424010e84abd3d04a3d394091ea904fc73004fd0d50643828c0a182840a01128d95eb226ba00bc134aa82316cbe8cf3503e209f209b208f40c8071079c6d10599ad4ae33017a017c3513748d50b43abf0343c3b4091fe430813c047010c1402ac44b010c44301101313202e80b200c814420e123840a1228411123812c049812404966930b920b830bc8f482b2b05a305ca3029487954300af80a7af540914032572954816205091c830f830d810fd3b520624608181302440940a2c849210c84121017ca291a211c4f4f34919096d892dc935bd41fc4310e03a00c600890b2221889dc7d19f409113a704b504ba0a392a043147050c047010c208951894421188442100232a3328377e10a916a41374117b623eea08c05c416101c406120a11158446015804620430ce031808e0218012282c29c942e9426cdd4062847210c047010c40c20ce031808e02182174c2462c42c86f9559acc0e8c0e4c0f125056a9993d112dc2e5d21844b460b4726591d04823a0e2a0f54cadd024410821dc219eef95ca8064c46211844601188a10d422508542050895d2a81a2c1a2818a60cff4c93155a0518c60803085b8859d9327606b78c07ec393f95aa37fa14278252013020048814942950244291024042bb119320f3cabda08a53039b0199e73f60ffc2ff80c48c20308810c6b01a402b00a400a85f3a649805d005e0fe5151d051f188c0a80943c80d201c80520048a0517404d007400f000d74a0bca0ae32882a0596881dcee8ffb1aa81891854214185021404ef84d84d4e468a6a824512c44a012c04a00ff210c6a458010a40884806d01a40650184048b24d50cd10e5f966a84880dc035009c02509143c2c342c1c2dc2a0ae5151d051f18a44a82455404da114008a00fd51f7d094c54a4aa0d04817c816ef7aeea412995841bc413ce4a048c692d03a903d5b2c6a941d8c158c0d8d6da88609c223081c2030804ef84d84f0e46902a5db9245d244e5dae4a8244e0c303060c1030884588a602908a40289060a432908243090804882858064018348052084304e111840e101848e5087d085c087e1ba80c50c642180c60218824416a052812a042888515224488522048890909912244191024409711d059905d19356048a5590cd904c90cd61a9089a10484018906048225d026408d02240814cb845b0459845a0648aae3826ac268e6ea088528ad08af379c4a042da1c9940de1935ac74b0acb08c30adeda048b0091614484161048404efa7f84d4e468a6a0df41e8c168c20b23a864b0ac90ac30ad56a860507421d007c01d067fa64888bc889cb1a053a9151cecb1895ba08930857b930847cc6048da4ca4cca0e7c84fa44e9c18cc18de88dca9192e21aa218e21f460c15a28da20d99a66a88154a250890a240884cbae3826ac268e6ea085f3d23a903bad2c681d1c0b9c098c0bfc6048c13228ba283c112b7410cbbf13519341885484d3017b007c3506741d0a8a9a8a189b14d502a383a1838383a7d41a4803380ba80b98541bdebc9e419c41a9740c6911d0ba1d4d48d4091036407740373fec6a830d302f3027b5624283f52ac387a0ac3046a112591124419102442415187418711877c6a4174837403b123483830d481f481babe32a9226182f18277be436812245610f410f210fc06867a360e320e260e75ac024d0530149052010fe0988101a405801e0203466ce03ea00ea9acd0c1f0c1b041f3de87eae126a1266127d9929e35132513cb64828122544a0cea08e20cfb5900238278ca18274ba8116a0177d06bd237ea250d63096305635b6902e607f607b8a22aa821d45474147822912901655134513cb648285726a0e680e2a0fb9812249341b241b141b3de815d69fe1453afe21a91d61b0719078be032998a0065c074c079ca8203474ce03ec00f9d8025538a5522793956800e1419629a7121608004a23d0957a7a71e812224435466d51484528cd7939a3a0359e9289a759f4c11003c1b29447baf51d3764478a23dd7a8e9bb57b251c8317c321e8cf54f711d54d3b95f0c15cc14ec3aeaa041)
  | 41=>(0x4a5947de456542f140803e0e3b93394736fb34b03264301c2dd12b85293d26f124a6225a200f1dc31b7c193016e5149d1255100a0dbe0b76092b06e30497024b0000,0x1566325f321fbaa78b56e65db2d093b092b012f839976cb424ec246e5da2e50da10b78eab260f6858c8970e5f8930c870e164225c397e24c321c38510889cc894c88ccf3a102212e3936126310e3813a23c113e1136112f57d10e9c899c0998899489c7c0167481c20648152009650d918d118591ca55f4058a60a902860a1022194df0616c5f077f4e5f4064f803a806a01a0012a9c543910abb99155409d3c8ab0d85d190c859f625747345e065c0658071036406f404f402f7e288ef194999418949a7b50eab12a8ba089b9d6e624d426662646066770d4c21dc50e650a679d858b112153a1438153c3b409b15e388b308b75e40c1120e46d746d3428307688af2613a4138613a5d45a28e03ce01cc03f4ca985d9842bdc98423e63205748370836483608399e8e10d83e4b55b2cf44f49388d288c388ecca04db45023782358233c41442e9314d114c314d73a9c3301db019d7d3f6db4a2264312e31271d5d99b4ebc98f1d018e12cf4c75303d301d103d101e20bc86c682c606c6b6d4899a41da40e38a949081367b4701e601f47419d24572e20ee00ec20ec00f44a5a1652161a16fb52423aca60ea40e860eec501504236a84a20280908006d2564729c52464150014de2c872c079a232c020dc42c726402d778502760303908e022908a022f75764820e08e7105246430b77c410b665504db2b4802e624733d02ac5802e694a8da3d5014b882c203880c2002b444743a0792d735490841c906201c806202441224b11284491120450448e623180c60218208455ce51ce38cae504eb8a9ac6a16472954310b08a42230884224d29a268a261a26ead3fe544820c48152044054a4d864d0781d1350244308564c218164dd5a0511822bf3ea41a8da059484a9e2ac48b00ec030b032c0890324080951182b9823cfd6d60824d24cd20e59887a986844d40bd40acfda461901bd01ad35adca048b02111140440a60218a24116c411012904a08608c193060c0930208310c2a30a0c0a30208261b406500b4025004f493a0d1a0ed1a26a8890193044c093004c4578d22cc22dda9efa04885d10b990b19e74a69820196065009602504d79854d850dcc8d4a861047811604381060b24945c845c145c0aa131abc85f5751e36364058b05d388305e9fa4db94a803ae498032e04889fd85309b08f1a0540a9f1091cd1b01bb94973180f9807e37039412a6305730479fadad90801ca070818a0609902093224481320449890019606481860609821091a244811a044809180c038a0c2818a0428fff418562020708180bdd0a8de5b028dbab4fff40654182980a40190212924a4109242401bc9093405b005bc140aac0a23150c14304011e948b908bcbb01540910c87458645cf11b9540a0d843210984221128104d812604581060aaf03b58375aad023512119486420948242110a18c462108c422110c20c942250494025010be1b4f3e82301a3c09108289a426101a40611061124a482824a08280803083bcfd59307b504186c81a202c80a208ff160ba71060bd3f4085b5281a6b5b95dd4103e2a338b622339ac120d5962505c184c1c09134603370317b623ee905e03370317b623ee9cf6d1a019b015b92682b5109f108fc6e072834d1a0f120f77a986b3d2707230707074fa821dc588e508f965e9a2813488d02148850201221060b44291034409120851d085420d08142037955e3efb1661efb8134a396aee0517cfe92a6304fa0a104f3928141e282f86a906bb695a20ea264322537369249890483006180860123f01980007801a806822746b4e6b462c4c55045f8d39cd38e52c550924b0cca0cc30cf2b490819906601910640048d88c9c889ec7b63450828d0a302850a1022fc2d5e211f4bd86d02444486851a102850a10421411a846801a806840b02d209480d2014807da78269c438274fd4052943210c143010c404a5a412901a40290404a30d0c3010d0430075240ee40df83c6fd0244d1ae3826de2a80aa04318915df08ceb06a05d48d12e82ac1983a08251acb9ac9ef58aa091b1127a8311078c6888415605180560118880c9a426101a40610848868c1a1028c0a10048831022b088c02b008c820ca6428902640890820c364099016401900fb4e84e2d8684e50a80c8d443410c44301080a4f022c087020c08808c9c426101c406100b654b844dc445cfba04883516739653a43047410c86558651df94dd41109447cd104479eb41a695079107bbd4c3524086c819204c811201bea248f9f6208fc8c1be85a98589d3d5c9511208b222488322048091cc83b98379de5023486f05c3c6701c3be350489898606089820610189c885220c88122101896884a206880a21018911c443011c04309011d09c5b0d09ca1487716739653a430474091ba981b9813af92c14102e205fbaa204ff4d092207b206b205b1ac10fa360732078fe58d069a4592458a459b94124e8d22a9efb9ef9c82f01db81bbc37499417c9a418b310f05bdc09104218c7c9a08c73d6a12133088c213080c2023d30c720c7c72a46a0a129488520948052105e23a321a3082c8e8ff098808d22248852039923a321a3082c8ea8093ff8ff73df8f77012204a7841a103840a1002d926c3264387a7368118212a22e442b55a912a24978e60497a1a9f80cc0001e005c0160154a93e183f24232a9232185b184b18a80ea1746c8668862c87d18122b746c0e640f1fcb191021d071507aa656e831a4388e308ee75b58104a1297b1a8ea0f68105612ab97a72633ea1413218886121808603f5134b91a046034b8369c92036302e3c8281221544356425779c9a504198c16cc06ebcb3b404a42d109402d00944046e22308862210884190b0a242830a0428204c55165456e343ed21bc344e304f354975060084b1d5f8491d630244d21b0e190f19c7ad04126c164c1728c0a526bc7346c06684622558c8a52ca42ca12dbb58c894ac90ac84ad5b059088d2c8c2d4186321e55046289ee753850e84447c445c443ceb02469212e74f4126610e70c34e0ace02cc0affb206c20de209f6ac0e56ba704e700e304f115040e8b05cb01d448cb0492780e700f75d11507922a408d6085e0c540a720e700e320f11502450823c00d603500d2031a43842e875342c8724642b2796c0b275dd4a0205d013401d003c04309da24ae27c04af07f11281f7e601077a07f11281f7e600877c6028680980213100c402440d8217c216eefaafa049d8e81cf19b1854a07fa1823804601380080943c80e203480c2088918986060898206045f9881dd8812ad56a05f99508cea95ea1da5eb9610d410e78814a048)
  | 42=>(0x547c51d04f244c7849e4473b448f41e33f393c9239e93740349531ed2f412c9929f12749249f21f41f481c9e19f2175e14b312070f5f0cb30a08075c04e302710000,0x8ad19d599559095ab53da08f46b5c4b5ea3b00a1ba082d191599058c54bd356099d49d19159905cbd356099d49d18559845b934c60fc8250f02340870214080ea481dc81bceeaf48dfa9b71cd994198cd9a796560549b714dd941984dde56d4a0944318b44d388344e9fa104a31b73197d288939d64379df88f9c8f1e7ca17a1629a8f9a0f9285dc43da9c5df89a4c9a0c8a4e7ca82b1ad59a559095ab487a4378e09e328609d3b811a054e7e19fa04a1e84620060404d18a29e89ae3a54a2aa43089881b4c1180b4eedae50190f790b7c6d4a701a09b562868ac688e5e965a0fe80b06d013402d003401142366b346b568b21f4609011e2dc9f0e2df44caa054955f9557c690f23f471b247c3e1e361f1fcb17da924e1ec71e4757e58c6145540f140c81dc819ed0a9af186f982f904daa76b2884abc46964616a0c31931a0420a670a479aac6c4c68378661f26a338f5a051ffc10a6a112842a1028426dc780e740f75d56c93d0289c255726d13d2f4e4d2c844aa72fc4a26f84e6525947ebe7cff17d354f7d442151eaf4ef4111e051f442115f2a4111f20c015f04127d7e79ff28d60c31502a61a3076306630577c51f5063a107e1076e4520d57d6b25c0e580e78c4c0f2e54723c16381746528c1c174039da12e74f4126610e77ffd1023a40e103240a900289c3a46384632462a477ff520425c095024c087002a7f048c05c4170058413103ffcc020e903840c902a43ffc90212e04a812604387ff5420aa122842a1028469265c0e360c360a367bd7f0494080f203880720187fc44a0a4629102460910044c8c3dcc1de36a521ed02a7f90460e2438806241881c0e672375a071a06182941c0931e0ba3294618a6acfca3f24c4080d201406207fd10a02d40a500d40250ab1197208da089d1304749a333311f190f1c6d1ad40ac11a1181b9dd59323b40a9f203456055014605101245ca526a427711293592822dc2dce2cceafcb188287fe0892548852054805217f03c3039d6926886ada81fe0620474119043401d3f82c400ea03a00ca01a8044a010ce30ca30c637b68152c94d92693261322939adf81260201e806a01680481fd0293402b00a4020f715027b0b4a0b3b0b99ed6c277c4c2e4c26442f35b6c7ff14810c643080c6030813c877007be6b005bd0d4172c630ca98c29d7f10d40a9ff850823908c403900c4419a7f8516c514ec19f2a7f88a4144c512044c112011e9da995a9cd4650e9ca07f80c544c413044c01300b948f92a1d0a1d5ea1da3ff850980d403480d0034dd55b4d130c5b4d64b3ba054ffd21107881c203880c203519c843d8435842dbcd5ff120c17805a013804a01aab81fb80fa809c350675fe15200b602d00a6029008dd0b71b419a41d3510f57e646174613f2830bd7341f904c24c883204c803200a9aaa5fff389e50893921412a911517250b8709b375fff411212a848812a04881d099d02a7e3100a7c8943ff0c090d442500d4025015561e2fbae162fdc9f543fd0312b108c40b100c403f9421329478e2214726c0a947f707f70be982380b3ec188ebc9090319821dde5409e90745dc51c14f144d49a55432a89a2898433ab5ff12143282ca012824a01b082d2295a2858295b855ff14480ac22b008c22301ffd4842988a42098824200a9ff0310d0a142830a0429ba837b83798253cef5494c69525068b860bcbb4d941ff0218d2824a052804a03fd0522226889022608901f901609a426801a406803ff0c120e281880e20188c690da18ca189b48d5bb40a93f222e10b710b38eaecc82d19114618b11acb45741ff061007a01c806a0188bd5205da059bc94435cb47fd0622a448910a440911b0901148d908d848dd8540ff006c098f802e00b0015d54410a2a282822a08280a938a6c1a2c1d596255bf4ffd052183260c083220c1156621b6213221b9a89f41ae841f841db9148355f552a22198939891d8f0b1426154e150f150b110feec28938a78076807380732c907036f836d99d60d4f340a9ffc1481898622109842207ea55870f4158608d78d04a29d4582e9c4182f4fd5ffc24212e049810e04187fe44286941a102940a1047a33ae230e13aee3cf8d450848ec486c446e3eb3b0b96901c626c622ef88fb02a43984d84f3c4d3d02a61a60195c0d580c8eaa69dca2aa8228c45311084521104ef9911d910f2c966818a1f041fc41ec41ce7e886a0ff81484a912840a902849a7208396459605baf3767ff888409e025808e0218054fffa084156054811604481216642b602b442b8a2a207f806522640982260098fc0990102b40a9023408892590fd90bdf8890ccd5a3fe860823c08d022c089042daf5901dd00def48dfa3f084c0c0b302440b1024054ff82fe02fa0267004c013611fe14971487049778ea14c6a0e620e4a0e4d8aebff240c6a41a102a40a101ffe21201b406900b402904a2a517231523132337a84d2d26ec26e80671c44d84248819f71df31d810ec81521ccec1ecc1eec468177187fa0a2147050c047010c02c531473143136c8ab768118212e0957a7abbe71e87f20946581160258016003004a521e321c38da5768ff208c3940a501940250069225c348e308e248fb5815279056119b1193109becc7c80d0983240c183040c7e4130f81b60668092022790ee0aa757a02a78769ff02181780560138046180b851b81198518a36b64dab5449a64987504aed3e20b0341490514141050147ffc442e44291064409101ff44180d9034409902445d57cd57d578b2aee211d7e0588081aa06201a80627f0548025a096025209401f04340a0d283020d083007f4130a23208c223008c1fe42503228c88122848802a742a8a6a8873fc28a6f9535554226390f75d9351151fe41483a80e201a806201ff4244964251016405107fe512019606481860608485950ad508c50acea82b1ffc0c2a83220c283020c022cc17cf4c50de19cf3d02a62384a389760c1896e5d0203cc11ec10e811e810f078a40be40b69ad7756f57e0588081aa06801e006a05f265870f4258608d78d07f4094c4a212844a01283fc48908cba32a803a00a7ffcc040ac829208c821202a5b20d6609660566f2572d2274a88ea88626ce74f9544a42d642c726402d7785078af7bef77ef2524d10d6d371c13c6134611c71550fe4128594125019402506f7af2ba069a063a0652d03fc0947c01b005c0130002a4cea60868ac62aefca02aad441dc41bc419ec98ffa05f7aab881dceeaf491da09bb1e51c079c03d1d1960b05a88d288e53afca52af80b20107141c103140c0d0580fd80bd80adad8a1a05fc9c03dc01d403d401e054ff0a44100f40350074014005249f048c516c62a03a0013ce048bb21802bee9a007102c661c641e3380ca009a55252b11c939051d6005588ed83cb1da89b3ea009148e85c1ea6a3f9dca0091d511103d9e757d3f6054a231117911381179cf413cdd44b1d5f8491d63131a528530953c53801c283cc05ec056805f14515c89b08abd7f6455bb42d3c6836483628367bd4f2f9318b310b118beeca96b38efddd224417e702750b8b03cb01c303deca4cea608d2902344729512c2341b241b141b3de9b2dc70457e7d4a945548843c8a29e89a68a66a3e183f983d90278d53b4a78d55cd45f7ae75b9a5117e10af726108f98c09bf0c1fcc1bfd31f467d4e18cb6cc36d4186bd9a792362a4b71a0a4bd6c9848d8a49e38a32ac7a384164bae4ba65556fd4178c5dcc59cf3a527593086312a9cbf3e12cd440e8b05c905c305e47a04d)
  | 43=>(0x592a561f531350084d4d4a9147ce450442323f613ca539d336f8342e316b2ea82bde29142640237d20b21dda1b0e18441578129f0ffb0d530aa707fc055402ab0000,0x2ac580a66958ed44c455638d7fd031232a8ca23080ca03084f22543544936491609366e54c21b477c6c8664864c86e6d0b947b76429c6294628c67550623af217c360e260f17c9f54a22544949a1692161a16fb5041b8954c91cdf09cc8f3b0b0307ff006c4282b08a420b082420ff018989442508941c000943fd00d425042990a402980a40230d40c80ee80ce80ae808f04a48d295188aac88ae8795b73217496269606ad416273a57fc0bf40c498622181860218612aaa68a0620bf5e53f44350304e6a889017d016ef7aeeadea04689df7ddefc074c06cde4a04fe9607d605d207d205d48ac3460fc60ec607ef890a9aba04b09607d605d207d205d48a002c01467911e4030192044800116e4e434c434a434843c20020313538c843110c040428060aa84a20117844601780464890c0b3028c093020140980511203228c8812284884448aa5a896a04028602198029e005c417005841600404662c18a02a808b022814090f501d407100d4031050228d423408b422c00f000ad284146e51b1420013804c61404220626188860618094088f803a50e903a10e805280a072818807201815014222d70a4825708480450450863c985043c90500289408a59c921219c82101183f81460007c01d006c01900ad118139c4e512100630184218261e5871418081920445090ac3ab068808924243089091bc44f10b040c010c2ac580a655165456e343ed5e00fa00c1b2e78b3a970a48441e005a816805881600c808d993264c080644091015f02818401c507040c503043018139c4e5120c481019028113fe0fef3fb4feb3fa4ad5c12dc10d812d412e82a50e888990ad908c90acd5a2430490d2410924243090442a943a9b81d8c1d0c0d8ef54efdcefbc02dc02bcdfa0588df1e8196818e81ab544342c023fe0dfd37f0df937e09e54a3fc742716c342728507ff30183118c4421188441fc962b9623942b9423a8b411099447ac472c45ac452e12051bfa6fe0ff82fe8bf80860923d48e50280854211016608311b046801f006c01a00924e09061a186041a106054278550c693e69372121e8865169d9289869dd1b241428091ed07a412803140c1014048e6c39a086018306082bd3f773ef71f771ef7046848840de835a098824204600b314112da48602da08600c2448221b085c2160078017140486ec1b904240f002c84884154047811c0458114104184e811a00f803a006850c020d883400f003600d0ffc6420624989042490903e0198001f006c017004c00ad29232db228b12db21a9e6851049a0a6028a0a222880821421ae44290ae429000a4105096b44a106b410c028408284b562c403560c400460b250a11295929192159ab4946604cbf7cb7fcaffd33a9270783cb955345f0383c902cc9382a9d5ea6aa549802a7b7d2e134e28b626130e13921cc950d950b8b4286f00a48e658b8332c331c312c311e14de2a1b8b6283b2833c188844fb7cf9ff2f80a3c08be21d3edf3bdf1c4319431368b34f04ce04cd04d388704e05aa04870003a40e103240a9043683a4c384c324c2a4e0849262413288c82228888206fad846c846984688476d8a0313334848333084812109060ac722182c7090408634160eb40eb20eb9d600eb8b0401af06b8128021c08601622127625c083624c0806044290c51314055011444500a1406ab12ac488088c0231a041248413904c41290482608478d1e24605180018840c2f8636189021a10484164a8d20cc708c704c7a46980c1fc07b01bc0620074002bd042a0404ac12a042c10a0b00432c08b012c00f002c09155c3d583d101c4c2dab20855ca932a40887080c2070102318886211880610a0a2107591d244480c44301203c41ee41e641af504745288409ec279094002b00a405788608e721180e702840460920427e09e821c08600622aeaeae8f8286755ea3cb1941614a526342631263c82880953d84c403d80c400c8048391e0d1a0d160d120c48a8104d113400f003440d008610253094805a014c052016204658e5239482043100c41248c820ca13204c213004228415ac52b112840a048424840d6c359084c2110520221117a85ca11a04480608260866959254611104208420833c00d503500d1034008e6c48b82cb80cb02cb00e058de48a8ecacccadc68626f508c094e9532542850200c1062103598d6230081e0059020611e58696161048408482edcce8ec68ec40704522508191e985a6121032204880490203c00dc03600d402f01ffca05172054807201480059a2087241c8062418846202edcce8ec68ec4078c460540f8aadca2dc8a4ce893ba404a8ed22b482403240891816332f2323132f072b8690a10d7235489101188442290103d00b401f007400d0af1208fa08bdb1008fd0740af2321e4316430e4328ac4288219b3860c133840c0308090191d046c01d006c00f008185c9662598101218086190a52a017b016b015bad2889050b440d00b400f00340828435e0c78212053010c21944ab448b0cab04ab372816280c41c906241490420e000883192264091224408490010ca6863606348634063a2092058766109076410803c02304606d411424501120280820d11c44501540470114261f6ac52985a8858985f7606ff13fc8c1143340c0403016a114223380f300f180f0728422a55ea54e81568146b1862e9c22d822d422d022dc84299b01da01d301d201e489031a7249c903029082420a20552e54a91081098422120e079f071f059348298688c05c8e723180a60204840162411249082e20b082620904ba8899419d418c419de8aae5d54dc54d150d050c63a2221065819405501160450240642e10b003c00b802c02884188843310c8423108830038304b22248832204882182707581d50510142024058c3560fd409d20fd009ccaa20234471114055011c0450209179a1e2871a1a4010a0208360b102c20b003c00b04b899c3d481dd88942dc2a4e6ac80f4d805ae75803ae4a9841dc41bc419cffadca2091699984249990420890058d9d0e10d618d418d21acf4082b3889b881aa81a889f17c01ae903a007801a40680037bd7dccb068b064b06bb5081b2037a02fa02da6b5dd40069229c28ae282f3f41ed00ea52883118c42310012100227fe18426c23a78bc53502d4569d54ebf88680a9ce7a1f1058380ce01280ca0106d2d90cd30cc30c538c28d46721966192611667650a54b05d388c98905d61a134960ba71193120bac355a21c216c3a6a1643772bffc24270a1c2030a0c20029d408ae3c8e3c6319cf8d6aab022c551c541dceb730aec282b112c409112440172fb5d9858ae51a5e9ab2b14384344e344756cb3d43188ddc89dc84cdfb12d05598cd5ccd1cd4ac6963656858fc58bdaa086f24502a44a72d672c62c43096f2d04328e1ece1ce4f90af4550e8f68b18ca18c918e530894f1acd1aca12c6a75526dd8640376036710d72d249cfbc3d06dcc3506b3d04f242c28b760c28360153164fbc3d06dcc3506b3d02a48d8eb83c88e8c8e0c42a0fd44d4e4681180d4ed9a0c965a896dcee816df1aa894f68cd68ca48c58887a8af1ac798c7b030c85f768e5387d287dd88306ccaa0894848e8ccc0ac51a50a62c9f79b985e0ea684e0e0548011ccbc710ccbf640ca4008ae5e3882e5c0cadaade4f6822bc223e41802be824d06cd04cc98906d61a11cb30fa20d930fb84f7a7028e7f8455ebfa7e886a0a972480d9c0d8f31af0a15299b398b39113ec46da054ffc0a4254894205481420ff406846511840650184207c545e544ecd505486d6aa607e606e603f61c0f505b264c41e750441667450492587f27c187e655245492186e185f20c085e6fd40a7bbe7bb67040b0f6fd02a48d8a19e329ef8219d3ba04d39df8a23dd7a68a66aa944b8c4b0c1180b8ef1a8f46e5c684c2e5e509f1a12a2307f307b204f1aa76bd305d785d5eb64c8069e4e5896de7d816dde3af9a8ad1bc59b459285dc53da054)
  | 44=>(0x6607626d5f045b98583054c951624e014ad647ab447f41543e293afd37d134a7317b2e502b2527f924cd21a11e751b4918411535122b0f200c19091f061303070000,0x7805a00dedb6b605d013401d003c1ff94420e603190c60298086421800ffc12299122548910644095024448061f006e01b005e017004e0130043a38a632a630a73fc28a75fc435490403e00da03600ba02e009a026027c48aae8a2e8a0e88ae882e880f00f10343fbeeefb7bebef9fbe0ef00e5aaa5a252d673183b1039183b86044396083d0c2f0c2d0c1d0ed9aae67f8515c514c455ebfa7e886aa34d28aa2f1d9d788aac8a2db0a9151b8d955795178c421a5493ba0ea481ec81ad918741c6c1c641e05828fbfcfbbc7bfc7bbf1b81ca41a83c8a38e8988b8f27a368d6a06c846fc82a3e0a9de822be41808be0c9506f18f1b479a47ba6788dca18c61a171a13ab61817b1ac029218c60b170b138bec02976031792c63051b8519cd5601391011bdb686d0b428dc28ce6ab009c8808de4758eefce7fca2dc4c2c628452e04b28fcfcf5fcb45c62a5e841ae06c9a4fcfceefcc9890cc82cc6c3e0b14f9fcedfcd10cc50c4d828fe40d8c1acc18e828c0ac81ac41ae0d74a19ca18ca11e328819c219e092430dc30cc309c305dc8810de0916c48df7cd40cbf7cb40c0b7e6c08c377c375c337c335f08acbaff80642e209881e205880e2018806ca290e74c9201fa01da00fa00dc1e290dd90cd909d908d809dd8540bf01d901a9500ddde700cdda940bb73789a50ba5099789bc33375fd019049a126019a066009a0260102e6d7760774d2740272d53c2c156232e34a54622ab222ba1e56c0e496233a07ba03aa07aa03ce140d95553bea67a3678345030f210a81d0a25572547cb221572147b42821939a36232e232e032c23262395e26d7f6d6f2d7f2d3fc32017398b26067602f60274077403769ab7dab20ec3b8a0dc3c4a0cc3af6816220f2c76a2622abc9ea1e35a95fe5c0f5c0b540f540b140f00a81b2cd76036e03660339a36032e03ad3c683e681e6816283e281e01504b89283d083c683c483ddea61a080f4eb006f805fc43005b804fc01ffe818b84012c84a210c8422003f81620007e01b806c00b802c009061a22638d82248890220304014842d26a482526848040e10180d7ffea40a82247111c04611180100229a7292728a78ca9524ee923223a1d831d036e61983b9aac084bd92f2421908209c02301fff7fef0281c0c5030c0c1031216159308614d3966145338e9412283f282f86a083f906bb6a44140690182e80b80268098001932142b2610c29a72cc28a671d6060322078e16384880c1810650254051ff05fe97f85fc97f05f2274626c6264610406c770d620424a890a04e812a046810a4848da43490d20169052414805030be02d80ae029802e0098048a4743a0e3a06360e320f54d0324a0407a01d8072016803e00e82184f145b2e5a2f4a4092f23d2aacfbc3b063a06dcc33077352aacfbcdcc2f07534270626070d805d5906d1e25069182d189580403e00ea03a00da032806a440a07c01d407401b406500d44860c67309c9242090443100c0327f02340e40003e00e803600c82aaa0a2a881550514115041408a0556a452056a109842205201b49d799c098d79fc41180b8ed211b74e8bfdcbf9c9fdc9f9e4e188f6c8eeea0882ce5b9e4a44c8a75ca6dea0882ce659e4ac28065f197444910242160850064f006c0004b812c00f002e00b1829d119c519c118794a70d11d60107121c0861214483120381601070a1c2060a142830a01c1601062a18a0622182842a054160087841c10684161038400e03500e21762166e4c21371f4c5480891c2460914243081c03800c9441084218e063018a061810e032143156314631163056e4cc54208d243480d0430905240921420887421c086421508341c014088e843810c842a10684054027a4323632177c422361237c540508421e207081a205880e214048e243810c24289062407000c940303e00e883a00d8832206894018f083820d082c2070801c1401887821c086821608381c0130093144c41304485031402a0877170396039e31303cb962d520487c01b105c4170058413107ffd2023130c483110c0c21307ffd0123130c483110c0c21300c9e0158000b602b80ac00f002e0fff30083c40e103440b101c40fff240861c1860614183021c0fff20484ac12a04a4123042c5088b4dad2684521043088422424490295aa52a91a0428040a4520ab5aa96a1128040a482902bec69c44c23c622c621c6f450325102b912a44a110e442910844503104c32cccb2220c88210c00ff91222862a18087021888600b94bffc1289c1c941c8c1c9b5028861a1841618584061818441abd5685163d563846eed3cd50181f806e017805601380460425074b9c2034b8c2004381060327ff5ff9a4212164851212484055430502a28a880aa028a0a208c04f7e301877e10183f80de0c0600e303840a702940a3028455534102a808aa22a08a2228088a059616481960648116044898059ec65b106441109882420780360002b80ac00f002e00b0064924609025b894e20b080c050940929d286089d221608500609604256c959240c90101e0058114088bc22e08a820f083820a1018c520837a0da807201803089246090492106c41a104c4121310339ac66a212804918844210a10c6a318886211a846201880c92812452904a05280491284481218159c52712184060584121111209b4265093424508942051481290a842892a242812a0428fc0720002a809e026808e022940c0f843c10e8438106841810ffe9ffb50809582460858206114820cc831121248400cc03100c920c3704d41270494107041411084b964c59204c8111920448108489e426901e406900e4029109135aad62b180c20042a10282395a0b520b1a1ba32121b6ad4052e0898a260838206281821018bd94b242c104410c9030407ff9fe760802c609180c601180c930132bac2ea03880c128242092063542950a44255085421109e491d3730d418cc18bc189c1d21426a0928110a44086a012808731ae7980792e78675335ed4fffafff028a11c843011c0431601063218a862210c842a108837955e62eb626b40e3406318c0c90253a688d8234089822406021601053214883320c8813204891026a6f4a6f762286b168435cfff500d0853520c48152044809f148b0aa38a2b8a29b9d3e55005c412cab32a4c0a30200a11212152450d142444910344090dff5ad2037a02fa027bff2f540c9868c1f8c1d8c178c15a151fb518080f803700d802f00b80270780560002b80ac00f802e00b08a109b09b1c8d08b988b194d4105a3b626eb26cb222b18e7741308952a91259925190599ad40d821a7c5a795a785a2818fb4013763ca380f3807a3a328a940c9cc85d11d0d91e4b0591ce95aaa5a2b4999199819191c6b41e4bef0f418bc1d355c544d50be31e764b6443364b59a6ad34aa8a730b5625103265f18d12ac1433a3b323b8b69a99f43e40587c01b026c00b022c000ceb57511d0b83d4d47f3b940c1aaa156c0c32a273c6222770c279c0a85056385238463ab941aebc11b811b411ac119c11c122e30bf303f56c7507b2b54214c54de545e65168135b8948c106f0ff0f418e41dc557b5288a5503183398318833bd14104e387ba0a187b392ca9c140c1fd04a0cd63318c0203500c41fd0310f1a246071a18081180fd48a8fdece02c7decfa6ed7be0efc01b0229b44610030409844a9db8907c906c903ee35f34dc0f460bc77b40b476fd04da47cacc458f0f4450f3e517297ffa94c29cc21c829f230305f00f900c0cbc08bc04bc9ba0d65303d302d203d103c303ed845b83a1e5c8321d5e81a1e1c56087708730867bbe7220210daa03a1e5c8321d5e81a1e37d2a338b6283322330a3362047a5c465c164c464c17805605138eb8ac8cac0ca48c8c8e060a2708d588d188c58895b9357283710b990b1b9910999e740b1910f190e190d190b1c6d408d11bf79bdfdb100a7808fcf843207061c086061418306009610e0d8e05df10a0d860dc081d060f860d860b8607d5f47c4130183860c182860608380c166830f830d830b8307810fc7f0193700d801e005c016007fc087009be00d802e009800811297daea06ca066a06f0d09e138afa8afa02ba00b8b95be85d3c7bbc3fa80994378109610a0f8a0d8a0b8a07e374229cf12ed12e802e71068b502f7039ec4bb649b64386aec7bd344868a2e826e822e0a2e7dd4398cf2ccb2c870d5da519ab5589155c84b101ca8af1db836958e99f01db01d901f38bc3042f8cf1cce1ddfa1ea7c8eb03480e36d634d6f2c06567d55269a05da01ca07d44a8e8cb03047a72af1c436ae24a643532d07f009bf80de025006a0128002175764f7c116f2a4e449dd02294c8aec88ec0aec08ea2d02154d276d076c226c0270152ab028b5549552044544051022cc4946bc338633078bc9e53fd00d4230661118426101840307012c6e5c6c5c4a4d6480ca1fe01937888621e005e201880fe0297f01ec05200b402900ff220c83103380c60238086007e019698126029803e00980ffe00b8c200a7028c087020cfe61187019c0450102a102847f81fa8461e017004e013004060)
  | 45=>(0x7c4d7841743570296c1d67fc63f05fe45bd857b053844f784b50472843003f073b15371c33212f2e2b66279e240220691cd21937159f12030e670acd0731039a0000,0x10433e10e843610c841e106841610484102313524c4915244483520c48152044944220f2838a0d283080f203880d203090891dc073019c063015c053011c04301084a16c85a212c84a016c05a012c04a10189d0c703190c6030d0c303090c203140c29c8a622948a4209c826209482421290152c54a150c542112c44a110c44201010313e08e822e08a821e086820e08282110c29c4a3121c483109c423101c40311120917444d107440d017404d007400f11410ab82a608b822602b80a600b80261012b690d842690984169058406901841409289aa22a81aa02889a222881a2029102baf0e3c32f0c3c225081418a04281420ab78ad62a78a96234089008382060101030983c60e181c606083c20e081c20613023232c8c3212c84123248c12124841011ab30a8c2930a0c0b3028c093020c110312b24a4923248490b24249032404905212b24a4923248482b20a482320849260303ac0e302ac0a203880aa0281111202a7d49f426d49b421c08300614184114202e60b902a60a90266099022608901011421a92684989260492924849092404922413464d093064c083460d083060c090433ad2e34b0826b498d24208a50214121133aac6aa10a4ea92a046a90a00429402aef0b9c2c709040ae029808e021811091bc06b019c06300bc02b009c02301031192a642912a442892a242812a0429029215a852a11a842815a052811a0428101230171e547940c1c7851e1030312044820462aa4a8922a48890aa428902a408904118aa92a248a922242a90a240a90224081145b216c059216401b206c0192064014112b82aa0a982a208b822a08982220820943988c6229888621988462098806204214f2ab4aad082caa92aa420222808a60087a1c6a1c5a1d5f83a1d5e81a1e1da0838431ac169052c14904ac129042c1090490142f80b602b80a60278096023808609409a5c6875a1c604024d093020d08309061bc34f0d1412f0ca820f0c2820504803559254491924448592144819204488310e233884c233084a23288482320848c204b3128c493120c0b3028c093020c8a1193164458316044931244483120440808245a4a690924a4908a4a290824a09088308c3930e0c3130c043910e043110c080c95c453111c443105c413101c40310834caacca8cc8acc88c4aae4da5e965a8424c963250896225049612500960250a0186b11a8463118842b10a842310884a0297715d453101dc475111844410c4080647861e087061c083860e083060c0808082197694da53081da44610da430801845ffe403820e0317ff1fbe7ef018a0620a02907541d103540d038001d407400d490492e44b112a44a102e40b102a40a1098109bb26e499b266483820601830604824570a5c0930a4c0870a1c0830a0c08883097225c096225801f005c81700588884954954254495024549142444910240808829c917241c117040c913240c1130400a1417815a0558152047811a045811204088511eb472d0c107ac1cb04a810a0304b943b99a8d928d8a8d828c9a8c928c71a0823057114c447110c417104c407100c408484a4e2928a46290824e09282460908090313b34ec91b340483e00e843a006840815f787a0c6e0c6a0c5e0e9a84e0d3da084d7521dd219d01dd019c21dc219ef4adba088448ae229888e22180ae029808e0218c04e2ace0acc2acc0ac62ac60adc98cfa094098fc63d187c41108b822c083820c00a1206961a506861a10496125048612100812853514944351094135049403500940882595265099126408952250891224080824582e609902e409882e209802e009808480a5b0668193064818b062818306081890183690d243290c2416905241290424804db4865213484520b48252034805208144e0e3830a0e283060e183020e08309809951644585160449512444851204490293b14c1530146d51b1441510103c0a84016b052c12b042c06b012c02b003c8244e463908c4631086461908446110808080a45961618496121819606180960218081287151c4461518443150c44215084409408aa92a24a2928248a922248292024088515c255094c251085c215084c21108a092c1dac15ac0dac058c1d8c15df11f60850523a486903a406823a086803a007808909195464509542441950644095024484560bd603d40bd403c60bc603ed581ca08484284f112c447110c40f102c407100c488f105f905b90579053904fc731047e4608147a1c721c6a1f2683a1c321d5e8f5a08c09c4971054495104c4931044491104f34ea8ce88cca8cc88c6a8c688e4d965a0a1041ae06b012e04b00ae02b003c00b80824526a498922a488906a418902a408811cbd05b905ad05a9059d059905d19356084e0520dd00dcd60c960c560dc89768dfa815741d641d341d241c741c641ea9a65a9043e1c3c1c2e1e2f81e1c1c1c0e1d3eac74e0bce09cc0bcc09c60bc609ed5890a5829a07da03d207d203ca07e8eaafa29a09019b1168459116044b112844911204442ba569c07dc05d407d405cc07ec38b6a0849303db039b01db019903d9e757d3f6084aeafaaafe089937793678850227d5d432148bf68be689f689e68076806765d3ffc112b8a2e20b0a2c2038a0c283080b04d28aa2ca8adc688aac8a2c88ac637760dd9144286ea1aa222809a02221200d94a2bf1d8a23dd7882be878823d033ff48845d21708582154854214484d202074d7c1676165612d60676065602d703f7014cb6bcb69cb63cb61dba8322ebdadf4bc4cb84cb44d388ac4e2d8a44d0b0fe831073b1ccc53b140423a08c803a10ba2573255324737c221737323cec2c1529be39ba399e399a3cbf1a92bf2c6136a290b6e8959c9b094989198859996fa5d8ea0f60d4b0d0b0c4b094b054bbff489005b816c04b812c01b806c00b80fbfc8251e037809c037008e03300cc02176e6f176b1761132f172b17decb9636121661ab618b60ab608b21ab218b6c281132738f6107338f26c4f35421cdc7a24945c1e5c0e541e78c1c1f2e4ef58d91ca70ba703a50ba503870bcb9601636120e065f064f045f044f025f024f5eabfe2428625989462408962250892224007e924f0fcf0ece0fce0ed4490a285667d3fc45206a49a906248a922a4089222404aab4c4ab64aa64a972fc42b6e646a52692597258724979f6219721878e6c8c7fd0a1047a11e045a1160438106841814462a8f2a872a0f3c60a8f57a77ac6d5514502aa0a88aa20a28a8a0a08a8203a1555f515f411b155f73a115fdad8540fd92aa9301fb01bb017b013d4f1dd1635829d459d059c459c059545b8d3af37607f0149f807a01d807200e803600c80010423a173a132a178b61a171a1366e8009910b658b458965c4f0365cf13fd4008eb09b389a389938983ce708939d602edc52ae52a650ae50a642aee645550010c62557255324577c221577322aa81f672c6b6e696e636e616ec0c22669d8114e2c1751213a311a30c179b2082817f03e1039eac7e00dfcd600cfa468254420fe20ee20de20cf694209fb583592a0f220f1563116377a0563986bc520df20cf205f204f00df00cf5eaa0d2cab2ca324ab24a30ca304ab9de82a51fe0f22a2794e28a7a268ca20a81e355581c0a32c572c472857284751685ca69c5d0e550e78c1d0f2e4af58d8110e1dc31d8315c30dc3c4a382bda8110223a1b07c961707a9a13071303be80687c01b046c017045c013044c0007aa9aaaa80919d422015505141150062fd0bf80c9a9f6a6d0854204540002abbf802f1747556715729c4153181e30121d307441c3034c0d1030c0c108184d8a3620d0a342058a1428508086d0f0b8f038e0bdd70b0bc7f6e644a7a5672d6725650c64142a17ddb210338ccc7330c8a122044461108a8405af16b458806bc188009c02528305e0d6014e1d383480418606089089bd46b519446411844601029001cb7fd42d3d401ee017f10c016f72d410c53f94fc13f84fd00d0fc02c002ac4abc644bcd6a886a0877e4e251fc82cb99d028b826b824be7f48f5120897c24f090c21f083c207080c4a0203e00ec03700d402f00b4027120507e01e806e01a805e016804e068405e2938a4820592160819206080e5b49151fbd97bd9447dec3dedf6a8191619586121948606191860218230201f006d01b005d017004d01309028b602b80a600f803600b8026024090fc03700d802f00b80270098055034400afc23f087020c028c023138b765a721a3219765a04390f10a8129f9472114843e50c84121031001cbf01c8000fc03d00dc03600d4034036016524e52471c519563c3141c52f5428d628c760c285620d6a0235d4108b142c40b0428509140c500a8124e32696849784958487c830097d4030920194865019086121148252020dc69266906682661272ccf7da524216065811602501920618181f80394e250b650a6509727c40b610b60500c9e207081a205880e20070001e02793896299621a711429be10629c3ffc81251a1460512142841a04680fff204862c18a0624183042c08b0ffe4c20c533148c433108443110807fd046262298806a21a8062218810509abc4860abc2a708a4221021803951203b38c4a31086ce11284420a11048ba54c952c50a142450814120451081bd86e611882f60a5028401890a4316ac0b302845a902c40a01421ffd22117605d0166059014605100699b349a07d807d805ca07d44a33510203e00ec03a00dc03600cc03207f850c0c5431405d41740450000e03958047fe1dfa77e1bfa6fe19fa67e062b654c07ec05e807e805f0d576d03ff00d0a4a232884a09280ca012808f778d779df6f4591dce8491f6b58200f003540d403460d103420d014300d3a2c4891214e84280c48112408cbd8ad629888d62250062210884508d56ccd6cc56e5f8d48486f3b039450999cd854d814c99cdccb0b4bd0ffd244062e18a862810b842a10a110339d2e64b952864211061098024112a1b2864819086c219006c019121427888e223081e207080e2030850883c00d643580d443500d242d110521cb272c14202258894224889027fe8ffc04b028b3048c113040c100e54208f3435d0d34254091018904243cd7aab78ab580b3aab38ab1c63ed110b39cce32a808e02280407100c4484c5eb178c56a070814110a4421050b8ace29248c921208c821182003fd0c420ae82b202e02b80ac00b930433e4cb921e085820e08181204027917e12a757e122f1227120f58c0e508ad57a957a917a055c5155b2c690619e6679118421888600e1018401fe82197695d2560155a554950048891c1b616d81b412900a3044811208c2dccb4225083730d0814200c48a05c7870e1950644185060404280fe4995c945c915c905cceb3fa47a84855814d251c14605141440480601cbf02c4000ec03a00dc03600cc01f012aad312ab92a990abb99108bef6830563650d93064819106401843003ff84850ce42380ce032808e02288131623508d223408c423088c023240a0fc03d50bd425006941a406842aaaa08455515444510554151014250823c88b2224887221488322048072)
  | 46=>(0x8590813c7ce37888742f6fd36b79671f62c75e6b5a1055b7515f4d534940453441283d1c38f434d330c72cbb28af24a320971c8b187f145810300c240818040c0000,0xfe4130f01bc04e01b804d01b404c01b0044a2094296e2966292f2cc216e21671d5d9bff0851c4a612944a4128c4a212844a012846c9698955c951c945c941f0a8855c851e360861b7e1b3e126f2ec0b7e0b3e6e47dd4f242c21f621b62176213620f75e51f59da79142127b125b123b121b107baf28faced3c825095b8953894babf091b8913d8d2c6089ff00d30cac30a0ca83090ca43080ca0308288465c467646564476445642764256c8d08cd1eff9efb9edf9edb94d98a27b9d4e1421e5504628be28ae289ee74283e282f3853ff0233322cc0a3228c093224c083220c08aa4288e11b842c11b042a11a842811a0423f90322f20ac827208c80f202c807200c81ff424416a85a816885a012a84a812884a00455560513aa0e8832a0c881aa068812a048807e81492ac48b10ac40b02ac08b00ac00b0ffe30123388ca23188c203380ca03180c23fe81197305c813304c807301c803300c8007e0197f81de066017e0578118019804603f88c8105b4169059416005b016805901603fe02947491c243490c207481c203480c204a4849ec49cc496c494c41ec41cebc886a08aaa72f41aec1ab41a741a3418f41d355a347f4068925a494825a094125849402580947f911221968652192864019606501920640ff42243560d482560948156054805601483f10c8380ee02b806e00a80ea02a806a0080b95eb8517c515c513dceb1cad28413f6b09e128ada8a5a82da8258c508ad88a5c075ffc4840dc83700d483500cc83300c483100457ff030970c5c1150c541070c1c1050c14107e406856495904649190164859006481901ff04628c6a11a0c681188c621180c60118ffc094a98a862898a062298886209880627f111813984e413184c403980e403180c407f40643e20d882e209881e205880e201883ff090a1ac86920ac82901ac06900ac02903fc0269b224c88b220c81b204c80b200c80457c41607819e047019c045819604501940407f0189f807601b80660178056013804601f841a07921e4059216403920e4019206407f1130123c48e123448c023c08e023408c1fe45208b622d089622500b602d0096025002c53517351331173113251725132117dedff421432a8ca830a8c2812a84a810a84283ff090b514c452514845151444505140450115fd04618e462910e442908e422900e40290ff410cbb4ae92b00aad2aa4a8020b402903ff05096385861238486063818602380860ff41180b982e40a982a40998264089822407d0163982e20b182c20998262091824209fe44488aca2b08a4a2900ac82b00a4829009eff9efddf515d795d595979432b505c1c1f40347e01e807601c805e016805601480045790163feef7bbbeee7b97805601380460130dd4d34cd24cc34cc24c534e598434fb33fd0a115585521158452055815201580520f84320f04bc10b04ac107049c103048c107fd0890d583520c583120558152045811201f4064b60ac82960a4823608c8216084823f904a265499422548940654194025409400f402cf903a40b902a407901a403900a400457fd0c224969252486921049612504861211fe4520c9632508962250496125009602503f908c25c896221c886205c816201c806203f4068925a494825a09412584940258094034160ff60fb607f607b40b34033204f1acfc40d0ac92b208c923202c90b200c903207ff04196585921618582065819206181820ff4244a62a988862a188262898806281880457fe0910db034c0cb030c05b014c04b010c0aa828954555054455104545150444511042aa0a27d45f117545d11684181015045011ff8284d0e342890e242850e142810e04283fe06262358894235089223488902340893ff821972154853214484721148432104847fe12213644d113244c103640d103240c13f085806931a486911a402930a482910a4008af1034270c9c1260c981070c1c1060c18107e40d064b192844b112824b092804b01280fd0232f02b40ab02a40a702940a3028409ff44280f503c40b502c407501c403500c43f10a42c0eb02ac06b00a40e902a40690086ca855e854e815e814e055e054e015f74d1550450ea23888ca230886a218884a21089ffc2123590d243190c24159052411904240457901a2c86b01a886a01a486901a08680187f40941da074815a05480da034805a01481550513c0af022c0ab021c0a7020c0a3021fe45088b8a2e0898a2600b882e009882607ff1033b02cc0ab028c09b024c08b020c083c40b0e41b106a41a10664191062418106081d3c0bb40bac0ba40b9c0ba890c0bcd940050a0bc5af12b45ad12a0528101c085020455028bc0ae029c0a6023c08e021c0860244304a3928a4a19282423908a421908240c47ca9e2a74a9c2a6481820182840a58108a3a28c823a08c0a3828c023808c5024b642d10b242c103640d103240c104212b492d04b092c043490d043090c04401ae493904e0938046491904609180470042d28b422c28b0225289422428902040450843990e442990a44199064409902448a3c1e3c16381e3816341f464301e7d960087f81f607b81e604e813204a8122055534040aa82a30a8828b0a282830a084620e73398ce5328c8a222848a02110428601e2878816285880e28388062818814110bba2e68aba2a6890a20282b00a40a0493294c2512944243290c2412904240818c41cab72a9c2b70a90234088c88302084316135849213484861318482130848a20872c1c9070c1c1032c0c9030c0c1080a53864e092864a083860e082860a08c24074a1d0854a150834a0d0814a0508a2103780da03380ca027809a023808a090a19c7651d904631d84760100c3010c8c20cf533c4ce5338489122044641180080861087921e086921a0859216084921208521cb672c94b652c903440c0c8212088460ae42b80ac42b008e423808c423008304e323888c32308863218884321088a21057114c447110c417104c407100c4a1817955e517915e4118146006141840820dd7865e19384420c7030c087020c080a5b966e499146440b9624509100a080809e485847cc478c474f17845cc458ca6aa0613a24e811a246803a20e801e006889031ab362cd2b348890b340888910244a01563858614385060638186043810608460e833a08c833208a832a0888322088250b0b2c2490b242430b0c2410b0424a0315d25649470514143050403820608e0206f51ad463013d44b510c00c50214080c8101cb072418b06240cb032408b02240c0883d10e442d10a441d106440d102440c048ca93284c8932048a9228488922040c0286a51a144a512142a50a140a502140c0285d116444d112441d106440d10244088141f807a01d807201b806a01980620956844c5b1c5b0c5a1e9a8531c530d8aa08941c8372094835208c83320848204a008488c15cd57315c957214845200149052008bf117591719155e4f1075c6d50f1ad428415c2970854295081c2870814285082f5c3db63d36259713c1db61d374fcff50a2111724549072414817205480720148128101f807601b806601780560138046024030fc03d00dc03500bc02d009c025004184592960a492920a192860a092820a041c1063b20e882b20a881b206880b202884086956251885621181560518056011840867c21d085c215083c20d081c2050840862da0b4825a09480da034805a014840862ce0b1824e09180ce031804e011850283f00ec03700cc02f00ac027008c041441a686921a286820a682920a2828241222b30ac42a30a840b302c40a30284040700203f00f403700d402f00b402700944520e33b84e81198ce622184e60200464148aa92a248a922242a90a240a90224600c59896225189422498922241890224c10cdab362c5ab162842a102498106048484ec13904cc13104ac129048c121048484cd133048d123044d113040d103045102b30ac82930a4823308c82130848040441827889e0258896023888e02188860414268d1a3048d123028d0a3008d023040c25cf1738542073c1ce050808d02304068e24b812a24a812624981222488124062467119842710980670198027009840527c21d086c219083c20d082c2090840527621d087221c083620d083220c0840527621c8856214883620c88162048804040462ce0b1824e09180ce031804e0118404aca532148a522144a512140a5021440647829e0858296083828e081828608404a34d0d243450d0414d0524145050440464ea13884ca13080ea03880ca0308444246e11a844e112842e10a840e102841425a616884a612881a606880a6028840c26ca1b0864a19082ca0b0824a090804040c268b1a0c48b120c28b0a0c08b020c630073e1c7863e187850610182380860520233f0cec31f08d42310854211042844422cb0b242c30b0428b0a242830a0442423690d243290c241690524129042441425a316844a312841a306840a3028441126931a4449312442930a440930244500c3f00f403b00e402f00b402b00a400404c218c4aae4a8e4a2f85442ae428f75550242d48a5225488520d48252054805250223f00f403b00e403700d403300c4050127ff1fee7bf1eee5ff17ee5bf16ee4430ca3320cc23300c4a3120c423100c4a10869a186829a08606981860298086690053494d0524949043490d04249090460466e91ba44c09ba22281ba04c008a0404a0481ea07280ea03201e807200e80324424652994264299022528942242890244226711984631188427109842310884420607e01e806e01a805e016804e012841227231c8452314843230c841230484408a6c91a244c912242c90a240c9022468104fa93aa47a91aa43810a00c2810a5050983a606903a40618386061038406040550314000fc03700d802f00b802700980a0157225c096225809522540942250080da4608888fbfcfbecfbdcfb7cf3fd33ab1916c5964594c5baf12c5924590c5a06b2113a5932592a5922591a5a8310a58d608260fb7341cbb224086b510142b003c009051b0968253094824b09282430908240e0087b51ec47351cc4690184012504840848488c993260c193060899226081920600a21155b552d51b542d04a402851114040c0448d921447221c083220c080d9014408245d6a75a1d4a75211284420c42310008185f087821d087020f083820d0830200a4214d153410d143404d113400f0034408620c553150c45311085521508452110c05a23da21d223d221ca23e688223cf5a0848224e463908e063808a462908a06280881183b10e843910e041b106841910604a1101b306c419306440b302c4093024490902cb0b2828b0a2824b092820b0828889055915605491520159056014905208521cb652d90a432d8c1212d841202908460c473118c433108447111844311088308e1c3860e14384061c186061418400809108ab12ac0a912a402b10ac02910a408305c3870618386060c38306083820608261b666d91b266c9182260803440c108461ec66b192c64208e44291064409108c0987d61b507d41b503840a08450114b0402ef0b9c28603bc0e70218069018490242f20b882d20b080f203880d20308840c0fc03d00ec03900dc03500cc031008090c1bc66b199c663191824208a44211084a149552450954244495124409502449104b342c90a3428903340c90234089080a5b9066413904640b9026403900640c30083e20f083a20e081e207081a20609030a93284c893204c293084c093004c819089b224c81b204c09b024c01b004c9404a3c28e0a1c286023c08e021c0860080a04468e1a3060e183048e123040e1030a031763598d563518d22240885411104921096221ec86205ec16201ec062006490a13574c5d157445d0544050303040c818478c1e1068c1a1058c161048c12108310f0a3428b0a242870a142830a04288425cf4735148433d0cd421c08501210a0a13d54b550c10f543140b542140304080)
  | 47=>(0xa0ff9a5393b78d7d874481387b6c75b8705c6b0065b4606c5b81569551a94cc147f543393eb03a3435ad31232ca7282d23b31f3a1ac0164411ca0d5008d4045a0000,0x4a0407e01ea07681d2072819a062817a05a815a05280ea03680ca58041fe07da1ee87b81ec879a1de873a12a84a2122842a0d40310404a43a10683c18f023818d062c187061c08606141830603a007840163ff4a1077f9dfc77e9df676f97f65ef814e053014a051810e4218b79ace6a79a8e6a208de633989e62398882159046405900640ff92441fee7db9efe7bf1ede79f9dee73f86a21a8068218884a204931049fee7fa9fe67eb984c612184460317ee4130fee21307a21fc12903a94ea43a84e853a04e801a946a41a846851a04680002a06a7ff50902da0b4c2d2096825309480db03680d3034805a014c0520007aa77ee77de77ce779e775e76de01ee01de01be019e015effd01f4064ee0b982d3a34acc200f6a3cb8d6a34b8b02240846810b0059695f0d5d0d4f0d4d0d2d0dad8ee9fa2f862e862787234168701f404cf56bd58ed6b95ab56a0d88161f007409d006c099023408000fffe0486cd1a34689193460d18242cd0a34289093420d082400007c1160183e60f183660d103e40f103640d083620d003600d000015541446aa9aa262a98a24aa92a242a90a22a888a20a880a20694e277f677e79cc67f667e62cc37f637e62ff62fe627f627e740627e01e807601b806d59b366a019805e01380015803e00d93009efc7be1dfc77e1cfc73e0ff83bf0ef837f0df833f0cf80d089874787178713870786578617df90547c153bd0457c8341fc07d31301fae76b9d8e6030fae36b8d8e20307a2168858242187441c5070419505540d1031402aa0a3822e08b022a08387ff97ff1809dfe77d9dbe75f98c8630188861215fe43205360fff201c1127fb9e2077b9c206fb9a205fb96203fb8e20073818dffa4068608f7f3d7ce243810d7f3090b7f289077f189015b0de5747d547d245d045c8b8f27a368d68747c547c02a5da83a808dddc7731cdc73311d8472115845210d843210584120c04000a54b69cb61cb49cb41ca69ca61ca49e388361ea9a33a65a0029529b729a7299729872937292729178e209978ce976996800a54a6dca69ca4dca49ca2dca29ca0de32822de549c893ba0031d2c3f2c2f283f282f243f242fa9e86a0c2f906042fbb6801f8064fe03e80de03680be02e809e026807a016803a006800c6f5443fc43dc437c435c42fc42dc427e3a841fc41ded281ea00842528d4a2520d4824c323088832208828d0a2420d0824008c040fe03e80de03680ce03280be02e809e026808e022800880c1fc07d01ec07901cc071017c05d016c059014c0510008885cdc73319dc6371550534145047410d0337080c1340006821c2d8f5fcf5dcf57cf55c358978e5fce5dce57ce55e008245ff0b101fbf7ef9f9f7cfddbf4a852a04a0522142840098081fc07b01e407701cc071017c05b0164057014c05100c098080fc03d40f403b40e502f40b501d407401b406500d490303f00f443710d842f10bc02e10b802d10b042710984900c3f00f503740d902f40bc02e40b802d40b10274099088181f807641b90664179056413904640d902e4099016437fc5ff8424dfe1ff85fe81301a306881a1060c123028cc060fe03b8cee12f8cbe12908a4016845a016044a10684a0446e219884e211882ea0b8826a09880ea038806a01888425ef47ad1e7478d16b458d12a04880c54305045410500b8ff921436aedab36a6da3b62ed2bb4acd29b48ed0bb0043491b771b57197719571377135711771157322248b37281ea9dff9df79def9ddf9dbf9079c6d54110599e70d87cf022c03dfcf7b3ddcf6f3070c183050c0c2dfc81c0d8c5511141fbe7ed9f3e76f9a886a01a0862217be4a205362498824ff73fd4fe73ddcc923240c823048bf7224836500aa51c1b981b941f941b9dd0c1f8c1bd93041fb91635400280c1f807a11e805e117805c117005a1168058116000b5b004ffe37f8df62ffcbf72dfcb7727fc9f725fc977220507e01ea06e81b206a81a205e817204e813202c890303f00f443d00dc43700d843600d443500d043401fff5ffe40384142ea0b882ca0b080ea03880ca030890283f00f503d00dd03700d903600d503500d10340230223b08bc22b086c20b00fc03b00bc02b006c00b09120b832e04b032a0c9830e0c3810c0c283060c07c22503db4f6b3d2c82b202c7c01dac74b1d0002b003c0aa8245fed5fb51e53fb4e0a38207fc1fb460a18201e5280c1fc066017cc5f217c45f011801930648191064017d85f28641e2b682562b4824e2b282462b10882090ffc9091b486529948612914a2d2094a252084a052802154f076f0369ee69ea6906690266e966697fd28a80ea481dcf38aa8742c6c2c642c5e2c562c4e2c462e0348455ce62fff2ff72f7f2f7727ff27f7277f27778112e0b63ea33b8b37a3372b33ab2923a6a94689e120aaaa0a280f7f3decf3f39fcb7f151854214184460518aa0a280f7f3dbcf3f39fcb7f1548542144845205487fe8508fbf3eecfb73ebcf9f08f023808d022c08703fc8520fbf3e7cf3f36fcaa42a10a2422907bf0a900ad4f7fcf7dcf7bcf77cf6fc41ec41cc41aebca3ea2a88a20f7f3decf3f39fcb7f1518542141844605180844fbfcfbdcf9fcf3fcdbfc2a3d5e9de8223c0a3e0aa8288fdf3f78fdb3f3ca152850a1128147df08540a8827383db839b765b761b025b0218f598b59a76d1a1ff848449e127049a126029e0a7009e027009a0260fe09881a246880b642d80b242c80a642890a2000481558505e0a7821c0a7020e0a3820c0a30200f1034404559982d182c982c659c651e738259c251c14a17a7809a01df777bdde776dd07441b103437dc07c01d003c80d0fef3dbceef37bcbef1e087021a085820e0800914ff7cfb7cf77cef7cdf7c3c1e5caa9a2f81c1e0a8fffc03380c06c61b0864619084c6130844611090461ff03d18f443d08f412c010b842a109840e118129faa6221fa86209fa26201fa062007200c8fffbffb8060f823608b8226087821608382060904314824208b342c5093424503340c5013404500fc41907cf9f1e5cc97123cf8f1e20307321c481f6a890bc58b4589c5c4f4d903c5cf101c5cf341aea36ad312b992a992999239be110b9b991e741391091dfa77c981a6048dfa37c881a20487e017810819fba7be97ba5be8fba3be87ba1bec20a1550fe061818a0007e01e806e01a805e016804e0128fffc03560426269892606981222688922068811069fdf9fdb9fcf9f9f9edf8955c9b44f4bd39354028ffe3fe8fbe3eeca02546150850611181461014ac8e928a4824d4125020304a2120835009419101aae6ab182a60a0aae2ab082a20a02940a10139091383ae0cb5e4c080dde375881a20487c01710fffc063818130e4c293064c0920e48292064808fffc0634282f02b40ab02a40a702940a30284080ff420d0233e62f00ba62e00ae62b00aa62a0087fe4069418071c1c6070c1c2031c0c6030c0c211223966e49a966a49a2228089944641094424110133db2f4cbcb2f0ca192844a0928049c2050807fe406931032a2ca830a2c2812a24a810a24280139ff420d0313e10d842e109841e105840e1018401ff420d02317505d0165059007501d0065019007f99fe3418288ea22a886a20888e2228886220909832c4cb022c48b00c1a3060c0a30203c00b107ff97ff050b2a4c8922a488912a448902a40890fffafff202a7849c1268498107841c1068418100ff408cfc4bb12bc4ab12a0097104c407100c400f8e0f6d69ec09660f6569e351b371b334ec5f4139ffc01b10a2b82a60a3828608b82260838206087e411901a3a06e813206c812a06a812206881008dd09918e998e19869986188e9e2f0869d474143a1aa27172713261726132317231322179ac7e411878116043810604072818a03680ba02681a88752719a711a519a511871987118519ca54028938a3fbf3bbf380b1fbf1bbf3e83db81dbc0fc0267bb1bec5bb154053013ec4700a2c08b013172e054288e5c8e1c8a5c8a1c865c861e39b231a48032633a613a233a213863386138233c9146a20b472c670c652c650c632c630c612c6f3d0af136efb6dfa06da05d96ef96dfbc94934434790163deeefbbb6eae02b006fb9b6e3c00b800048c0d8eb23098ea23058e923018e840a08c000fe11f85320117e45d910401e807201a8062001ffd025584006f01b4067019402f009c025012dfffc028b252c14a2528143250c142250814d4432825ec25cc256e9e824ec24cc246ee4a240a27d49e526d49a523c08e022c08a00414230863cd8e362cd8a343450c142450812088230871d5c6570d5c254084c543110c14301028051f007781dc07681d807581d407481d0024846da5b4069a5a402da4b4029a4a4000a4210c3b4ced23244c902b4cad2224489009080908290f593d60e593960a4014645181064418210c7b0dec1730dcc162006431904443110490c11cf47391cb472904741190434108188261067399c6623188427389c6223088405088215b5a6c699426408b5a2c6894224082180fffa10453614d0516145013604d011604502212aa72a2728a78ca114b0aa79aa9524eea10a3b50cd42b508d41b504d40b500f0035008efe125026a89a8262898806a81a8062818800ffd21113a84e211a846203a80e201a806200ffd21113a84ca11a844a03a80ca01a804a01ff901a4c4046b11a444b112442b10a440b03fff8810cd233088d223084d213080d20309156380b3e83b383a382b3e3101b381a3c2f42aab88219a264898a260889a224888a220880ff921838a0a2818a0228051c146011c046012108c3d8ad222d8a9221d8a5220d8a24084881420ad5cb55295ca5525489502148850081403ffc4222d50b142950a142550914215081451095788dac8d2c8cac8c2c89ad41888ac6314408aa029b08ec23a08e423808ac22a08a414048ea83a80e883a00da81e006a81a8068803ffc80c7fd9fd67bd9df61c88702188852203ff4c106ff9bfc6fe9bde04b812c04a810e04850a0b87ae1cb83ae0c9010a1a2860a0a28203ffc88499626508962250196065009602505013804bffcfef3efcfaf0b442c10a4428110461e667881c667081666588146650800464026d323448c323048532144849210c841204129d4ddd49d148cd4dcd49ec39d215d4c542607659d8652514843658d8624084941210aaa608845591524519142445911244191020477f84980c1d3070c19306041d107041910606104522908a2aa8a702980a30288048a02283ffc422627188c427108c227088c027008c44190322f16bc4ad16b44a3028408c14304118431aec69a1ae869a10242b10a402b00a40aab08289f027809b026808f023808b022803fe44a0256895825489502168858214885008b5209fa09da097a095809f809d8097a69411d55150402ae0a9828e0a180ae029808e02183ffc884954a452854a052154845205480523f81860007e01d806e019805e015804e0119201b0d8c323058c12124843610c841610481f567d4d050b8baaaaa8ba0a880a0e022808fffd202a6a2928a2a282826a092822a08283ff924216b05a4163058412b04a412304840ffe4418ee03a80e6038806e01a8066018800477f890a1b416d013414d00b412d003410d003ffa4226d41a504d412502d40a500d4025007f8862063318c863118c0623188862118801ff224414cc53214c453010cc43210c44300ff0988195465419446500954254094425008425e7271c9a42610967251c924241084300fffa1414a550950a540944a510940a500942044acc649e6496609f414449ea0c409e35823bffe81245951614495121059416104941210ffca8410ec43310ac42300ec03300ac02302aaa8280f0c3c20e0c3820b0c2c20a0c282155494108ab22a48a322840ab02a40a302843ffe84114d8532149852210d84321098422208959d967249d92724180616184821608483fe250822d48b422c48b020d483420c4830218859cd63349cd23340846521848252084808e921087921e0859216083920e0819206078020138415e9a7869a9a68690924048e08282082915404d6d35a4d653584505140086821820251ff24300d3434c093424c083414d01341556144324cc91304cc11124c491104c41121126ba5a884ba52882ba4a880ba428801843ff2c080d983620d183420c983220c18166050e8770c760c730c720c570c560c530c87a08efe09281b506d019506500b502d0095025009109ab96ac5aa96a852202264891222488123087215c847205c806215884620588001c03ffa4246d21b086921a082d20b082920a081c0e43319fb197b11fb117a10da105d8f6c61ffe418461d185460d181061c185060c18107fc8910c9a3260c1a306049a126041a1060821557a55e155a556143250c14125040148023bff8ffaa12059616485861608196064818207f088c05c517105c117004c513104c113009221b146c119146410b142c109242450904055091418a9628582960850a9428502940843ff24242c4cb122c44b10244c912244491005549141a236885a036804a232884a0328043fe2428655d953615d853401d003254085007ff9028ae12b048e123042e10b040e1030408e9019979656593964658706141830604010920863864e092864a09186460909242190824808d3584d413484d003c00d603500d2034020c174f1d3870f1c386451910605181010a01ffe212153454914345090534149043410907fe8851ca872214a85220ca832204a8122088158d862e18b042e10b022e08b003c00b8220555e953a51e943a45891224189022106008efd580bd00be1a86b0c4b0c2b0c11af18dfa1ffa21253154c4521548413144c4121448407e0930081f207481b206481720548132044820d13c44d111c445015404f013404701140f80a60105b416504b412501b406500b402403e20d07419c0664198063418c06241880603ff8890cc3320c8c3220c4c3120c0c3020c0ffa20c3fecfeb3fa43fa0fa83e888a0c01023be20587815e0458156043814e0418146043ff84884d913444c913040d903440c903044aa9d4d8bed83ed0bed03efc458a69c4859fc831051b1468519146011b046811904607fe023627188c427108c227088c027008c098d0011553954395139e30553abd4d56367fe0912d28b4225289420d2834205281420fc8130eb032c0ab022c06b012c02b002c008a)
  | 48=>(0xe605e605e605e605e605e605e605e605e605e605e605e605e605e605e605ccbdaf199c9d8c097d0d6e135f3853bc49203f7436802e1426291e3e16530e97070b0000,0x1a0870b60d625e3a7f3a773a6f3a673a5f3a573a4f3a473a3f3a373a2f3a273a1f3a173a0f3a070d2252377f3777376f3767375f3757374f3747373f3737372f3727371f3717370f370736fb36f336eb36e336db36d336cb36c336bb36b336ab36a3369b3693368b3683367f3677366f3667365f3657364f3647363f3637362f3627361f3617360f3607337f3377336f3367335f3357334f3347333f3337332f3327331f3317330f3307327f3277326f3267325f3257324f3247323f3237322f3227321f3217320f32078000007fc098f63bd8af23bc8ae63b98ae23b88ad63b58ad23b48ac63b18ac23b08abe3af8aba3ae8ab63ad8ab23ac8aae3ab8aaa3aa8aa63a98aa23a88a9e3a78a9a3a68a963a58a923a48a8e3a38a8a3a28a863a18a823a08a7e39f8a7a39e8a7639d8a7239c8a6e39b8a6a39a8a663998a623988a5e3978a5a3968a563958a523948a4e3938a4a3928a463918a423908a3e38f8a3a38e8a3638d8a3238c8a2e38b8a2a38a8a263898a223888a1e3878a1a3868a163858a123848a0e3838a0a3828a063818a023808a00000000000000000000000000000000000000000000000000000000000000000000000000240a3fdcff63f74fdc3f64fd83f5cfd63f4cfd23edcfb63eccfb23e5cf963e4cf923bf4efc3be4ef83bdcef63bccef23b74edc3b64ed83b5ced63b4ced23adceb63acceb23a5ce963a4ce922f6cbda2e6cb9a2b6cada2a6ca9a1ff07f71fd87dd1f707d91f607d71f587d31f487b71ed87b31ec87971e587931e486fd1bf06f91be06f71bd86f31bc86dd1b706d91b606d71b586d31b486b71ad86b31ac86971a586931a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d2105b06912917ff97fb97f797f397ef97eb97e797e397df97db97d797d397cf97cb97c797c395ff95fb95f795f395ef95eb95e795e395df95db95d795d395cf95cb95c795c393ff93fb93f793f393ef93eb93e793e393df93db93d793d393cf93cb93c793c391ff91fb91f791f391ef91eb91e791e391df91db91d791d391cf91cb91c791c3cc9fa420b60d225236fb36eb36db36cb36bb36ab369b368b2ff72fe72fd72fc72fb72fa72f972f872eff2ef72eef2ee72edf2ed72ecf2ec72ebf2eb72eaf2ea72e9f2e972e8f2e8727f727e727d727c727b727a72797278726ff26f726ef26e726df26d726cf26c726bf26b726af26a7269f2697268f26878000014109ff07ef9fba7ed9fb27e79f9a7e59f927cf9f3a7cd9f327c79f1a7c59f127af9eba7ad9eb27a79e9a7a59e9278f9e3a78d9e327879e1a7859e1276f9dba76d9db27679d9a7659d9274f9d3a74d9d327479d1a7459d1272f9cba72d9cb27279c9a7259c9270f9c3a70d9c327079c1a7059c120000028093ddcf753dccf713d9cf653d8cf613cdcf353cccf313c9cf253c8cf2139dce7539cce71399ce65398ce6138dce3538cce31389ce25388ce212ddcb752dccb712d9cb652d8cb612cdcb352cccb312c9cb252c8cb212aa0a7729d4a7329c4a672994a632984a3728d4a3328c4a272894a232884000004212df1b7c2de1b782dd1b742dc1b702db1b6c2da1b682d91b642d81b602cf1b3c2ce1b382cd1b342cc1b302cb1b2c2ca1b282c91b242c81b2029f1a7c29e1a7829d1a7429c1a7029b1a6c29a1a682991a642981a6028f1a3c28e1a3828d1a3428c1a3028b1a2c28a1a282891a242881a202202000000000000000000000000000000000000007ff9804fde3f68fce3e78bfd2fdcbdf2f78bdd2f5cb7f2d7caff2b7c9ab26a49a3262c98a262498324ac90b22ac88b1f787da1f3879e195065019106140ff43f70f7c3de0f743d70dfc35f0bfc2df09501ab06a41a3062c18a062418304ac10b02ac08b00000000000000000000000000000000000000000000000000000000000000000000000000016009ff077f1df877d1df06ff1bf86fd1bf067f19f867d19f05ff97fa5fd97f25bf96fa5bd96f257f95fa57d95f253f94fa53d94f24ff93fa4fd93f24bf92fa4bd92f247f91fa47d91f243f90fa43d90f200000000000000000000000000000000000000000000000000000000000000000000000000000000000000b004ffe3ef8dfe37d8dee3798dbe36d8dae3698bff2fdcbef2f9cbbf2edcbaf2e9caff2bdcaef2b9cabf2adcaaf2a9c9ff27dc9ef279c9bf26dc9af269c8ff23dc8ef239c8bf22dc8af229c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004244ef63bc8ef03b58ed23b40cf633c8cf03358cd23340ad62b48ad023588d223407f01bd86f21bc06d61b486d017d85f217c04f613c84f013584d213402d60b482d003580d2034000887676009ffc6ff1bf46fb1be46f71bd46f31bc45ff97f65fb97e65f797d65f397c65ef97b65eb97a65e797965e397864ff93f64fb93e64f793d64f393c64ef93b64eb93a64e793964e39386000000d04385b1ebf9ebb9eb79eb39eaf9eab9ea79ea39e9f9e9b9e979e939e8f9e8b9e879e8386b12f1cbf9cbb9cb79cb39caf9cab9ca79ca39c9f9c9b9c979c939c8f9c8b9c879c83c000000004a21dc7eee7ece7dfe7df67dee7dbe79fe75fe73a6738672a672866fee6fce6eee6ece63a6638662a662863eee3ece33a6338632a632862fee2fce2eee2ece23a78bd5fc99d0000000000d210d948717ff97fb97f797f397ef97eb97e797e395ff95fb95f795f395ef95eb95e795e393ff93fb93f793f393ef93eb93e793e391ff91fb91f791f391ef91eb91e791e3c00000000000fff3009fbc7ed1f7c7dd1efc7bd162e58b162a5899624588960e581942e5098fbc3ed0f7c3dd0efc3bd09d0270099025408d018b862c18a86261890622183860610b8426000000000003ffc807090b4b6d2cb4a6d28b0b6c2cb0a6c28a4b692ca4a6928a0b682ca0a682894b652c94a652890b642c90a64288b482d00a4829004b612c84a612880b602c80a60288000000000000001ff4224a2920a45d697585d497505d297485d097405969658594965059296485909640229075a1d607521d4074a1d207421d0065a1960652194064a192064219000a4000000000000001fff402a5da972a59a962a4da932a49a922a1da872a19a862a0da832a09a8229a24688182460805da172859a16284da132849a12281da072819a06280da032809a022849dff840db3c6cd1b1c6c5193c64d191c645133c4cd131c4c5113c44d111c4450b3c2cd0b1c2c5093c24d091c24504c3110c33c0cd031c0c5013c04d011c04500c3010c0000000000348436521c6df66dd66db66d965fee5fce5fae5f8e5dfe5dee5dde5dce5dbe5dae5d9e5d8e4fee4fce4fae4f8e4dfe4dee4dde4dce4dbe4dae4d9e4d8f00000000007fe901a12253754dc53654d8517545c516545843750dc43650d8417505c416505813744dc13644d8117445c116445803740dc03640d8017405c016405800000000003ffc807090b8bce2e38ace2a383ce0e382ce0a28bca2e28aca2a283ca0e282ca0a18bc62e18ac62a183c60e182c60a08bc22e08ac22a083c20e082c20a00000000007ffa032a4416ce5b316ca5b216c65b116c25b0168e5a3168a5a216865a116825a014ce53314ca53214c653114c2530148e523148a5221486521148252000000000000001112208265f197865b19686571958653194861f187861b18686171858613184845f117845b11684571158453114841f107841b10684171058413104800000000000008430b372cd8b352cd0b172c58b152c5093724d893524d0917245891524504800cdc3360cd43340c5c3160c5431404dc13604d4134045c1160454114000000000000040c47d91f447591d446d91b4465919445d9174455915444d9134445911443d90f443590d442d90b4425909441d9074415905440d9034405901440028423102967659c9656594963658c9616584947651c9456514943650c9416504890019d8672195865218d8632185861211d8472115845210d84321058412410c7c59f147459d146c59b1464599145c5971454595144c5931444591143c58f143458d142c58b1424589141c5871414585140c58314045811402810219eb27a89cb27289ab26a898b262896b25a894b252892b24a890b24288eb23a88cb23288ab22a888b222886b21a884b212882b20a8814002c80a240866ec9ba26ac9aa266c99a262c98a24ec93a24ac92a246c91a242c90a22ec8ba22ac8aa226c89a222c88a211003b20e882b20a881b206880b202890189eb27a89cb27289ab26a898b262896b25a894b252892b24a890b24288eb23a88cb23288ab22a888b222886b21a884b212882b20a8810402c80a24a02d87b61ad85b612d83b60ad81b602c87b21ac85b212c83b20ac81b202987a61a985a612983a60a981a602887a21a885a212883a20a881a20207004925048b2dac96b0dac16a2da896a0da81692da49690da41682da09680da01632d8c9630d8c1622d889620d881612d849610d841602d809600d801640a2f61bd82f21bc82d61b582d21b482b61ad82b21ac82961a582921a4827619d827219c82561958252194823618d823218c821618582121848209203bdfff110bba8ee83b88ee03aa8ea83a88ea039a8e683988e6038a8e283888e201ba86e81b886e01aa86a81a886a019a8668198866018a862818886201280b34ecd2b346cd0b30ecc2b306cc0b24ec92b246c90b20ec82b206c80a34e8d2a3468d0a30e8c2a3068c0a24e892a246890a20e882a206880849003f90861fce7f29eca6f39bca6b297ce5f2978e5e296ca5a2922a3f38fca3b28bce2f28aca1f387ca1e3878a1b2868a0f383ca0e3838a0b2828a08a81fe462067719d867519d063718d863518d047711d847511d043710d843510d027709d827509d023708d823508d007701d807501d003700d803500d007ff090bda8f683d28f4835a8d683528d482da8b682d28b4825a896825289481da87681d2874815a856815285480da83680d2834805a8168052814801fc4190f9a3e60f923e40d9a3660d923640b9a2e60b922e4099a2660992264079a1e607921e4059a1660592164039a0e603920e4019a0660192064007f91223374cdc3364cd83174c5c3164c5823748dc23648d8217485c216485813744dc13644d8117445c116445803740dc03640d8017405c016405801fe4460a67a99ca66a998a27a89ca26a898867a19c866a198827a09c826a098267899c2668998227889c2268898067819c0668198027809c02680980ef7fa0c24cf533c4ce53384c7531c4c6531844f513c44e5138447511c44651180cf433c0ce43380c7431c0c6431804f413c04e4138047411c04641183fc88915d357495d15741593564959156411d347491d14741193464919146405d317485d11740593164859116401d307481d107401930648191064000280c5acd6b25a8d6a25a4d6925a0d6824acd2b24a8d2a24a4d2924a0d2821acc6b21a8c6a21a4c6921a0c6820acc2b20a8c2a20a4c2920a0c28200082187791dc47591d4467919c4659194457915c4559154447911c445911443790dc43590d4427909c4259094417905c4159054407901c405901440022847ac9eb07a89ea07a49e907a09e805ac96b05a896a05a496905a096803ac8eb03a88ea03a48e903a08e801ac86b01a886a01a486901a080490001ff22443facfdb3decf7a3de4f783dacf6a3da4d0c3420d04303090c14302f30bc82f10bc02e30b882e10b802d309cc27209c4270098c2620984000000000000000028038425ffa7fddff37bfdefb6fddbf36bfdafb5e8d6ab4e8cffe3fe8ff73fcceff3becbf72fccaff2bec85421407a31aac3a300000000000000000000000000007f890a16b45ac16a45a814b452c14a4528094b252894925206b41ac06a41a804b412c04a4128014b052814905201da9025c075004bee2df8b6e2bf8aee29f8a6e27b896e23b886e0fe03e80de03680be02e809e026807a016803a006807f884a1a996a61a896a212994a612894a20a992a60a892a2056615905621580526149052214802990a602890a203f53af73ae738f738e72af72ae728f728e75761a3f1a371a2f1a27183f1837182f18270a3f0a3782a083f72243683f08941daf76adc0b66bd9ab602d5af56ad40b46bd1ab402cdaf36acc0b26bc9ab202c5af16ac40b06bc1ab002c1ffa40a5a25688522548825d8972255895221d887221588521a24688122448805d8172055815201d8072015805201fc80d1744551134445108bb22e88b922e08b322c88b122c0744151034405100bb02e80b902e00b302c80b102c000001fc8430a0117685ba16d859a165857a156853a14d851a14581da06e81b6066819605e815a04e81360468116000000022213bf8d663590d62358096625909622580566159056215803f80a642980a4428908641660590162026416ea0197e95de57695be56e959e566957a556953a54690fe03e80de03680be02e809e026807a016803a00680000a804ffe3fb8f7e3db8efe3bb8e7e39b8dff37bcd7f35bccff33bcc7f31bc81f203c5e015804e01180000242224f493c24e493824d493424c49301fc06c21b0068219084c20b0813d04f013904e013504d013100008844c9e3270c9a326089e227089a226049e127049a12603f80d843600d043210984161027809c02680000fffa40487421c086421508341e2c7891e0c7811c2c7091c0c701162c589160c581142c509140c50100003ffe9012170858215084c20707a31e847831e047231c847031c045a3168458316045231484503140400000008844fde3f58f7e3dd8f5e3d58f4730187de1f5877e1dd875e1d5874710183f00de03700d84341000000007ff8488a9b2a68a932a48a8b2a28a832a085641580524148029b0a682930a4828b0a282830a08152ffe9028b472d18b432d08b072c18b032c08a472918a432908a072818a0328084b812a049810e0ffe90288b722d88b322c88a722988a3228889722588932248887221888322087481c2064815207ff900ce2d3894e0d3814c2d3094c0d301462d189460d181442d109440d10141d2070819205487ff8814c5b3164c533144c4b3124c43310445b1164453114444b112444311043a40e103240a900008849fdd7f65d0d7425af16b8dad16b0d8011ff07ee1fa87dc1f607ce1f2850c14202e20b080003ff25082b94ae12b14aa52a14a6528948e523848c522948a1221486520942e50a940e502940001ff24286d5db566d4db476c5da576959a53691da1760083550d443450c54255094424508540000875154feecfece378a1fca1dca1bca19ca17ca15ca0fca0dd9a8a07d44881fc81dea78eea134b95ea9d186e3c6e1c6c3c6c1c663c661c643c641c4e3c4e1c4c3c4c1c463c461c443ceb0880e0313fd8fbe3ed8faf3e9ce021fd87be1ed87af1e9c60207f01f407b41e506b41a504c027bf1dfc73f16fe57f94fe4230ffc3bf0dfc33f07721bf867217f857213f8472023021223ef0ebe2ef0abe28307bc1af85b116c04b312c83bc0af820c07c01b106c00b302c803ffc4427ef9fae7e79dbe6ff9bee6f79a306881a1067f98305ef92303ef8bfe28c058e00144e25c397e24c321c31a3f1a371a1f1a17183f1837181f1817123f1237121fb1a07a800014111e7a6de9b786da9b68550115245411422aa0a8c28b0a282890a0c22b082c08b000009044f9e3c40ede3678d101e78710167855002bc0ad02ac0a7023c08e023408b021c11d8414fce3e78d442f389441f385440f382aa0a8c28b0a282890a0c22b082c154022c1ffa4068608c7c31e0c7431c0c3c30e0c3430c047c11e047411c043c10e043410c001a4de42f8ffbcff7cfdbcfd7cfbbcfb7cf7bcf77cdfbcdf7c2e1e2f95ea3380e1e0ffa2143fecff33fbcfed3f9cf7b3dbcefb3bbcbfb2fbc58a1620582142848a06280ffe00d88615475515447511514745150474114547151444711141470514047011400020622ec8ba22ac8aa226c89a222c88a210143b20e882b20a881b206880b20288000205217f45fc17e05f517d05f117c05dd17705d817545d417445d09141a02480800007ff890983d60d582d609503d40d502d409483d20d482d209403d00d402d009410cfe131031aac6a31a2c6821aa86a21a286811aa46a11a246801aa06a01a20680f81340107e41f107641d106e41b1066419105e4171056415104e413104641112494122d94b252994a25259492521948250d9432509942250594125019402503f10c41d3e64f980a34f893e20286f41ad05b416505340bd02b406d019404d00ff006985c616105c416085c21607a21a885a212883a20a881a2028805c0161fff4030f623c88e623888d623488c623088b622c88a62288896224888622088aa12283552d14b152c14a552914a152814955251491524148552114815201480ab0229f447d01d447501b446d019446500f443d00d443500b442d0094425001f9ffa1423a94ea43a84ea03894e243884e201a946a41a846a01894624188462001c04b49bb49ab499b41bb41ab419b418b360726078fe09eb09db09cb89252a87fa1223b60ed03360cd02b60ad023608d01b606d013604d00b602d003600d01ffe50260f583560b582540f503540b502520f483520b482500f403500b40253fe24286f05bc06d05b4067059c065059402f04bc02d04b4027049c0250494007f204c6e89ba066899a04e893a046891a02e88ba026889a00e883a006881a01ffa24256a55a856855a052a54a852854a016a45a816845a012a44a812844a00ffe0293d50f503c50f102d50b502c50b101d507501c507100d503500c5031003f3f84c8045d917445c91704599164458916005d817405c8170059816405881607f84c20c63b18cc62b188c61b184c60b180463918c4629188461918446091800ffc218578956253894624789162438906217885621388462078816203880620aa42287519c466519846551944645190463518c462518846151844605180460ffc30483ea0f283aa0e281ea07281aa06203e80f203a80e201e807201a806207c4190e83ba0ac83b20aa83aa0a883a20a6839a0a483920a2838a0a083820a0027fee7faefcc257e256e253e252e247e246e243f634217e216e213f1d40f501f402cde0b682ce0b2829e0a6828e0a2825e096824e092821e086820e0828207e790163e84f813c84f013684d813484d011e847811c84701168458114845010044422cf0b342c70b1424f093424709140cf03340c7031404f01340470114014208f4c3d20f0c3c20e4c3920e0c3820b4c2d20b0c2c20a4c2920a0c2820048824e8938a4e092a24688c543140c4430508540e8838a0e082aa0a881a2003ff45087bf9eee7b79ebe79f9bfe6fb9bde6ef9b7e23c08e023408b021c0007ff10a1ff67f79f767d79ef67b79df677797f65f78b842c10a842610384007f8548025f097825d097025b0968259096005f017805d017005b01680590040941fc44c0e36b0da8341f2e74b98da602972e54b90da402872414900d007b4224e34b8c2e24b882a34a8c2a24a88263498c2624988223488c2224888207c11303e7ef9f382cd96b658cb6b2d8c020e7639d0af62bd08240b482d04502a3e28f0a2e28b0a1e2870a0e283023e08f022e08b021e087020e08301fff1122996a64a986a60a896a24a882265899226189822258892221888200014028fc03d10ec43a10e443710dc03610d443410cc43110bc42d109c400002404692669072cc43c16de16ce165e164e14de14cf05410de10ce86d00003ffc8067fe9fba6fe9bba3fe8fba2fe8bbb208831c0c603140c3021c00003ffc4226b51ad06b11ac06951a506911a402b10ac02950a502910a400785554de98aabcaa9ca8bca89ca2bca29d9a82abc2a9e0a822be5490daaaaa0895555545545550515545451454504551151454105441450504c75a0fda0dda0bda09d20fd20dd20bd209ca0fca0dd9a820fdc890da01f8064fe03e80ee03b00ea03a00de03700da03600ce03300ca032000005528e0dce0bce09ca0fca0dd9a860fc60dc60bc609c20fdc890da0008219f697d25e6979253414904f693d24e693924c28302034109040008461ec7791dcc7711d6c7591d4c752094475008a45211424501140008844fbe3ee8faf3eacc0e30287be1ee87af1eac40e10283f00e840e0)
  | _=>(0,0)
private def wordBits (i:ℕ) := fields (wordBitsBlock (i/32)) 16 (i%32)
private def pointBlock : ℕ→ℕ×ℕ
  | 0=>(0x9d4ba4516853f9e4e66d33984b6552812c8c411e0dc642d1408c3e1b0b84c1e0b040140400,0x18e16554d134b247143cd6716ad2728f6e5d4fd7)
  | 1=>(0xe56eb559ac55ead55aa54f25d2089411ece86d3317cb0512510c78351709c4019090300c00,0x113110d0b09070503c3464c587058a94a8d0992a4c88d1624385078d32)
  | 2=>(0x10c81be9e2e86fb599ac45dac952a04c24110803c1c0d0602c14090401c0c050200c0401000,0x88c42190a84c220d058240e0501e0d0c8c4c2c1c0b0a8a4a2a1a098949291908c8a)
  | 3=>(0x1288f45215007b3b1c4d867b197ab455a893290439f8ea6c31968a2481f8d85a240d8481200,0x8260881a058120380a01e06832188c260b0380b05429144a15068130944924521904622912)
  | 4=>(0x1409b4b2451887411f4f073371a4c85f2d154a04b231047837190b450230f064280f0501400,0xc1302c0700b02a0a4288a1282a0680982509224490a41902308a22488a218821885212846108320a)
  | 5=>(0x15ba8516752f924661d037c3b5c4d7663056cab50255147f3a1a4bc53240f464280f0501400,0x450891112214418810c2144248450861041882904a08c1081902a04c0880d0160240380500780d0320c4308)
  | 6=>(0x164ac532813494c7a27087ebc9cedc68b1976b052a691e843c9b8c658269086e2c108581600,0x804803802801e01a0320620c2182302602c03802c0540a4144284504a05406804c09412424448490520640460)
  | 7=>(0x180ba5a2b950a24e259208a421f8f07236198c05a2a13890421e0d8602a1207830120601800,0x8c08a089088888488288188086085084884484284184083082882482282182081881481281181080c80a809808806805)
  | 8=>(0x168b45a2b950a24e259208a421f8f07236198c05a2a13890421e0d8602a1207830120601800,0xe00d00c80c40c20c10c08c04c02c01c00b00a80a40a20a10a08a04a02a01a00980940920910908904902901900)
  | _=>(0,0)
private def point (i:ℕ) := fields (pointBlock (i/32)) 9 (i%32)
private def phraseBlock : ℕ→ℕ×ℕ
  | 0=>(0x21c4147c4f09d13846c8d01832d2540a292a2223d46f0ce1642984d08b1061d03505f0ac1241d83104805806800,0x84287c40b05024310435006a0060851aa920a15541145560452a83548510aac0a2524c4825e8068a1087e08980aa06486108f0c441e0648f06a03500d431118886a3c01)
  | 1=>(0x2684a48d90d20b3f67acec9ca37667cc11732ac4ec9591b2183f4770dc1982bc4f88f0fe1e0340590920bc0b800,0xf802caaa8828bc08b00a408c050c030c40c3fe06060c9310494929208b800d559104bf908615020c110e021ffe310464091ff8192520915008fff0c440f1ffc1ffc30823e105817901617a0162)
  | 2=>(0x2a85209f93725f4a090118a133f276cdf1a230e5aca813524a44c868fd1da374668bd15a26c4606e0aa0e40e800,0xfa0262830462106110c9018181fe0300e40317841a0500e40297f090c0bf088c0be1098155114415561052aa4228501831028e300a324038023ffe3102340430218c821aa02280bc40d05554504554445055564112)
  | 3=>(0x29650c9dd342584948b5079f13c4740e11b2348658c31742c45409f12e2464447a0d917c2944486d0a80dc0e800,0x21106808c1118091a087f04c4052484121554505050186203183060846811e00605060191900c600d189086408780c20635525042ffc2065e08580be40985f844a05ffc4065f20642fff20197f410c5f024c02)
  | 4=>(0x2e8596ac54b27a4ba91113a093d8740db1a732a618ba1622a45009711f21a3f4770de19e300520870d81541c000,0xaa122817c41305e08680a490904bf049405540452aab28097ff500c5f026402fe22182aa8288b100c902340860c2184487008640a184247020c064302230a064046210c241f023402aa028815561412fc0265e025802aa828a08a820a4)
  | 5=>(0x2d958ead552a9e5209f936250466858fe9e03886a4c61722703fc6b0c716a28c488850e61842784206007809000,0x10860c0463fc0347f81824460861e00015284212417e09480bfc0865f824602aa0228292009255505442f803a0b80ca03180c203481e206880e202a5501150450e018cc0232030c1123c031810c04a31088e086121188487c061421)
  | 6=>(0x35c69ccf196b1b612bdd72ad7574a7d4226b4aa8dd0d2023ca730de9ad336624bb96a2b05186304606c09009000,0x92062841aa030c10c244300d0c6083fe0d509440a2207017000072e000397c01a515045015559014be80c8a4084445fa062280a355032210c0c231060c9061061a0487b7cedd3b6ced93b5ced53b4ced13b3e77f8dfc37e8df837d8df437c8df037ba600c60a11908860831)
  | 7=>(0x2cc568a5d3d26a49a8ed102033cc720d618e2fc5bca89432624547c8db1922ac4e08c0f41a02b04606808809000,0xfe0252ffd20315501140bfc06480442510c0fe21282f0134014210e00aa828a02e000492807200cb0106490ff050c05ff0c4883088380582012458842211408c354151017fc1848182506214180c47800604a18188702062211)
  | 8=>(0x32862cc1d7aae35a2afd56a9b5189f535a5948e8dd12a13402720c815623840c738cd1602543b85a0900b407800,0xa0607e00c84834048c4a030828c30830320d20182831408c0a233040d040c34030148c0a43e045810e041814aa82a20a282824c16304841610493c04b011c043014e0007170000e154000e5fc22502a8000e524948214210a10a0d01a10150515041417801)
  | 9=>(0x4cd9612663ec6188d0a2063f07a8eddcdb7e6c4d1d94b0d5e0b595eaa15169851b9d32de42c5484506608407800,0x15564142fc032520824858101505f88460a0548142f822c02f823202aaa22828a822817801a015558504a480248be00e8140590145f8462050302222ff820cbf408c5f844c05e00597f1034464075404541141f05981650590163058816105bf669d967649d8e7629d86760bdd016c059007c01d006c01903f811a0007a01d807200f803afbd86f51bd06f31bc86f11bc0f4030c83031880c091)
  | 10=>(0x2fe5deb89682c2560a89492804dc9812322c4207c8eb1bd344620b695126a4607e0e418e2a8470720ac0e00d000,0x2050d5460681a006411181864906045181307ff1e00070b8000728880542c051014a090700aa80a250901c0a480612920124502812455541445ff240c2fc22902f2034290811114071014a480490a480444a840444a492824280b2024be20c82)
  | 11=>(0x1ee3b8730dd1ac33462cbc9692ba5349d92c23a42c7c8ec1c8354640bb15225c480880ec1982b04606809009000,0x220a180d19104624194046840c19030483123f0031410c121a08301a0c6023e01f18903fc1910c30233010e191862060a064206140640c1aaa1940861301)
  | 12=>(0x325612bad67ab25309ed2f24044a820f61d136a660bd95e28e4b0878f21b22fc508830ec1902b04406808809000,0x18101c05ff9406141610494440884bf20c4281e20716820a08b00c4032f841a050282212ffa2062f84320509024851c045028440a814210848be00e97e20c8281620517fc80d0a6808a55404517e051805555441141860c418846811181c182906a0461281)
  | 13=>(0x37e6c2d1594b0d5e0b595d29e50a9a9272314287dcec9be344618b815427647c838eb19e2c44a0760b00ec0f000,0x2208444524841250882485048248550000e2e00038aa00508a120380aa00545f88620a1202a0bfe441852402222814102948892025540510a480488aa00428bc00d2e000702fd029144408617f011960805415020921550144050242a02ff090c0bffe805292018215548510bffe4032)
  | 14=>(0x45585d009ec3ac700d2d88ad853ca592e24c424800f81de34a664c517b2da56c921142043d8768e211e0e00e000,0x1fe0438034ea80a222880ea202a80a23a880aa02883b202a80a203fc03d00ec039271094423108442981c605081c2054a2a288882a208928645491120548114a051e0628186060819250818921846060b882a203880a98232806300c1232440fc01b005c01304b04182306807c3287160c503120c18216045b5b015c053007c01b005c068141c0290401c2)
  | 15=>(0x2764ba91115a103fe7b4ed9c93746a8cd98c2fa5acad94d27c4c09011220a3dc728d41842d4518910fe15815000,0x3f40945fa0262f002c161003828008c89033100d0063a0064406440c84190034180c820fe032846a1183018446823e00c610355519014614340a0cc2034060fc2130383cea28a2a2828ff881a22603)
  | 16=>(0x38f6e2d519bb195f6b79632a95189c129a374347fcf09c3352630b7951268474800e218a2a8460700aa0dc0d000,0x42208425108221286018417ffc902511022215211480bf8064aaa4a20512022128840922842141154008614921048bf10a414909042504220517e41185c000922fff0069406901252402442b802650883802f80a600a4802485e00580aaaa80a2fe23082aa022851022a017f09280aa80a22)
  | 17=>(0x3946ecd659db20606ba165ab052c9e52e23f44481cf51cc35e644ba95927a47c808e51942b4478750b40f00f000,0xd011404a208248501e40714480a8280e20315400862ff120c14280a42f881a0aa005405410222288810c14440844bf906216040700a2202222c10092144808885ff44245820182542850854165049554145052102485840124bf04c80524848217fc10c5110310bffe803280e2028bffe4092)
  | 18=>(0x2ec546a51422744ce95523238454869072023e4794ed9c334e628b81552704687e8e218e2ac478720ac0ec0f000,0xa22a08a22280aa022ad11189018541890c90830a860d18506a087006287040684308f0003954000397f09180b0400e28481c05fe206828492104b700d805410248b02015150200e144808894410e00b8000a8a1204916810a04a0a88222)
  | 19=>(0x2925089c9322564888c9102114067d4f31dc39e6f4d69a132260cba1652a650c98920220400798e11b024024000,0x249182607081c0468481a1046504183030c0c2438407c1908c114328031835403418e081b0032140e100d42030811a221a101a20c4483118620b882620388062591c2460914243081c5ae02b003e00b802c05)
  | 20=>(0x2f35aeaf14f2804c89211520f3ea76cdf9a13085a0a8132236404718c715423c3e86c0ba13c2283c05406c08000,0x61004294900c128821084a40444428841c02a2c2892aaaa088aaa0a894280e058400a97f911214810888505841228a820a2fe0312fffa018be00d9590144508424817f912216040248b04038150a030031fc03210c432190c06880e119141)
  | 21=>(0x24e4808b90f20c3fc7c0f11d13846d4d499c31e600bb1692b8530a012e2444487c0df18c2ac470740ae0e80f000,0x2c1185046a10680518c0628180c601432887403223811ff8e011b863030118b01a119280614602c61403828a0151590144b0201c17ff880ca4804528500a8140a0700a060444a1082a02)
  | 22=>(0x234448849019f83d6778ea1c73746acce19123e4347f8f01c2348638be162288490820e01802803e06008007000,0xa06185106540f81a00ff8761848c146680d551a23bfc6fe1bf46fc1bec6fa1be46f8451023058c401b023038610d07003094609469046520183818c01a0286611a091a4087101)
  | 23=>(0x2003cc728d699f32260cba9652aa5149b92522e42c7f8ed1ba338600b214c2504287d0d61642483b05607407000,0xe00054a2a08a0bfc48505028c403448c803442388034403208c8a03800ff0c18c22832a032286451e0470862901a483830a40c46030c03148d440d1036086841)
  | 24=>(0x2073ee79cec9ca3706accd9892f25bcae95028a4d4919172103e4748d918e2f4588a412e230410740ae0e80e800,0x4400d018c143a0868601880d140cd003054328c98031418a382431900c40d54182a3242314030098fe3443a21940e01f86c018b222897010c04a088540540c5012)
  | 25=>(0x1d03846d4d319830c5d4b395528a4d8961202223fc768dd19e3045a8a713422c3f0710c81582503a05c07009000,0x81c6063a047e018d007ffe3a08d108301e370068194186031140c51030683820ca830c3280fe06d00fc06903881c087f0690060460a21c46c011)
  | 26=>(0x25346684cfb1da37e6b4cf1913025c8b21542884e495120222404798e41ae3145c0aa130238420790ce17017000,0x421901a1440702196210884aa80a20ae0098143203034640309232146081f001c0518c34486418a8301c3900c161aa0c0583841a406260198701a430130c11880e0438034e04380360453)
  | 27=>(0x1c536e6b8d319430a5d4b59602aa5189e12e240448830f41ce378678c617a2c45289a11c1f0368620ae0e80f000,0x10a8dc6c68821e02302a348d018839006c19106a81e8072066401b00d86280ec723483a0354710698018163887f8c171054be00e80a0548112)
  | 28=>(0x2434708990e2114107a8e71b2336600b21472583cc740da1942e05609e1181e8378600ae1281c02f04805c05800,0x481802c631f83819152444b810604a070814ba00d94541142aa82a22c0c10317c01b02f803600b802602431a147f0068a01901aa8601619050660e061f8dc068c01e8ea1860d80d81)
  | 29=>(0x1e63b4720dc9a932e614bc16d2ba5389f933250464838fb1aa3245c8aa13624c408740ca1682403c05a07c06800,0x2a860b01a88322235100cb003081c8315038847600fc0e818a232880cc0fa01d80727fe345430c46038e8c58035118e03f8682218418403b00c0b03901)
  | 30=>(0x33b676c056d2bc4cc92514a0c3c4724db98c2a85089b9292384387e0ec1be34c5a8970f61742984105e07409000,0x6ff1bf86fd1bf09e807601c8e80c6032ba02d80b200f803a00d81b01840650344640503c40d2a2822a0828fb00e454140fc01b005c03f803a00d8032049208668d1431518a862091b201980d90eff1bf85e025809554145151514145a8c2c031208c8c036464121)
  | _=>(0,0)
private def phrase (i:ℕ) := fields (phraseBlock (i/32)) 11 (i%32)
private def word := YangGrammar.word wordBits point phrase
private def tables:YangPackedEntropy.Tables:=⟨⟨0xc0b0b0a0a0a0a090908080808080808080808080808070707070707070707070707070707070707070707070606060606060606060606060606060606060606060606060606060606060606060606060606050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050504040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x7ff00bfd013f900bf7037ea05bd409bae0ef7317b1520694259fe23d6f5bc00⟩,⟨0xcfcfcfcfcfcfcfcecececececececececececececececececececdcdcdcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccbcbcbcbcbcacacacacacacac9c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c7c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c6c5c5c5c5c5c5c5c5c5c5c5c5c5c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c1c1c1c1c1c1c1c1c1c1c1c1bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464545444443434242414140403f3f3e3e3d3d3c3c3b3b3a3a39393838373736363535343433333232313130302f2f2e2e2d2d2c2c2b2b2a2a2929282827272626252524242323222221212020201f1f1f1e1e1e1d1d1d1c1c1c1b1b1b1a1a1a191919191818181817171717161616161515151514141414131313131212121212111111111110101010100f0f0f0f0f0e0e0e0e0e0d0d0d0d0d0d0c0c0c0c0c0c0b0b0b0b0b0b0a0a0a0a0a0a0a09090909090909090808080808080808080707070707070707070706060606060606060606060606060505050505050505050505050505050504040404040404040404040404040404040303030303030303030303030303030303030303030303020202020202020202020202020202020202020202020202020202020202020202010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x1ff904fe600fe310fa00179b01f94007930f7560673d126f4036e70dab1066980ee5d0325100000006500064f0064e0064d0064c0064b0064a006490064800647006460064500644006430064200641006400063f0063e0063d0063c0063b0063a006390063800637006360063500634006330063200631006300062f0062e0062d0062c0062b0062a006290062800627006260062500624006230062200621006200061f0061e0061d0061c0061b0061a006190061800617006160061500614006130061200611006100060f0060e0060d0060c0060b0060a00609006080060700606006050060400603006020060100600005ff005fe005fd005fc005fb005fa005f9005f8005f7005f6005f5005f4005f3005f2005f1005f0005ef005ee005ed005ec005eb005ea005e9005e8005e7005e6005e5005e4005e3005e2005e1005e0005df005de005dd005dc005db005da005d9005d8005d7009d5009d3009d1009cf009cd009cb009c9009c7009c5009c3009c1009bf009bd009bb009b9009b7009b5009b3009b1009af009ad009ab009a9009a7009a5009a3009a10099f0099d0099b00999009970099500993009910098f0098d00d8a00d8700d8400d8100d7e00d7b00d7801174011700116c0116801164011600115c01557015520154d01548015430193d019370193101d2a02122025190290f03901040f1044e005cc9084a80cc751d400⟩,⟨0x100f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0d0d0d0d0d0d0d0d0d0d0d0c0c0c0c0c0c0c0c0b0b0b0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0909090909090909090909090909090909090909090909090909090908080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070706060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404030303030303030303030303030303030303030303030302020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x7ff01bf902fee02fe3023db02bd103fc2073a60d3721d2fe2526a152160c1e605dcf1b9614305515400⟩,0x6a0000000000000000004f00004f00000000000003000001000001000001030000020000010000013f000000000000000000400000000000000000000a000001000000000000370000000000000000000300000400000000000054000054000001000000470000470000010000004f00000000000000000003000002000002000001390000000000000000000c0000010000000000001b000002000000000000050000010000000000004200004200000100000043000043000001000000460000000000000000000e00000100000000000035000000000000000000030000020000020000000f0000010000000000003c00003c0000000000004b00004b000001000000030000030000010000003b0000000000000000001a0000010000000000000b00000100000000000008000001000000000000380000380000000000004400004400000100000042000000000000000000000000060000000000000d000001000000000000160000010000000000001800000100000000000030000000000000000000330000000000000000003b00003b000000000000040000030000000000002f0000000000000000002c00000000000000000040000040000001000000340000000000000000003a00003a00000000000002000000000001000000140000010000000000004100004100000100000004000002000001000000320000000000000000002a00000000000000000028000000000000000000390000390000000000000200000100000200000001000001000000000001240000000000000000003300003300000000000032000032000000000000000000040000000000002e00000000000000000000000000000003000000150000010000000000002b0000000000000000003f00003f000000000000130000010000000000000100000200000100000001000001000002000000280000280000000000003400003400000000000035000035000000000000170000010000000000003e00003e000000000000290000290000000000003600003600000000000022000000000000000000230000000000000000002d00002d000000000000010000010000010000012d0000000000000000002600000000000000000029000000000000000000230000230000000000002200002200000000000037000037000000000000020000020000020000002a00002a00000000000000000000000000000002300000300000000000002c00002c00000000000025000000000000000000110000010000000000002b00002b000000000000310000310000000000002e00002e0000000000002500002500000000000027000027000000000000270000000000000000002f00002f00000000000002000002000001000001200000000000000000001900001900000000000020000020000000000000020000010000010000011e00001e0000000000001e0000000000000000001d00000000000000000026000026000000000000020000030000000000001c00001c000000000000210000210000000000001b00001b000000000000100000010000000000002100000000000000000018000000000000000000040000010000000000001d00001d000000000000150000150000000000001f000000000000000000000000010000010000001600000000000000000004000002000000000000170000170000000000001a0000000000000000001f00001f00000000000014000014000000000000030000020000010000001b00000000000000000024000024000000000000120000010000000000001c000000000000000000000000030000000000000f00000f0000000000000c00000c0000000000000e00000e000000000000170000000000000000001200001200000000000010000010000000000000180000180000000000000a00000a0000000000000300000100000100000019000000000000000000100000000000000000001a00001a0000000000001400000000000000000013000013000000000000110000110000000000000b00000b00000000000016000016000000000000120000000000000000000800000800000000000013000000000000000000150000000000000000000600000600000000000009000009000000000000110000000000000000000d00000d00000000000005000005000000000000070000070000000000000000000000000000000102000002000001000000040000040000000000000f00000000000000000000000000000002000000030000030000000000000c000000000000000000010000000000010000000e0000000000000000000d00000000000000000003000002000000000000030000010000000000000a000000000000000000080000000000000000000b0000000000000000000900000000000000000000000002000000000000020000010000010000000700000000000000000001000002000000000000060000000000000000000100000100000100000000000000000001000000050000000000000000000200000200000000000004000000000000000000020000010000000000000000000100000000000003000000000000000000010000010000000000000200000000000000000001000000000000000000⟩
private def e0:Entry:=⟨9,131072,0,[0xebb5e8d4aeaeb011c3b67930297798865c8651db1fcfade3997a4b05dbe6afffd75b834a98c623ef8494284bda3e617928a15c4cda120687fa766f7c3756d960cc2adb39be3c764876025890f8921a3d6ca7b5df5532f08292afbb2681c82c197df97e65fc6e7dc67b44c8e1a13304ecb03b7a63f9184000a0,0x893d64d1a1f5a60190e2934038aa1c56cc7a7e87bf918b082aca548e086508b1019e865f5f3aa661c70c65cf6be7af97400b8a643a3b619b18f16fb45857352cf3f9a7eef0d10f211f5d2d3f0043cc6e06cc54cc32bf939662950adf96575aeabfa2a8143ba9478f34f23a618c02853d4855030c01160,0x13379d1017b2992b68ed696fa7e2ab02fbd0e797cb99be7ed19215cb66b68dfa0264aa1d6884ffbb1a2c54b0572ae81e2507ab725c468ddb64e271d1d8c31807398fa6fb58efcb773d3cd4ae08717e89385c3c5c356f602cc7d51b997049fa75614dfe8f6e2acee59b9f22b5b95c6dcc1f8d9c6a9099a910fd488e0000a0a0,0x723e20dfc3579155321e7d1a6bb6ccdcad87dc9ca4745eae44664727d16095473663a3e8e482f3b1721d29ef004ce36a9c4ca741d9441fc1cbb5002f0efce356106d2d442aa6dd4098fca49903d7a03e655994f979f5e50c019d5a5cdbdd680973e30a978c3be83098ed02f003599cc5d59f75080f0a0,0x3f9efb43c85ee3b2c96d20acc26bc3dc69904296d1dc69b535415aa3981aa724a4731e24e2a419a13ab28dadf8e7e59d2ad58fec965d016a74a54798748befaa3bf86a6d27a85ec42c83c4bd35305760e342d911ef05fa4476d6c7bf6728de4c7566eadc9f5e62e226b16ea5144173e0,0x38355aa1e4835415c07ed8739a5701567b35bdb553ef7db6b201d05492a79b15931aaf77d078fee019dee49d7e34686b48a31b42b3b4d687c6a9730190fce14dcab9fe2ce30a48791ee9be6eb2ecad6d302078e78f4f885211980397a871e66e750345e438274522b8391dc2f5da60b97b3111835860,0xdfd6c19715e653eb3e1ba33206351b043b3144f26ff0d2c84d03ee6ea65b28d1b7b25475193e401123d71e187d69f78465a99281ac0ff5f5ca8e90c60b35de273be28b4d9d8055007d5e1ebd5531d44cf463ee861af2178c1631fc3585051aeeae0302bbe5fa68ac3b793ba205cb49c28e80ecc6541e99c32c36c20,0x15a4e397c2030a91f5b04d1d177cfac55d881f8e2c9d9602ed0d6e30a09125491f6fa0caed9de8b47bffd62e56ee146f6c31c46999b42055c9d997177b1ddc39fe1ec77c8ca5bdc52347ace3d6c49e779f1609f107c089e189a39b813bf70528b7e8db401367627bcd789edb9cdd058dcf60de206661d5af1cc41f60,0x11146599c6043f2be20b66ac42bc59b2a68022b27f947f5b2782e72c33de0b3fbadc92936a0aec826ba4162bea1e32c6222589ddcf43b6d0fab2faec2b250b6cdc2efde8c40a172cb0ec4335f3115e294cbfabcc01197c4a720efb5606b4b8dc9c4428752f957d1122ddc619224a7a0777c3ca21f406a24c4841e0,0x49e1a956cc69c777ca3a18a86963d0f401925edfcf9e7985f6df905944ae248afcd6077f6733179764329e56270d055a62c64351905c784f4a3ceee37099898a811ea469fa9720d8114b8aeb7ed0b1e7c18bfe08b9c0e621a44c2128864fbc28d9534e6534817f49c7a39fdb1ae7fd24f136c87ae0,0x3a96b83383329e8d2b3a3e84f96b9ed0db5f503de73896bde5c72348486128aad2187ad974768c864ffc551739a82623575863b1c2890187d0134c20258d0fb49b245df4f9ab19da9af8b9897d9f0e757acaa5edde790c614d8757e200bc674373ca71d04fc2a637f948b9c35f63bac392ec91020,0x3b046c09023308d59531e7af3f642e0028a3673471d5d3003426564700ab10211653452a2d0af215188f3c1d3395d16651cee6329a3dafebf1a75d91f124df645d58bd548f5e0e79426d217c6a52bc868e3a7709e3cb535308f84a537d6539c69a46c2138689f00e0336ba86850058d4d09c660,0x16a752934e2333fcae6af94e6eec9304ed80965abd491e2691b25da2e9c8a287b58b1b045faa07fba3847b4de3f27df690b943d35a9f93d7917eab1e15ad1485c5e201eee2b10cc9ec1583ac7aeac1aabcb45271fb45cb1a7f8f37f2a5814a52daeb277790ff2072e72480580a8a1d20,0x2d1fefcee889ad3faa1391f265b6668577c4525a718d01c8eb47462f3d0e7121832ffc64dad55ab791c7d977729ad96d7cb3b4ffa284662fbad33eab2938bd2a905b1c93b4587fa8666941f3ef3e90db3a19d3335dd3187c5db94c3ca7869a7add8966635a4d6e358df1632d8f66f5490a7f60,0x1cce5bdeac250fbae80b3adbfd14010159517a99adaa9ab2b91c2b381f117339f8352d7ae6c1e2e5c2c79d3d86008642312996d25a7fe0ce25ed9367ffa906b3f9b86e4c1c9654ad678a802fdd1c4b9b5cccd10637d23a961f7717d1bad8583f62f528aeea29e89d1c952f4ae860,0xd9d32a3a7d9cb545a48cebebe2adb20eda680ee7869521a58b2dff2ce834a4850d424ec066b3f4596d40190fbcf6febcb28c6853aab47931efc77c56c48c5adebb20d7f11236b766a2b1cad821c6b315e9acea466771dce0fcac60622e5ba7ff1aa8b97229c6b1bd8fc50df330e4b2520,0x2ee4a89f70e264c1b2eac52bda8c26fe7b6e18c6c7844438d6a6ea7179c0f451c7f30b919ed7ae07a5df8b4cb3c9bd6e9781fa9a33f33f424e263a42bb642e3f33a8dc8e60a514f7aa8ef0c60596686e47dc4a232c048e5a7b11cab7a1bf648f1a48bf0b397c4e58b38d81a3def67ca1a51fe148b3e60,0xca9c39fad12d19a1f85e66c68b272d91eb2168d155dd1b09bbbaeb2390c59ef6668a169d1d1968ffcd73e33cfc5fe1813a894cae9a4ea5aa61e19dce3711f05e583e44af97266bfc10bb394af9c41bc988ef410d2930fcca4103af496448aadcb54db61f93dac8d088f6e54b9e70e8be6a0,0x486556a4ffd935973eed946fdb69bef4296ca7cc42f761a319dfbc6ac916218d0d6b4cc6fa1dd3d018c438ac49e4f805394b6a5bd6910d41ae92ec3f094e76b8c47db1c73b84fc4ea229cc0a96]⟩
private def e3:Entry:=⟨9,128,1,[0x5f4b042e283674aa937f1abd4696c09c5beb822c6e1aa85d6ad59096e94835fc9ee2fedd4ec6ab2208c2c68a30fe09067e48b5863e0564a0e6fb2d83c9e19d08822be27e7415b400020,0x8b6a34963b6695d600252042b7c57de176d2cc68017b479a9f19cb74bd043fe5dc0237b543628190e202cab6a6e55d7deaeaf0f59f118803960,0x62a9d39cfe94471479f2822e012c329f3617f0cf4d867e57816f116cf268c8b941eb4f37cb191f84ebd7330adc7403e87bfeceb8c51e01807ddb921e94e9497e77754e19dfb44514f004160,0xd0a76881ef0bad40366c54f530378a9542b128bdd5e536c6b8618312be2cde9b9490c78e78858786c1ab25b08c9663b2c58f98f748fd4c59b3dde0bc5150fc0c060,0x16ea96230f9f20e242d9686e053a4806a860a898b649897829efe91a80051ec0d44cf832906ee0f0fe428b2752c17d60,0x68c38ead2564557b4f6f680e06801edbd9951c7240f7d9d5be542e5a008ad47942aa40007b0e0f29edaf55a1f900857d82b7762ed3c3864e82fe92746a16711132933ea11be0ae14ea7c69a65b3804a35d9c41ecf439f969453618833edb9714d23e12b352418560,0xe588e02209cf9fd7a0beb5305ec78e978f3664008d546f2d4f9fcb14ed57e2315f7663c9c721a0407ef013bf4759b5a630e1ec02da0f475d050a28dbdd33a6908379d4aaa613db6123d9cafb6336d2135102e2e1592b1cf2db5706a32609442020,0x18dc5aae0cb38133193ec4a20a8c4304c1f5ad8d6495218210a75579e3fd9aa7ea13a55346cc95b4c8749d6029235fa265fb51fbd92de729f7f58b60e2286d08d22a19ee8007472e8c8ed58409c80420,0x96d77886cf09f5030693f49116fd15da5f307fcdd43c06d08fa1188aa8308411a7868507aad0451f74a96afecf92984f9deb1f42ef05fc8e0fee45d150d6fcf5843ba0da2db304c7485533ffd52976ca2a5788e320,0x4fae995cf8ebddd71d5c86066d0f63eaec73deb3eded7987d2ed03496e18882a356408d78099bb555fb08f35738dc2639d5d4887b4c507a5f957fa3831cdf0655a12d998571cb33324010082e871887593d4cd128b0409a3e0,0x43d81a61dada900f12572f96238b77f7dac2397c6f3435407fe1694de7b2540b39cbfa266a60d6849c6f5be9df5866249cc992606382af8fa43cae393]⟩
private def e5:Entry:=⟨9,4,0,[0x12756022fa1e3614dbfb768b9aa8bca0bb63cb5c03f06986aecd9450c8a02ec540dfd87316199e4427a9fbb097da3c9353f4461abb70d9dca7e5ad756800020,0x195fe91b3c88f86a75b879edfe48afff75a90f0dc05d5a07940b9540eccb3024e3e884702af6da8c83bf7db3954c0af20,0x31da7c660db78581eb2cef54a7f79e6b077d392fe1bc99acf9c6e6058c7fb387b70fca7a0e8709e5d46818920,0x13424c7efeaf3173da9480f926274234fb8127c9c0f6835d54f945b61002ccb08f5e9fda27331958b96701c57d13d980f0ef6171d957aec94d427f3683b50c42520,0x12d2b65c3fa4d2e29392d7060f114ebce4d3c1a16e86e7175a8c301ec47fe05a95a2cff2cd6692f8d49c9a2457055227a379bdfe9199abeda373d1385348e620,0x2e41585b4ea75eee93c2e787ae5ad6015247d9dd47cbd3d768eec633b1d36e035e7f442d396ec6cabb7c6750c5605ad6a5bf8575b1c15498be963fde3188a7fe0,0x27b84659a4f3941450be243]⟩
private def e6:Entry:=⟨9,4,0,[0x46257f996c1c379275e56f60cd6fafb5e24763896c212e455d08ba0e2dbbf187c9f3d90979e8f5d602931f6a1fcdbe75fb24507812652c427c00020,0x974cd2d5e7fc8d3397fae82644061cf9ffc922ae3403ed9e6359a966042a805573be2a95d1869a7d97cd5900a560,0xdb4a8fc975701ff7b877fa1fa62c75088aa69f0755849270793d39a14f132002869cdfcd26f70fb358642c9dde4f0ba40672e818f60,0xd31c1147c06a33e157ec52bffa82c3cc839979e447c0164c32ed38891be40be95b19e25a8bad6a35a224c820ef92ada740ee556e825447d120,0x19d7cd18a94511baa655697103f9a2949e2119fe9603ef1a180374fce283dfe0fab9ed870011a02d517b866e89c57d5ca44037afe1c71088e2e0,0x17fade93ecb3fc1be18396e2cd70214d76efa68b9e37b91664ded3a718d1929d4210e536a1e853522cbf68250f15b15e1d89341f9548e5c75d171e638e690160a3560,0x380c10530afb35e66e61f70acbb605]⟩
private def e9:Entry:=⟨9,8,0,[0xaabeaad9ebed37c55ed1ebaef095fb3c21a40635f95149638c6e08f28df269ee1a4699ac715c5369039c52341740045444a51b6045971dc5dae7cd79d4f000720,0x2c87649ae7d5a64a058d1496e18f9cd34630404c9efb5bac325ed0e0bb0e14a297d582abba15e12e956135e2ce9a11459687627ad2b8addba0def93c4240a220,0xb639fefa1538913aa6a3849e1f09ca34f50234613de0391e12f6e55bd755f467bb3ed47c86424191e0,0xabbde407f5e4d3ab75e35faf2536f33f98b5960e9c8691bf30d50888de935d9dde14ed0e6c5f4ba4e409917dba740065fd87570e5930386e2036c75108939c1f435a20,0x943ee55b8e34ba6374b2f1b6ef01272536402952f7822388f5fd700472fec8831ac971013055761887aa3390cec0d27038b90cb56c353c98150a75ee9d1d26f20f3963a0d321b58c84520,0xd3d43898ace1c42eb0b904e7f477a3acaf5aa9ed81a9f50d78cded05435df0b037b2e213b5c82f7a15ff392c219ac65b0905d8b874044a7ca7cd92a7d352c1084486240c94d20,0x5946d859eb928a518ad59329ed7bfa9805b6370f03f8fe8dabcbb2040a1a0f13b4b4516d7c52a97a8052783cff26b50180bc2044f7c36a23e649a35824e9b051380a1ea0,0x68dc39726e9188e4270a508cbb344]⟩
private def e10:Entry:=⟨9,4,0,[0x13ed5d07ec7ea5914777278ffd6561571e4701720df5b5eeffd3c1ecf0748718f903fc159660c208e261de2f546c06e085c1799d587123daaa4e48000060,0x495562fea997c14630f1fe17ec11f52235ad70a79ebefc74a888dadb238e2c0856f9b60a6b33de61d222be032a605a33502eb305119c09ee0,0x4a76591f116403c804e02347019861469d1bde274752d56cd875a45ef7f081b4e06019a20,0x71108c80c484adfd569466433d6d01967f756376fe7a7a5140adaeeead9acef54c9bbde74481b9104fce3a6cd187493402c44dbbf9a028f37103357773ac36020,0x2d637b976c048832f34d366b65df81fd45a346d39602c8f5c0e43d794cda6bf0e8e06d3aa8ad8426d82f1b2b397794d563a2f896887d25bc0ec454960a759c5025085420,0x85e6853b2b0cf70a61108ceed628b1c6f8e3fd0f718dc54df468051da564f5b418170dbedc2fbda493cad473e7c6aba72b9292f87391aec807b86d4753d89af60,0x4bdab48aff0b8b9f311c8eba4435aa976a350577bb07f5799e55029558b6f0e]⟩
private def e11:Entry:=⟨9,2048,2,[0x652a1686946bd41027bdf1262f0dda0aa139188b7967db1afb95e80842edc152e3ace98471d7726c168e8f64926d2d334151819f69c17f19f9883089970aa7ed1bd8172be6cf09eb0a5d3afb50c65357f045093d5f3e19424000e0,0x3e369ec90fa987888850434d39a8da29b647aa027107d1a2eee7e93466197754f4ecdd2391c1b9852533b0d3af664a981d31e329438ed020e9fffe74685f99aa35a663346ca1020bfc9722ca5e3279fffe3631151409ae0,0x11970b4d405732433e48b8f73e25d17dcfb845040f22d4c62e0582faea284ec64e4172f4cf9e980bc40115c30157160e5ed88eba04fb37965582e02d71d09c2dc1b185a182a266dd46e75e324b29b6a672fc0b260,0x3316c9b161d6864d811307286187db4aa3d227927fecf1c30b4602f0a1b060b9bb77bd8870da6b699d1a642c63905e1401856279297149caed707dfe738bb0b5fa771b613346aff83da16aecb4f04b77c78e4ae4e8c330104e0,0x13dcac110f400157992f47b98e0fb6885ce1448e87e9fefffff52470e8fed0397aa88e3811b2ba40a8cd15451e4ff9e705543b07462709dfd8af8848834e2d166707ac74a45f204286a8237b5c4afa33e7f5887cf340360a0,0x41fe816ce53d5880a6e0b3cbf762ed9140731a200d0bad464929309d2300e4b9835c49fb6cc92a881cec44f89b1a833439225af6827a88dbdae7f693ba6944beeec9acbfc7d4793620243b760,0x1b1b55fb0a6c704c5f52d1b7c931688bdb20b433ee7d98835ceb08fbd2e6f58061c4f285a6782969cab3b44aa62b2bf429289ccab8f5f648f3904db4b47a0686e9dcb8b9d2cc9ed9e81b44f34442860,0x64ccf88b6fbebebb528b1caaa1e5aec5b3c0d9e6e044c1e92532949631f612cc4349a5ce962e09eb151122066cf494e5a71d790b6f22621cacae4c49734e43d09ac09f5c938f47ba0855cfc590d9424443060,0x445b9251c454338163565f9c6c4b70b9fdd9797b679be5cdd94a3ba62afff6330ad1881225199a684df54aca1c0d40a2f61bc0985488cf190a1853a2b5e23828febc0b443860,0x1ce9ea8a2604cc7fec42e251ab93909a8112e6b4d4e4b224bc332b4a6ec1085b8c42fd07a784ee5cfb9a48799f7a1a5e3aefeb5f00f58826b1acb1702cad4fc44060,0x45330845d9c0091c1fb3317f5abfdbd5a25568e2b0375828cb2b4ebe213494bdf9137912323c95d7a1c2177bda167163713bb1917988468c745dc81ae911fc6c2f9bd2d4eede3f3d81c5eb092e9e16e28a94b844860,0x78d6ce5304f560718809bd66ed5f5e8f7add1782eb89f9e1b57b735d5959e04d4bea3cfaf0136c4d3c0b31e20068dcefa401fa18a970f4e5d04129c9febb43db9e15d35383e024191e7595d67acf098cc954fb543ce906598254084420,0x53d6a616b63d3dee243278558cac09a7528b34641a93b24cc7369f66290b2810eb43e7e60943d3bd3208d8faf2d393c153b99d7b851523d12669d933f129bada57cb514579538a7b28569984479afcae1c1e027feb29c87160,0x2dac5b010cdb0e505f8c5ff52bd716dc245b952124db2bfe70f175673cdd276fee380cb4291f3fe7b8168ae6b969107e618decc5c6ad450c9d4d4d04905ca3dbfdc362e1090349e13382d80894b493ce0,0x689fe9f84f779624bbcbc552073a31349fe7dbba93d0e6a98fb82811fc86e3445ff4fc0bbc6b8a62daa213096877f4c0db4bdd74adf3bffc6e94bf99ffcc63d0c2bc9e1b277ffdb01613e1bc5db9df83fbff1e955c962e0,0xc919a434907408f0f5a6f363e7692d9036120ac36c8d33542d1425c7c65bb1b1261216ffba9451eb428337ccd478838dffc8852a07971f76432bb6cc0fe1db621d83d0c1bc53916b9b4bc6ba3c28344640e14da0e270a04a0,0x23f8021ac34fbcbc743da09ebd51e69b5693d195b60707c019fb2f5fc73f2fcc7ca4b87a7e27f0a0568f1a0e9c213efc987828c49c4a6b1ede2d53ccd1abd0cf1de793242518354806e0a3606a1637c882e5a7080a8b60,0x20936d726fa09912b9d319f18fccac44e597fc9a2e797300b13c520c14301222c1af4f63e2ca37a49284eaea8f35e71e76b75ec95343dd09f8ec180dba1dc34d649624ea770c2f4dd9598ea32008f11ecb36e0,0x80e3df0c48ede8fc2b9b444a9cddd2fc1594188cdd85512c47ea576df49b8ab89cd928e4781f106f968d2b0761918d51e3c02433c864346b5cba247df63dcd0d0e235715ee406b4d289d1b390b74db]⟩
private def e12:Entry:=⟨9,4,0,[0x14ad7c3daf723398b22b42c4ab9d52a3c34911bfafe6ec401fbff5410c4154e5ffb7bf3f6f72e84c56138cc6d1a9220b1a6d9850e82a60801ec00060,0x56b7f812be04c19b558669612b713b8e48571ef7fc53dd1493fea7c5b89ec542cd5babaf51c0b6e0,0x362af48d45a7aa7ef2c8fe50dffd9b025676eb8075ad0326bbc2b2151eae9f6b406903ff8537901d8cc812102765fec0e1181a6a0,0x13978593a022620f965129c225bc12c883687d9ecab3ef20473af3905fa32271a4325e2bf45605b88aab5977fc0c78b0bbb191f0d5564cf04c84d60,0x42751de28f82da9451ec0a2fa048773b1ac29260ad6e0e8ee341b56a1b54af81680f35798eca0259eadf39c6916d02d94912051a5001c93f60,0x2bbb0c72223eba853392a2a0519acebdb97f1188a233fee0a1fa99ffd8b0ba3dea92efe34676e1a883d26e42de7d5e39abad6367f3e8735e2303fd130a8960,0x34fab30001c4bfd02]⟩
private def e13:Entry:=⟨9,2048,0,[0x18404e22cb25e6a9d4ceda174c4a0d9c523371d1216e3c08d5bb08430e6deca63465bdf0fcd348e1ca9814c987a9bc42bf03754dddb5c556db44864b721b4bcfca2db89b54636ea3706e4c8d7e45af999fcd1165aeeceea2db2cc0b8000a0,0x4837e44104cc4067ae92d0130d76395710773d991b81124d22da0ebc6bf1594b99f7e1f37e7cfcdfd50a43e37cd7b3640c462b33efcd0c64a95990453bcdb3a47357b7485d0acf37aee9eced991fc909225fb52bdfa542e64d9628809c60,0x1244de9f8d3d22e516d8efe9b3bc9ee9beb048850e8d9472f7966e471ff35ea2b1a8d4a69bbd14f3c69f72c6ce0e655e668e1b5d0c9c41386c1853abe63eee66e71ce3a09906e789c6b0df2082a123cf4d7a69ec3a1503640df60,0x32d9d68abb5ee1896d99a02645ef5f22915155d920ddd11662505de45ea26857af0f5a36ed06dddacf96fb777566a9bf43c8db52300e6b7d348c944118ac12f78ddb453807d68108e02c5f18c236ef534982cbf7f16835720,0x13b336f2dfcb01a704261f3ac1a70f38e2f2396793b2e7aa8268974df19ff360db16435e41863d86d7ce05ac39b1b9fa53e4b298f70fc582e13aaf647c6e8ed24d0bcb22da7ad57fc3dc1043c6b58c378e0,0x9617ca102529dcb6fc139da3183945a3bd48c5f6916bab9c5db672887bcd7353455458724c64602b05f56f3b9a8902c8e4bf0dd3bea3d257f2429f204ac2604b883ecf981cf8b39bac2aa83983c0e0,0x52116e1c140a2da1cf6170da4ec454eb057a335aa68321d1d7a957ade0a246308a6d1b99263e99a5458b4f3718a2eda5d26cc8e255896aa664de07459903ed1e68f19c384e7b800fbe2ac8e2f47f13d104ec450a0,0x3a9f88946a202f54a338ece536312f42c18576d5e11afb567220a5d65252e19bbd7848421c910bd1bd81c768d995766f671761c64bbe5911ac3d1350a15b593feadfa1f739f2a2a3371288458a0,0x46046ea5e973416ea57a4ef912933aafe9f0f3026436313fe86382f4046606e4f8751130aa5d8a72ce59c64612b0a010ff0a7d64924696a33fd21fff36afcaf20c460a0,0xb00bdd5f450b838aca3a42dde50caa86c4a312c2764a5f5d862c9db7db94faa938ed8308bc1418db888e96587a7bf513957fe5ebf2d24d1aa071cc31b08aedddfdc77baf60e6b034468a0,0x10c3c40f3570c41008849c0a607fe1c45d4c9f88ef5f334a0b029a67d1d52acd7448b56edaaac5e9a6f52b451e77526556d7334ba9da7bbc569d6c5ecb0486a6bd5b73d3a8d1cc58b3eb36143bf9f08d061c54b07d620,0x6d034602893ce41a79dd0f768fd4c5078f1d0ec6b8b4b66f85b948d77aac1f160536bcaa03c1d9e6ec1dc06aedd7fd6c9b5b6f9f9a7ed6e3297e3b32c9350324e70defebf0b07049f75bdf22d4f99cb1959045b08085020,0xe3b14152ebbeb53994132bcef49f51aa501b242e688253f78742027d0e873897955de689c3c4db3205bc90f2fda5b00cd6c9811228695473da6e543a7d382b370e2f35e206e4fc9734d52c34148e560,0xab2d73a1934cb822858ba0f3de61e7dd3a467dd2a95ab5899f194270cab3e44ef7d84630d27867f03f3a7dc39792148acfe476ce7f5ab5159cf8112d42da0c419d2599f79e5571ed764c1437391410228046c94b20,0x1249039de04a08500ec900e3f749737a08a73de9c5677384774cf452e9e6dba0ec537b7a06e4f3e9b9886e30c657a7d9adf44ea822c975c094c6e35db066d65e40acb67526e9ccbaf4b6039b96eeffefc712049bb60,0x37d0999b806c5ad94ff43a7b93de7ef6dea330aec075aa2125080dd13e6682599fee567abaec7293fe4acf14bf774e01d313ef8c17d8fab4835e30a715df05b409e6f53dc7b5314619b8ae089469982efe5df3eb31a06098a2520,0x19067faf010cd5377ac6f260d8f9cc48b22269c079ecda1ba508245ae9221f180bd0bc72a4ce6d4b1e7fe800024e4191178c15988ac4e8a3254f3868ed2d2eb02dbfc9c612aa15c1a7ae969b19cd888556970d8ad160,0x2bcfb7a2f6674be9882b9a74103f2cab0eb11b3c31a0196e17d159ccd2f5e111250c6af0f42a59b1763ad2aa91e7636a0a3ea709b453a774870f95de8c14903bb47440ac0d23a282293bda9018910c48453cb66e0,0x1558c4bc28338d6b029dc4c534564f947e1419d50e17a1a2beb8b7375bb5fa70043bf36dae36d4589a31b3859cbb78f]⟩
private def e17:Entry:=⟨9,2048,0,[0x23c429263bf3f1e42282cf9bb12193b9cc5043dfa07141d5a4fb67c3350a7b91b96d7dda7173273a3206648b6fa257da79c705ad4a09d2ec2b59064525c5da996de0d3017ca5be55c00fa15c051cb60b5d9e90c344e782ecf783c5bcd15cefcdf3f51ff9efa92ce03f06b24a4000a0,0xc70085415f21b02adc4517a74dfc833ca205006c1fe825a45afac0b46af57e9732af914d60432f331b47507b30e0489780dc7ef8a397049e5dbf5fa710bd5b5a66cc3e49e9cc940bafa96231d8b5494ea9f941e8d43d58c30d75bf148804fe0,0x23dcdba1d3a8f11d96563a0b13e251ddc379b211fe6630a695578f96578c086a3454bf5d0d14a32e1601d4ba6fee4bc6dc62ecb04c580575729c7b75ac6b14ce0bc9669fe3741904f09cea7c65c577dfcc6253485a0b8efa99f9405d7a1bc0b560,0xdaefbd79408c4a2212d390e32c153f4ea5f736a15a59abd61717a12c6cae99f13463e27fba929cf306580722f77e39ec51cb25f676e737e232762ad16bcb7e46459403f7ecbddec616ab5886987ab94cf5d727c1e2201a9a0,0x1ba14e4c395e834185dd42cd52883070599e70c8038ec568486e79a3813eae6b25e5af64f10da0b8d24d6f681b309b4ac8ac622519d37132cfd2b031307a4778964dd2511f8661a05b982eea8611841b1a0,0xb873506b966d423f1782bcdb185ae8bea8793fe1221eb967a535132cdcc319cc59c78927fcdaa4b0bd5a3f87e1b075f9cd2e63fe79bb684fc40fdab564b74c463fc03c54b62d710d75f4a441f2570eee01c6505e21f3928490b889053da714618fa50c20855c79e1af1c035f20,0x1b13091bf9259e3512b417bc2392439b4ac2d6157c481c958deb0f35893221f1250aaca0efeb83ef643de772cc4b1886c0e6001e62552bc1954148ffd631500d674a82ba2ddc99e5346c972d5b1284d86bdccab3b40972c39b34a3720a1b816c21087060,0xa528f554c09e9edbbab5a5c43a1d80240e5ed34c9245093707b6c9e505850c27418fcb876e2f1a61060651fe65caa891fff8e09cdf8854f744f1d7b7055f2374f68feeb45a4dee8f3dfd2a1c6b05cd939353d383cca7566e886964a7c6547d28f33071e095ea0,0x25dda2078568af4f1a6b4064b64f61633ae828010129cfb79384e08f4e97cb06a73c162fe6e5d3d2bfbd92bb43eaa15863841861ab1720fe5c41de3affac51c32d404c4b4b47f31f5482e507f6a99f6e67bfd76c104f1cc5502d4ebd268f7c0ef60b8a9420,0x2b92927a60a9a44cde2bad1e2df49078e03e2ce2514a19ae2f62ea9c195c52e68523b617094caf9d099794328f0dfa4e83e40a008ba852]⟩
private def e18:Entry:=⟨9,8,0,[0x8288458946faa654cf2506cbe87eb9e46ddca949cb23e78eb07ad2fbd302f1d13ae62accb16309733df810a7edad5fee5ada8c75633be386f84b866d7bba36a6adb20ede63625a8000a0,0x4cfaaf8f286458849272b4b30c3a1841fc5b0c3ae993a422dd9f4aef2a7e80b121d7b08b4177ce7ac9032d79b69445e89bd048952ba075001c62d76f284f1e1160fc3cd3e44409c60,0x5e2b0c8d29d3bc295a0410250a30e220bce7c65c748a9b5829afb3fbe7325ae6600b418130cfc350106a0,0x8bd35854297897b9fef7c37f053cf011493f7a644fb254a759378e997d3d1ccfa413682e894f6136e479c7111d49e7d4c4232fe3a1682e95bd0101d7d491cc1bea0,0xfec8699b735d44fbc00a00481eb0bcc025b409a0dd9b57112aa9cdd84f8e363b1d0fce25e736c394a1c59365c736a65397edbd661d4cddb7472e1c2ab189ab7667ba248663fe734783c2e0,0x17a164d8b2487cc84c402471dce1df34855c310db5fe81bc527a11be65a30877759cc88388090f44441ef540703248b9a5f563a2084888a2afb5c7406818203ec6e0146548486d20,0x42b12a828325b4f61aa57d1b641c08379b5891931b1646345dfe13043c272c7e59ef15c72f5a878d18428a4346ad9f13039794abbb98cb68abf980745ea0274a12e1a7485520789bae0,0x7a6d8e1bbcf6ffd152651ae7770017a3ef01eca9b43a3fb98eaa4f5c70ab7ce801ce9f5456055da44c464b3354]⟩
private def e19:Entry:=⟨9,512,0,[0x91903865ce59db0da5a48787361b5426c79d726c12e634b451a36fc15f958bf0ab6f2a9575267ad10aa7fb3603182203392609dc0b5d40c9f441c4ab4ea043d5181617798d47a39c510a8f571d3a751d400060,0x1219a26ca9978aae9d7c02f5e53e8ef1961376f1e10cebee82d8e984ff8e7cd941628a6ca19fed34e768b9b441e6a235e149d65a1da68c4ca944cf494244ee98c6fc9fbfdad1b804a5f17c6d65f07471bc09f60,0x489b36bfbf128688b2fe3d70c1b3c4c857309721fcd39b813f26900cd8f1924955cb31e67bf1378cb6d26976f6309de62df0f57b74b885b7dd256b2a7d977321df6e766fb8a3cc5f2fd5200c160,0x16d63bc6d55197f60f363e1eb2526807936c515f5bfeae7ece6daa1502b04229d1c9dd9f7c96cbeb8cfac0b94b5fc681b73095ece0c4afb82f0eb06759340f0081c260,0x2ca0c6ef72842a58cc9243c87199f5f102442cb8af87718a9548b9ffd0048c640ce7cd6288121166b7862d993a74ef578cae749fd10c34359d4a17a93f12c8480d3f1a654c633e37835ca0,0xf891de1482e41297afc3566fbd2e57f4dd181949167841e656372046c447f27fbc10238ecb891d4a3fe874c39ced461a74dbea731f0b9180e42783a160,0x1822b128e969a6aaaf71112cb85642e51c27e4227a613389d9153ef071ba80d280a75a096409a6c610f665d17c5e7e155642a2e813d42cb1535dc209e58d81a8471a0,0x5286611a89ccf76abb9d62fc439df15385d17982d14f7c399329d5615973cd17410195be72bf288aaf624744e7cbcc70b3af9f029ff08d90b268d07bae56c479a0,0x1376d6f4ad3dfd6d63b469422a4eeea25d40453c9cfe9f293ed0da87921f4601322df426b73119454821e5d85e8929181a79aba2b8481a0,0x53964b5bb0c01c19e1faa11bc07a18eb4f88a1b90854c665e30295b6a01d33bcc9d6bd40d0704d15ec7f8ebc7a11f0078a364794320d20278489a0,0x74916396438af8a9be331cb507efd26011ab88099580e0718c17d11b3db81d193f879fed3e1dfc4ac0f1cfff6f0b4e926737b51d38ca94359b1113f14a7bfccd7a4607cd20,0x4457b3be1976b69171bdb554b662d94deca629ac1ba2f8f65eed2d2ae1ccb04427504a0afc7af191b7ca04d0872a874f5ecc675eb79ba9a8ddd7f648a82daa0481909f8eb453ede94bbc4da2801489b38c808e0,0x8166eecec889652cc660af280d64bed8d06fef308aef41c236889db0fe36ced467314c0c3462c996e02296b4380d33a38f019781e3abb1c1f6b29029f53ca7d04c1a004848a420,0x146a9fa5b7bad6fa5d3a8a256456b97f7a4799d816390d1093a8aa0b93adaf44826e33747357633c472395fb17a79449b974af8798a4749588651b64caa3bc71bbd2d36472f6f35427493d20,0x4fd4eeed31a0feb14c3d07b055cf6c08bd56720a56826bc3a1ab5d7f4e4dcb8e623e89a7aa177379b55df43d2943b5c41fa007d6d569feee63c6c49cac3bb1093f8d0ad683bd29c73eb900c97d20,0x12535fca55bc4aa20263ccff5708e4188e27696c4cc51da5539124dd45220a308b2e38cad561e5f75d7435d4cb2ba432ac77fd6a348aaf416175caa3d998dc695b719c9f6e0,0x36ac0ad94883d5c6e154d2cd69bd6d955c8a2ac2e2bccf4664a8fd835e423827eb2906921181fc0ea84755cb66680a196a52f0d8f566c17c2d3d61a5c9aea635e9871da6d045c46b3418cc458a76a0,0x420aa4fb6803b9577052c19af379ac50a4aebf94f084ab5863bc636b29bbcf6230cc9438c5ffa36fa63436f265b3b8661385ee5578d028fc0a01d70fe4c1e0508e3a71063111f7db3352b5a8b4820,0x3cca9fdffecf684ad12d1d373e149d200be347]⟩
private def e20:Entry:=⟨9,8,0,[0x100b18ac185d67fb491a4908b5854434e0b40c7c9ab7b4425562a73d2f7ec8fd1a75767d248f8a883c0b462d2d52f5e7c2f04ff218a88ca48fff7fdf3a806411bc00720,0x4328ab3ee088d61788758756263e17744ca7d549c9264c9c8ed17a33ff66935ee3cd661f1d5f6360943e503cfd4d4917046c4cc7b1a269b85420fc1140e40a360,0xe95cb8657919caf4d1855eacae6c541242e488f68842e996aa831f6b62f7f616542812c60,0x35255bfc6507607fb60c18689cb896df9159005c47967b60e5020415b3136ffbee6d9046cf8db4bb0ca01d1ad9c5c5e0b42aa44f849d085945f667d8bfb774201ce20,0x2789240433dc1f2f325b562d1a30c03a7a6325aea1703760d63e5aeb93e24d2a07e23942d51cf7d97cf10e73bc4e90fdcf9334a17550f86f84012e0ac893065c64818b9300547ef60,0x73bb5ea704b05bf608911ff95cc25d3a6c8444293d2c0a5b67a8f56d64933d5e0bc46aec7b6e730e7c8ba3170ae896ddc0b5b3d8f7fc6fc5091e06869b5196ce3548e5a0,0x810c7088a02c2b1c0d41597cf1cde08639d15bf369dfb93a404157d796caca4caf9044010559f55bc73ef463c762782fd189bfcf97902fc6017e5aaf41b220d8a71518a4ce0,0xd8da7340ac20caab371ce9eec02f8742adbefea80c98f1731cd966034bb30c]⟩
private def e22:Entry:=⟨9,512,0,[0x1c5e7e21accb7f473eb9409e5a8ac9252aad9da0aa5708ef3a25cb1f966ceb085d30b46d0bc6bc48af6ffcf03324ed4548094826c36719a267672da5ee89b1afdfb2c797215f1bacd1d9e8a082b3858c00060,0x9ba6fc224229da4f4ef8f52d7767cf60300bb905f69acd4b2e91496d6a80578dcd25ef127cac15eb2f1d0baa092878d0626605701374736d502da4c9538ba228aac74f0d234e9fe51bae03009b20,0x1ca11a5f1c604f54c37c15eb3bcb0b1dcbc6bfc99f9256ecc69a9373b942abab32408ebfbe7bfe042e658531456de2c9a7568223ffc28be50f4dc9c01dbc96fec917e15c52d1c136ac3f7331540c2e0,0x4cfcf11e1f0a631950444fe1584a13ccd93ca89b307f06ab002a699259006d38a3f2bb2ee1ff1dd42c06f552ea26b75009ce7ad3ec9b2b3b2704a70c04dc81e34668f51ad83cbbf2b4301d120,0x5325d87d837548a830498cfd57820d8ce3d3dbbb420a7c3c5a2af7452c57838f228fdb82c211c47d9cd7e6a2ae68638c9c8c3fce1fd54c3e91a879d6d728a80e08266cde4ca43240a0a4370e0,0x9fb5c31bfc829233715c12251b56a73c6f1cb9de4fb04f05a2a562ef128c372b43824a731f9e6ea962aaeba1bbc6819c51453641769176da5b6e62c967238fe6239276f4a10e03c9a0,0x3c3d0f16dbc8ab78a35c0275db0a2eca5cb9aef7b43d643977b1fbe5867f03310667b5ffe47bf22ac0818ad03e162456ceb5cc1b862c20eb8056f0469939c5f3e698589d405849620,0x19d413aef7688a601ac9bf8c5f588676684df4d15008c91db4879edbe7a2f97943abcac77a6c1ca0916fb6fcd7739b5ac35aedf2c126d1ac34dbf554f58af13064036c894ed04449e20,0x59ac33c0115955a8ecb26f1c6c450023c409edf9e4b8c2bd7a0191314f8447018b84c585343b995e5f0b3dd75390dae7674f44a620,0x3053105807ea1da22c6a5759e5941acaec819a43ad5881b5b62a5e9330370935dc03380824f5c69925d34c150dc2b403e44ae20,0x133f3fd00138bccbf757e8df8e6271c2995595436ff0a96d4f1483db9293d6c3d1a27941941977e5a4c4bf01e5a817af745057a78dfdadaf19b931f8ea54565e988e44021fbf7892c84644b620,0xc960ad8b875a439af1b35993b701a07bc684b4767bd5a875769b02b6c31c0206a7cc40ff7e2c2179536ad27ea63c5c12c398291a590910cab7585539edcbc9037d24dd6ebfd4d40484360,0x30daad7269905b7c3b16463e4c09690385a191784913ea0c9550aa097395a6345443d6186bb2c9e87236ca335add221f4c1e582ab23e296e68f20a2fdb15833ba3774fda3015d57a482310486da0,0x72e1d6302ec872520f8d8f5c63b0a87b69de4f398b253f1af4d9a4bfb5d46b3cbd29d0546540b9ff42b2cf20ed155db06534492f18ad962071a55479502606de18d7d59feee04c9a579ea0e493d20,0x181e2ed79da5772eedd6dde224da84b015e530c081d56700fc6411c359623dc947ff99c0eb4583af9f2e70583f53cd14531f5f3ca9e0020796c6d6dc162aa83e22207286acc07cfa86ce4e49a660,0x7538aa2418a8c293e95a120fec121f36c564bf7a3f878f31b20fcb5b78130bb112b693091c66fd23cf52b3d21651ae7fb15bdde9a4297510424abef7027d8a7788a80849def83bca1520,0xda5411366b91379e666cae6ed2fe1f10534b0dadc6e2163b4ead1752b8b2b26239cd41dec46357043f23566ecd78931979237f9bc6ae05f5effd6f4a7135b43553363f8a7002237c70cca8be0,0xea4d468bb5e77b37a177ee1b98ebebf6e40c85b2c5e69848627610b40cff8fbac619d4fe96603936238c2b0dcbbdf1a58d872f9438973877ac6d6eb592805d05ef15c9140dd114a2c5ec8330380b3360,0x4530b8ea0110f86657972ae9599406940054c39136646c9e2808f118e51fd155ba31cbb3cd]⟩
private def e24:Entry:=⟨9,4,0,[0xa393dfce019da5033a5eaa66f713d3de811ec6f7ddc3c157a0ef1c516ec98246e82fba0ee8942a79efa09c0e454088a1337bf99a068cd7f4017420000a0,0x1147d8601ca01da2aa92284742764b04966cefcf6416df7a115f0341c5a157d350e6e6492c37b35b83f74324fe9eec8dd1bbfd8b67766780b560000b160,0x17be83e869515322e50d016b5a19968d256e6796f242f113f232f4dc25ffb23618cdae8c85bf0d0238c8e10530c654811edd477e0801d420,0x2ecb973a37d24dc7ae32c9f1eca895abce9a2104dbd2daa5aa42ffa310ba5c20fa6b37de22dcff92ad00231799016fbaf362c59631fd66c8fe859e3bd190aece0ba5287dda0,0x6d1691ac84a09bfbe74a5632df8276d479037d7e6115dad057e4f07d25c357c53e41665ef051be8a63a82af132ca748a706accc37e41f33351c9c6ecc447c4c494460,0x1ab271e517cfc7c32d031ad5460907ba67380fb4d078c7107d328a7ec6449bbfc8d4972ca324c79f6a50b3720236a26ebc3242cc95462e89612735f677a4b4abae0,0x393c9acaf1ebb88f400c0744]⟩
private def e25:Entry:=⟨9,512,0,[0x10014e9a53e175bb216e7ebb07c8130d45374a84ef73ef3cea7fd44c6cea6a66071b6c85b8bfbb7c92f18760c12df4028acd1ef6a02624d015aa76a9a29f832e1bae892990accaf0d54595b38d819c000e0,0x1ab683696d951cd8e21407cc62f35e3785c2dc8809be698b82240dd315867392c8fd9a83011e0b68f690f76de52af9b91ecc6743fd9484a190d0b4d6f6d4d6cf16a8cac34cf80fcfc2ab52270ebc41252009be0,0x3660310b91f5984fc635618d3b6cf7b8b75a02d95c67de3dc1b776ca53507988200ecf8004dcb765087b67f83c0ad685562e40f1f5f5e8fa21142d593d708943a29d817d85b4ab12fe74d4094800ba20,0x3f15465c3bc64922776f21045ebf328247bc0be2ae5549d4d8383a90e7687a4f25175bb540e742366c3faa50c12d130d38b4b8c3ed7996db6b9ea2c1c0cbdaf950d24cb3655a1e2421a8784991e813020,0x4fbdb399dbb8bba1cd3d855fa55929aba9032f8ac7be0199f690a5d2b0aec43bd98fa2517e747b8d1d21147c81790f7f98c44165b11c8907fff8d1052777890a1405cc20b3b00966aa41d0366a0,0x4a496e05b238ed253e1939770f8b5aa7878c4599897894979b9c44ca5b27c759a0047ecd077d812b3f4139422f3cc72a0c445956bb78f61827d753285443cea0,0x2674003eb6bc452f4044b6a22fac82a4c9f1b2838828ffbf77198de6c5e9738a4d7a2dc1934398a8776fa808e346d85039670b1cdaee0befbf9e35a6c4683b903b531b2cf22dc4bce0,0x20acff98dd5e1885fc9bdd2dc71fb617b5c92629b7a6d7cd24754fa5be8975fb1d5fd152e2fbc3d44c48c82ffcbe5bd63004c4e0,0xc71c6123efd87f7a16e7d83d4d6b71678638aecca944ec4f3b9c18272dd02f70809cf53d1787f14b951da11eb6e57b7ea2b405004cce0,0xd28aa9c9391e80dff55d6d6d3dd6f57641dd9a78f1db4093c252f3a2233e541f8a6f4c02e5a7772d5222e3b6e0ca3a9f999f72948eb0d2733d069fad20cb5d703556e2a1663c6e5f4c583dace9d00a920584d4e0,0xa601c44cd6e14fc4707352277a4526cf84c2f3495d02321a15bb36441eec674f20d1abb444be3850e6ba71cceafa0c8aae00ab4562474a78cfeccf1b3a818b721c88231c308240f4f9f940f33cd928d31c084da0,0xea79a0a6f283bd0304dc3dbe36e3f3609afe02dbdbbf899a918e8f22f9c17d1cc917d175550351a020d6b3a02850aa249453e72e97f503ed473ef19f79c2c02fe329503f9c40f372b2608dfa0,0x693f2ba161dd35131f7c9b8e3695067280293e84b578f705efd353978aadc9dd0ed5ccb41a4f3b23d3696a0fa113a948cbeaa113eb6e1ab27307520cd4b37c57385f421e268c021903fe02414b1d1212ec94720,0x1f86aaade7e5388622d7ade5c1f828208551760440247330331f83f8d318818f30286847f43313c8dd07ffb52714efa18228d0e10690349ac32383b034b5b84860f95445a5d0dfd095f16883e49ad60,0xc241fa12be7e5186cf6f16392621ea45881e0aaf5cc8f5c3a985ee6549b72ace031dcff680298872c0bcaad6fb3fdb1f2bcee73bf1f7f4cf3b67bf4c69f62adfd6ea27fe27f7fb109f54fca87e0,0x3fc6d3c9ad479925395e691551168091aef03224cbdb596bafc245f15f0b054ccf89bb98cc04edf1b5ad2a79ea8b3aded9c8aa14eeb77cd3bd0c62de8cecec9fcb01ca8eaf93334d8b44a0,0x9ec1b7a8d7a0fcd3f5c0330d77ccc32d87e37bf7c2f643262aa8706fff7d460e1fdf13f64759a08dbab8dd5501530aba65e3ee0c9d57775d67a72930641a517131a08fd2871514ba9de]⟩
private def e26:Entry:=⟨9,512,0,[0xd9a54065e5cc9def105363737be21572bac09b52a38f4923faff1d196355f06a21332e6e661b181fcf7ad36a67f4317fcacae6dc8e2f01335dc17da823485974853de790597a80776e3233c00060,0x31659264c6381093b570b469c49deeb6cb24996b7127f6a658cc02b37e5d0546a1a18ff8e5aa493c3355c6c37187e8b29b487874f25a1004287fb292c7ad5146ed570cd62967928844d0d6b46614809960,0xf20b6179fa80ea2f32d83d170e22aa480277348aad66e6e7af3abb87273bab7c9aa25c74d5b0c97a95d3d5320ee56cee67a01aa606296499f523c437f8cc709441a3a01a1bc4df21bc97be21f0568cf45343500c360,0x4397caa7dc5112d0ed2ec6376866b201a9a4dee18052ca72599913c470051cab6a7c3f92cc84fd1b8d43344414a0997beaed83cf4c1c7242312ee42dc71a8641ac90c1e230d6c3c79becde0b0356a0,0x683db7f6ebf1d4e55ffb1bad9357430bf6472c1fc601f65e7355c6937b9e22eeb4ae908932955f304ab9399567f62ed4c763be8cc8a5da34158efe1b6c2545857b5a558535f3798bb44d04437660,0x6770c2739ffc82ff4706b0e706f27df618551dd0c6a6b1a5d564ef0019a31e97b13a5846199edd04291f81376303d4b35e3a415f528f58996d078ba18f82130cd96b8dc5cd190783d1e0,0x21a45936fa746997e5de5325e61a164bfc96e0b5da0abe5841930fd04d53447d0c73a005b944f0e31818d92e29c8f2f8a773c37c0033b81801e8b7c596b7a3d31ef57a8d3c3b872904da20,0xac36dfc5f44c4e0e608095690ad056cf798a38a9e3612e379fe9b9542504b272923c4977424e17dfd75386b658db4d4a4407132130955abcc744a6144539c4e220,0x82580d215cdb84665661d165cae08baceda3dba21c5fa5b5e4cd6ed2bd41dff46a3bf21b6ecacd3a31ee87aceb40dd32dc9bd449c4ea20,0x6373161d0314aba76fdd5f1acbdbdec7ea2413cbe1ba71a32a25aafcb89c00dde12c95ec5a74d7c2b42adbf2f4b3b6849f0ac90084f220,0xb390b19b8fcee6323a532cf70f6e1570039ae00614ee5e21a77ea6e4e359f5909e1b57878e861987b1c5936796d34bf3e50b03d526601078feb0f3c6f6af8e792ea5c77b4c27c63f953cb20ec4fa20,0xb7fa6e8603c6ed93c7f84766fcf28d9273396e9daecf42572f12c45621184072818e0b87ff5ab7895f0cf8ffa2670161bb748cf32a6643251e334bcf5959d709bcb6ac12bcd05fa66d85b36dc48084ce0,0x1a0773230c85ae92ac87f274deb6ed0c732d923529b1af0ec0725a4acc8b43781c7a414849733b0993632902a2f5cff8a4e71330469fadfc55c1884020f0d2b6db8c121418be71ffb2d3dc87f60,0x15c2c72d1eb6553740fd0ab3219a4f7296afc6ec968e8dc205ae520280f00e60d9b6cdb406b5c023704042587ddc64097a5dce679db0412d51d6883f342c292647aa9169c08cabd6eafb4c23493e60,0xb369ddee613671ddbfa6ac0c85e6b6d1fb70c310b8d53b002d2c6822430c166fbf8b5c1cb075e51637e3ebb4d2f426aebe6d7afd1f935a645b4bbd3bb037dda7a7b63a772299b2d09afa0,0x413efb2e11d6d17aad2ee06709ce483fec5688f2e981c95daf7f48ddcfb4a9ed8ba8a56da1632c84650d944219be731f2c27bb59bd33b163406a1160bfd4059ba0ad3d33aeffafb290a1e60,0xe72e028fa5cd283267d96e67dcf28f230809fe0df309cc96ff58f8e2633fffe5de6e4010dc862cd5208e1271cbb340ca7f5929babe43bcfab14ef2e9647e48a1741aa7f3c2c1012f038a9ee0,0x4234931c59e9696049350d8a7039e5efc80996efce42061d750110b2cb2858ec0dcdf401bec19cbb7cbc6d043804bf6f7a1ae4796384b46baacc7a0cd5679ba943c8ddcf0c52d560ced1120b35a0,0xc3f85bea96fac16f04006f17030a711b799669b761161b71f02a9b2b6c3fba0595e1f94b19447e3e016fd2313ea4578ba9d2]⟩
private def e33:Entry:=⟨9,512,0,[0x7a3b5d2be23d7e3636cc2119fa82cb998fcee6811363c565365240be41612ab929386e6b9ce6c860844ddcba2c50fe28e19537ff73accef94e64aacc5e28e824f4c8a45682aa7d5d4f544459762be2cc2f400660,0x1211a860cc0eb7460d0332c3f24a5971a6f44a744f0fd04ad85f1660ec5dbc071b1f34db004805aafc7d01ca522003219109d417f9d68df8784409e7ef57ecd4aeba4348722c44316ea7f17dd64a6b634aa788bbf0845be2867294173702405a60,0xa750fb39963ae229f840d4f77c1d86930d07c670c402230e85f8313292c1f2a51f05659777904688666f50fd64e568b2662fcaf470223b158f31109a09386b4463890d04c131a0,0x5100f23adadd96d295e59f71cb891dc78036a62d5f9e0f7423193495eeb8d9de36393501599bc84b67d2d0e834504a949c8de1919d299c67ad688bd53dbf20b67c6054781dee0,0x21e561ac47192bd3796512fffb74c138dfecbdb8416e2820d385799377188af1167cab9882c0adbee19ec47ce06ae24f09c89ef712ce1c4de69eb9b64ca8f130cb79b2e63a397f296bccb72f6e2619258be8a03040081e6e0,0x242520d4206d36b139bf4c08c66188f33221bfd86248a0cea6e960eb9e5c7b0913b8fd217b93de11851c50845f9a0d46b26d9b3e4cc26fddb33b85637335245f6a8fd0ba9551d43c4fd20,0x2d9a9fbcf6c97cdcd6e8dfbb3186706deb34b6305ea617a23ecfadb05f24b03e40ef0216f245afe4c0ce79235b7d8540492c6ae924c644323ee786c79b7b15d7f0908716b1a497f475f4704fcda21655c50c8c3c4b76600080d60,0x27c67160186449566955620fdec76eb3d8982feedfc4a16afd47df14084f6cdb192ef2adf1d2ac664841a1893141a84434e7ec405cd6d514374d290c746f083bcf8a8f5301d6fd4b0ef8fd153dc4c23dd401c1e072a08a7a0,0x7ebb276133d3981a3b13b559f8f9e41c574e88657b1fa030d3ac5dc3a10b1d5b299b179315b904cade82e8d30475b36c51e64314953863f23ff2bb2f9d2f9393d02049fe3e623bd85b16709d525e4f19e980fc644faa5189f8a0,0x5cb80e1395cb1c0517b13add6bfb56353373a8f8e5068cdcd8cac133d46066184e987b884ffdbd8534b9d886bc32463454e05bb0410f1358eabe7774be1868e76d5b083ef03e85ef0b078c6a7f584b98795f30a0b1ee0,0xc4ff1b75f1a207f628f84c8011d8fd61ca3323cee702ddbfd238da67dbad85341d8be74e]⟩
private def e34:Entry:=⟨9,8,0,[0x362799acf4fc7551d24defd99dbd54adbbf25589fdadf9db728b5e581e4cd31214817901faa68c810a7ad5ca99106337aba21548d250f93552482f7181af72ccece64e400620,0xc066d44f7fd0dcd4511705d9d65f6a4d4ac428b8fcf8ade87c831622ca6a0beefee327ba7a1071ce05aa2827cbef69f860cfded04202e1438f6a48abe3b1540a720,0xab8d6dc1b9a79a2edb09d20ebb15acc4f3489aa386397a2039988a8f8dcf3f6cb35f0e105f466924872afeea2781eaa0,0x20cc49bd861679a45bffb03534f2042c17b1fdc43a0f610685dc5d86a005a86d3f73ebc6421b1549f2c531dd26feeb230fe6c79408fa08c824fc7dc3c76b4194902bec9b8494c116436c20,0x1fc8ce0e43640ba0615f4900390c52746e99577d08cd7bfdd914068da5742c772e9f69405b0a0b3442ba651bbeca0dfebc2b797c908622b313d9b874550c87dde0,0xd9d17ea51fa5aa4c5e2c709473c255fe3807974c58ca3be58fade4cf669647f262ece38b81563c30b73ad1e97593f4f4eb773370c9215a957e1e88aaa0,0x7e6829e2881fb138ce5b070ff6ca5ce07867b529adf123f8cd69b679a4a1f27f84d9efffb0a4948ed18183e52c4f362f34471f7a753af2ca6a7637c7cd5afa3fb23a499fe0,0x3aa0f0f74667501a880251521e0aeac616e228f9273847f2cc1aaafe89a8460ad343ed5ff2a12f561acb0cd3]⟩
private def e35:Entry:=⟨9,512,0,[0x73c0c7c7b9ed64eae8a3d351d3320892aa747ca4290b796467849f323dd6650e3e45d6839d59fb8fe231b7f20fa9e0559c0c20e12eea43f54e4cf966a0edf4cebf0c6740c9fde01e7cfb0a8d79d3119400120,0x672e7927547446fa545b60e60a6b591d1957d54f657db59fa8ffacb1cbb9ce7d776dae060ba2d932eb9f7d9121dada34157d09e9e49491ffe66c8a49af7c716520a0881e6cc8517009ba0,0x139db250d3914e71055e7f7362f0c705271914e037288d92caa91cbd2e997b009a873c35b732d27fe92e9cb7c0efd29d2478c7be9fa18200c197ff61ed1d7b3f50e8d68b67182ea106b02c80c120,0x106a673358bf19770d6518ca9385bae703a21e7153310c5d798834b9393e0c0db484162211741ac68da3be353c08241c59629fcfb5f1d05c73aa3457a810a1a5eb9d56c139e0,0x3966e1ab4926cf78042f069a3e4cbb669960933a483963c1a47f3529bec0eca0e0115e7962c212e45b6118f89fbd28f67176d812f62b8fbe86bd4dde2201f7e0,0x695d68f091c212decfc9d6fa983e040c7fb763e548d1f7c2f16c4857cebabc4245297bd12e77a37c95fb7c88aca3821395f9c7c9d4d756ef43a0c9ccf0cf11dced04b6fae9eff257efb16c363e0,0x9f1e1a0c9298c6687a42a950a1750d80b7370330ef8c13f89a856cc79b8621de1ec476f5ec347de81cf21d5928c1142242a98fd627e296d7039357a309557c50360,0x2784992896a93ab6957b3810c526ea8887235c9bf487bb3c53ca7108215c02f2ae97d9320f742971972d0c76c9f8323c50b60,0x203d1c0179dad005fbea8486b2acaace72f2c23bd49ed4701aafe9dbb61e50a984293e4c3b9302e983f6f52d89811b47f198afe3a08bde4a2b38af46cd6f2d63bb4c1d1b051360,0x327b35ae5328baeb0fd0e17c74d76c236eff7787c4abadebffdbe2048b7fdac1ce099ce8cd729e8a0d95940381472e5271ef2d321a043781064fa5f171a0ac785e2668dba0f87de20,0x2b267bc2827b5f694a5bafd6026e43e513d152f0e5a10fcb8e173f932c7deb4f7b0458a02c0a028e8f6fedda0e72a3a5bf13e4068a8983e85f42f1ca94020b1d10c18f6e352bd3b484ba0,0x7dbd49a12a0962c4ecbcfca0a2b672aee1c77c2f3361a5a704be82634cba48f8d40387c0e73aef7219cbdbfa315b9323cbe421c3131e19ad185a9c77e90c005f4289776b11c15a8ef32648ae20,0xdd446ee25e52bad19a2c9a83d7722e84c9f7175421456719ae9054a78cd1d81377448ef6aadad4ef102b56915c9719e249d20edebda2c35e22738273d355522086c438974f63a3215d950c94a60,0x6cf12d12fa7dbffebf72e648e31c4a2ddf912657c11929d60bd76092979c5f1a978c7719c10a9b6d0fe52636b1ea304977854058ffe8635d95828be23527b22307e8c33059c9ab60,0xa82c9e571e633866bd5544c5968764f4ae9ed2aff1048b19fb4f0d80e45f337bbac419a8b32c8fe9883b483bdb303063ef89257accfe27693724609e398e7c99c2f4331abe96516230a1720,0xc3025b0b90aaf5368b8693086ac8ddb198151ad7dfcb3464df57f3acbea6da62db55429a8e3ad7cf2ac43728461a05ce4e1c58a357acac2640392d9fff2e2ac0b59331bc3202b0fd1dfa2f8aa160,0x1b9264e38dd2b2807cbb48f6b0c4ddd9c5ba28592736af3e9e53624a19fc687b9a30635afcf18508fd4b1a27305a7b55196aff4f8f530f3c719014d83340bbf8312413962a8206e441218b65e0,0xefe5c4c415accb33069a987f983ead993ee4224e4bf3c7]⟩
private def e36:Entry:=⟨9,512,0,[0x3559f5f5b3207e34671f2796e07f569284640e8d8c4c75e3673c98539276d730cd4a7c384ab4cd7764e754275b6253a9bfb7d53dc0dc9120808ad947558acbff017ff58b80ea2344028a38feae91484c15ff12a40263004c00120,0x2d8bb9b06959ba3d8676d3d6f91b81a92096db35c4629306e71d5c6dbcfda8c09fb82f1887abcd2f93bdf37c277520e4c2a26fbe6d5a91d21cc44eed29d16c96f525325c3e90d70b5dbf164c27cfa8fca8c6b3207e381a4f9516c2d358405ea0,0x861c7950daf71e4bfb061eb4e26d1b80c1c471addd9fe6e1d706513722f741f7440d67ff178d97de9135e3b8d191412d151b308d5a6eb7c3a7d7f6a86e3706ffb69c04b2841ccbbbbfba024946d400ec9053250c255051c0be20,0x22977952f65fb37591344c72e51d834260fe300734b188a2885517910096ad882ebfbd9885010b45ca4e27ba7203996f22a77e74a527eba08593393d3e4f0a721f7004481fba0,0x261c1351bd72c44863007369e538a8f6d09b3e423ad31ac2abbdd50c243ce2912596d4a90b836c84114f3f45d3e57343841d5a60cbd927bfe591cbafa884c093584cf7ac246072a2fc203a0,0x830304ace85848c5073b9f53ff5f1e9824631aa8ce398b243653b62b9528495a5e5dbd644d20ee2f48da4cac79c2b9dd758dcaf435da436e609c8a0d5bf697ab1f78f6956d2bd5d1783f6fd1107a259e4bcae53e4988d4aa3b9d59838ea0,0x11afc0d2cb5201fafd4b90aa3d395ee1178f2cc192ec7299771ba0a6cf2edac99e68a42c4bd05fa5ce1841a338cf68277f95ae077b943f11c31ec2d570cdcb6cc74a5c65b61c299e860a8c115afe338f0eeea7f8879b9fcf9713174843e0,0x2559fcccf26797e931fdcf649cc75aa6a74a28514649f72b6e35b7353daf64beade474b0a2f9fa94b5e1f1ed1da1146a7c6bbf6c9a995dbf74e4e31206ca77eb0bb5f85d8fa347348e3c0b3a2437d337cc4f3982af1620a05883d08e420,0x7c56078aa87695c21aba90ce5dff5e3f468b1b0a3ac2ae333a5bdcb83905cdce136a97c99538b82f9a92a46c8dfc9a1782ef2f8e8f63f0e86d46e1dc18b7d21bca9782bd2f475b5aedc98552247fc45994e64f6c331cd6e24c1bc9aba0,0x31ffbf4f14a8456a77f3468219b281d91b042a6948ab0012143bca7ff49494ee910b01d587c3e474b018af47212b658004b943c8a250fe27a4b78253b7e520a5a163b500360e1ab6aefe653743de11ce2f6c607a8556fa0380acf20,0x422611cf49ae9825cc116b2fedace4c144e0bcf05]⟩
private def e37:Entry:=⟨9,512,0,[0x3c1783366458fddefcc702c1aca0969eead04cbc061714ce3a41079bbce97870e1b22a41b201368087f958a5990d8aedab09de811a3bf754baa2408ae9e910b7b846b55ffb45611909d7f39ea1cc00060,0x41a34df6693698e5e9f40efcce147d81c11f84ecbe457cad9ed8c02e6bd4553467e03fe4928d03cb0a1806947c3e3916b98ed293ab56aabbbc4a68482562440db75ee4d20b2af35a4572e2112009b60,0x2a795ba112e695443dfcc782b0ea2203710ee70d491bdbc7c0a43d976ce002e4ff2465c731e0a57c17b4251813f8beabea3c3a327961d907d3fc05ba1feed8492bb198aaf02412b3118c7a53d81ae5ed1040d0e0,0x209eb26f4c4f748291d04f123484a42363425daed3a1ad0432d130ac38217644874dbab0819b147284d10a259a01d7341115ee687b92ab2d58c0a985ed968b3ddda0c018013ea0,0xac56836798aac76623fce0bd501cbc69ca43012dcf9d995645c087c1c2dab5d61b508f7f1f04068a65d59125758c70bba968fcbdc77b83e076fffca82621418e922185ef3db421dcdd121c39435be0,0x1aaeef21d467d395cf371e8778124946aba7f3646205cb217480a1e6a0495f5b7a89aa05dae4976f898a2779cb8f45fd933dc9dfc8570a5864209a542fd905f51dd5443a960,0x25d873187160b5ff43a03efcd2c5ff44be9b0951e4eedf113967a6ec6aeec1a2d977626c5d699349c40001892436f5313c0fd3b864dfa44b514051aa0,0x672787acce8fce39b3eda31fc7843e10eac02993471b295db7d761f9f66f256ed154eb7a657fc7cef9e44a342ac6f52e2b2bf695e451fd140522a0,0x5980729c659d971465412d8be4d2390d8f40b4e2bf4e6c35a609b6833543a4edad9f8e02ccc5ee31be5995222108724fd5fb49e0e3c166482d752722dacdc46f88f5375507c9a0,0x36266aeb7ab42d302ba9764de6a7c19fcb74f762ffa1cf3754c8e1f218ed7652465f1fc9b08284abb652922c1729e82975a1943ac813358fd5a460b177272b3a09a45c07b8c409a7811d4945e11084360,0x40ef7c14d067aac627512ad9fafe0aa437a9f6ee6bb71bc1e5b8f223e77bf05a1c914590b284fb4624b2caad0640e5235e140b36a9836fec22bd98b815f10e0b08af60,0x12631771c41e809630dcf72baafe1855785476755a6cc2986e3dccfc72127e7260980ec83f8329a13c30cb6a749829e8669710804e86a0195ee779f2deaab92d8b52ea72848eda0,0x1030bcc287f94a5a669c836da69b7d1fadf3ae06e921308ca0f2a2627af8ffcb95aed170e90e099d4fd043618416da1d660f378c4310b0aa7f5d62e1576e5b9c684f99f9a43e2a34094f20,0x426b1df8ae164a6af633f10dbb08ff928c1a938e0c0d74be9033a3807ef3f7c3db76551497ed0d36ae09cce5bba1012056853e4cc5933862466429103286a50e917eea90f002449a3d89d0e0,0x1124feab52ef3253a54ed4e3c08ca05877f2660757f4b80f02cba3bfa9db48f979d28c503f71c9004b292b5ac941da7d187df9d6cda47f6f3ca55dd88c67b018118dfdbbc173e8a52e0,0xd00d45a313b751230a1f6475e675eadf0062ddac98b8e0fd4bd6d3105e85bcf7948eaf08e29b2d224b56d71cdb06a010572622ac35d5fc3ebb734848abe21f7f6944bec152b978b8bf84edcb262be5dba194ad160,0x262268707ebd8f64fa846ca79ad2a2e043c59762b00f97da3b5521aedbf8cb803f99a52bae299233f111e99ffad6d648608c5acb9256]⟩
private def e38:Entry:=⟨9,512,0,[0xe3bd3e440b91bd3f33d4679e672cfeb283ba38dd15489e5733962ee33d4e7d33a432d964d27a797e242e7e873daed57c619d83929bcd21b3f3c10f39ad2dbd5e77d67de1e3434620b41ba570083670106638c00060,0xffbd6e477b5d5c54127352a68cd745b0682021d8281194bc169536d498d67730dc5727201a083c2c4882040981d04eb2bb4b9f123fd89ddc95fbb657f6cb5741fbff8e25c616e81af99e7317de7848009fe0,0x91e360f1233de4f5492cd72275d04f4d7159aaf3d8a84b22e27e02b5fe640e84f2b8a09747b09cb84690ea44b1269d4cdd2a0e80de9d949539ee63151d8da017f8b1ae82f40dd20,0xcdd932366adb774e1cd573d42424ba377a96b451486fee5cd9bd70a5e718bed4086215061d6aa6fcc891704fc21074f9edcfb7d3e3e322ecf4973173fd2bd18183c98bca007020ea0,0x62c7d5459971062f6255f6b7894bf49cffa04bc40467baeced4ba68464309f999fc812023f62244eaaf7720947fe2ea1ecdf7ec8d824edf71f217c03d67cd069b711666a75fb18dac712c97828e114cc35ee0,0x170d64ee23c81cb6d66c1074a595859b9924ec750afdad328771502086ba0d892be6fbd21e4f2d14b2aaac4d51f95a4bf8c7b79b4bab06a678bad3b03a9e0,0xb0b22b832b70483b4dd6f8bbf7a93eb9dafe9cb4d706955ad17546ac06e3951b53b97aa9bfae905836cd1991ee6769d7bb5e918cb77407006e833cf3f83e160,0x4756c28f00ac6b0ff8584382e2152540590632d66a2e5922b07cf93714a32edb9082ac2100520d4417fd72ed54d6bb462cc50f2c8da37efe9c8c8123506453220,0x17c823d24c65dddaaf43e58e9b6767770b123ace96387cb77dbcceafe15102870632ecd7bb50066a9136901b7f2c2dafc7546938853a20,0x7802ed4c4c6cce7df9068890cdb7a8ba61c32f508b4ca3229eed3fa46f5c9bc248304f7d983a78463b02b188dee6572a181f1ca52039a3af9b54b0246aa29de27054220,0x51d06a8d4bfa337d4be79035c9f6fc7c1c1f9030d3da3ceab829fa0eb6b0f6267266180f99c313ca35c55e2feab8e11c8773d5e9d8539abcf58cf9eb49c45b51047d860,0x725f52fe5774cab33f8f2701757daf4d61f8f10e90b4e46ded2e85e8744d485d50f7a71f0cb142a79a790dac10c1176f09f233716e7b956d925c5c9608a90cdcb1bad2c4018a9605c84860,0x17328f8fefe568cf689df840604fa6ee7dc254d264a0b8b7bfdb06758d0704d776a522515a541d59f37324f0f8808d27035d482722d2723c32ca1eda5591bba7d3874515e9cf485f485548b660,0x1d14246e40a3fdbc8b194293e9b1ccf54fbba0724cf7b9f2aed7ea8d90d34e579c6be589c3b4f102145030470366d999df3b5d11050e17b7b08b42d201a7c56caa037304b7ebcce5b4a893de0,0x2ff954106dc57d7c459ad5cf177af67653bd28f55d76805db5fe41f39b2a197983a87d3fc62edde75b7c71f441e1a4fc4e69401dbbf0c079cc48109b803a83b9c43d9f3ee4221855ac9abe0,0x2cd98579b4f1fb2bc19931cf169067b9261d86fc243f190d1e11c8ec439f14b782eb44956fcd3ea1d1e75f4065d6ab8dd2125a3afa7a56a3188942d08dfbc2d6260b4028a1060,0x2913576f09f952ab2941f840c4f15db2680aca3c1d6592afe8e9afe86a556bcfc0536222fcc3ab95dfa019e3f9d5a9871d8f7faa7fa8589fb40c367bbf1e8bae795ddb30394fca8820,0x4ed836e0c19c7725aa5d44514d58d066eb03f163df3c282b671fe2f92716dc03a4a4d5c8f1a4cc5593806e277f493a9603f2891fe8c92bb22d91ea3c185fe6bc2df9edc415739201437cafb20,0x2e50393cf015d2e3fc6c7f9d02e9400c3d7d4c2c801faca7dcfaefede4e0bb48d]⟩
private def e40:Entry:=⟨9,8,0,[0x4a46ee264b1bc7ca88ff173d7bbf6e449610b6b4140edd0971e4a7709811e6b95caf95e689a5cfd92be1eaf1e456fea5ebfbf05f92d450a0739b62a05dd23818190b34e000120,0x1c47a37295b5e8fe0fdc955d64e4dfea8989af01d267ba90afcdc8aac753bbbd06e6c32c174295926ea28e163b0ebb64bb449a57c10740a9e0,0x1e444a6c8a5114d23136d7bfedc59a32b2564624eab643efba276506de8b91445d1757975b42821620,0x21565cf58197d87159b2a68dfb5e2a440973224157d68f0ba5a1119b51c1518d4ec3f9d85d62a4dee51a61a3d4b8f2abac046ff0a43dbac27fe23d62fa11d1e96f8b8ca8c29cf84947d6ee1a8365a0,0x294d5ee4229e4b0df4599234729d3565e0de8a3125919739f8c4097ce9d96c6e25f29959bfd93ff36bf2156521ee7e51da452b963bbaa1d31d21ea290ede0cf123665b4857e0,0x1ac440392ef4a1f06b635f19839fc5548e8e38b4bf15ff1b009e17216aee281106d5d602c3a3920e68e57578511d8c49abd952727c4ad1664cc0c1c149d280ac893847e53bc1e323897260,0x15354d1512b32500c1a7403b2f85d4025bc9c24db5cfd7f295c89a581d8541541cf705ecdacff55df8b1ce498d15d79059e87f482c4ae944f5e87ce906a5c04c824fcafda0,0x48f06340d8c1802]⟩
private def e41:Entry:=⟨9,512,0,[0x18b1135542192de8f373b3330dc52421f216666083a9576581335a6e81f521a4a3eb98b34a203937dceb2c2dec0118ff8e95b265fa30d0c2a0c1832a0a56b39cef75a273af2ddfae3dcd6314ef173c8000a0,0x1997f2f7f2caa84c5cb1aeb33ef4c61669e38fdd1c6638d094febf0700ff4d0816b0720aadbf74fe3bdcae3f0834c4bea5d9a17dfadc955add222d361d354bc55969cb84612f359ad97008a6a2c9cb60e4027a0,0xfe8283b4d23387cc22256ab6e4313c27aecd5b8f0f4489ef4fe9f32094f42319d58174046f1b69a1bca58494975bac0af2189ff593c602be54c42a901d497abf8f4920f410f7af2e3014842a47528010ad02b19c0a760,0x93a2f7dd7560668f9c5f8aa5e948ec7ad318888ed51d30f0fc249385d34ac1f4e859182f775be918e16aab3d50763bae2f462edbd2d5ee1af44e1cff7de706a60e493aead5225580f5a0,0xd0d3c163918ac21ae388cf7eaf69000b8d797ff93ff2e5de4ab2aefcf996cfccfa049a7a1b635dea522fb55b1f8c8705f3b6a7f0a01fc1b7c93613bae5ea936464e0da9574e144424417598ef3b8357e0,0x5ef80692808ee7c02efd330a4f3d00a54930c2291611dd266cb8d0836e9a248bb3bd4a02096baa87a3e312804f2f2adcdfec8841e207ff8cfd04114a79a0f2121d9814f34e8f02437820,0x4547171e8b15ff1104f66ab93a380a4bf27f59a7cf3e7136fa92ca09113afdda14897d9527ee14753ed8d794f0559bae9b2006902c327a403d3c405a932c3e2e0,0x4fde64a5e0ad30c175556d6e89bb5f0923e55da1ac13e5b09b46da4a20f5dcc2a8588ec2d844951c953870998728420c3cf7782b1324129454d20,0xc508471802edac4caa509c5a17628bf7c358f03cda5ba342e0f694123516ce7eed59187b089c8a4d1b7e43db711bedfcf36a458e21426e83101d0d5c22bff3a455520,0x4bca7d0b4bc3c383ebc9c4565d2a7c9c54256a3cc629738c3bd6533b645df6f8336ea7d5538ace81dca47157d7e20c0fe88130224fe4d32aef3754135740c8b3a681e8fab257aa9e7dcea06173b84647cfe0,0x6132306d89187a20be3b57a6a35ef5f41a023432a0403fe5d313b9f0904f4d08a509e57fb3824507298f1504825d1e846240c03d7431241d426485c24ffde7653016d2345bb7a544fa666b6f8762bd3f4857e0,0x175ef99b143831a2719f098e54acd8e0b03d466ce97658f3df46a11cd10a1f993fa5a2c27802766aff90707cbf2f4966821c6df62566dc8def4c557adea111bc183039e774de59b5f4c7ebb947094660,0xa723acbdd9a4f487a853a8ea5bb68518e48dc0db40c4caa83f47b98fe9b82310325a145605a979cae120450481b07c1a6dfa9ad8cc0695bc7bb4bad67532810faa48beddae29b582c8cc0575b9b364697fd26db8138c9b020,0xdb96a6ab98814e45b4cc0872cddf3405d21be781051992f79edafc092bc9b08ecedbba6c4a8e9f90841a67840f64019a33803e4df9c2737eea4ee8df02906662e542592d1cce2678869c9c8642b3557412f324a91e0,0xea2ced816aded01af61c532b9042bbe8a18553c3e2c8377bf7ff7550cb70e53a2f57d57f114abbc7506206459ed48dc92c1d3e9a216df4dbf85c0d6b0b4f284bbda51e798615bfc126a3b0b5c1d]⟩
private def e44:Entry:=⟨9,512,0,[0x27e80d32d4aaed1f419025db8329b1a6a2431f94cfe9beddedff4e4c7c31514af3758de6625cf8bdd5eb4ddff6fea85c6bd41970e8dc9df7231df05dce36977ca98687b27fee1e7b26ccdfdd2b6c2c07000060,0x565baab8993a3463138e0165db80b9ada54ee5f769759b196d5efa7ee12619e8c8eee720e1c4d638603db4dc52d32a4b4cd0b36ee40c0a4fa2a077f35075ca664060992f39e37e3e115305486721180a0e0,0x74d44762a437bb72190463d81d37482208301e3e3f13842124a03cf9735c696b5a8eb5c02f6adb031aa8b621691c218ea03e89b27e2c0ff400af25c24c2e33e54548639470ec77b0778f1d87fd89e2640cfe0,0x1ed634b2ae5d5a4bd6d64fb6e8125d9ed3b7bba022f2e558c3886ae02911f0bbfe1baba37e81990537be6cd0a7396ae03e9a8a2fef11816f3b9db4e32412ea712822260,0x5a7d6314d20541417c4672c19f3d295796c2bc3a494035f5ca87a7e08471a1cc9e7a340ee7e6fa134ca0e2d01474d9470ebb471ba5051fe5d9ab6c0e3f7e7271a7cdc03f1a4fff9e626f3ca8a2386624a99f1a436120,0x9583a1e4d7db6c78a8ab04dac3128fcea42c0c808f50f7a9b4f4729b6f460eee4d68b19535bfb5e31ca1403e3dd3e011b4782486971fd61927cb480819d4ca0a43a9e0,0x9b3286c436a700d72a4dc00e6b6bb55ea86b81c02dc062045cbfcb9a4c9c4578c6cf14046c1beb69d2ec8ae54aaf92289057860d035a94023803e860,0x6a3f997d313c06ebe4a599520b125ddef38d5601a0c689f6141965314199c71edba863f385fdb601aa83aea8e42a24619a99f48ab69d5ed676e64d346a3948776a617a8f33c562e0,0x4281299bc6bfffcbaf5d35ea4396e51dc3a4cf01d158ba3b1ded530e58963fc703fe67a6844533105169c7cd3983b62e02a056ae0,0xd8208f9fc8d9abcc0fce6a9d9b78766d02cf54b8aa11a44f0cde76f47047246d8cf2b299c36fc6dba3a3f1f48e85ef2791f0b242f8572e0,0x18256ca51608f055b5b545946cb87815264c2ba910ccdcc021e383fb26e2c4d0fa2248036cff4d116ab0fc893f67fe15933a86ac6f5b69334cb7c099d41dc57ae0,0x8a07ffddd269528f4a1dd23ccdfb1179c8449dae464245c2fffde2f43b1a6325a385c70cb9621908c89351bacd6b9ed6d4772d982a028e2ed42dc261781754d3169de0ece84cbbb213c20c07ee60,0x7e75cea71dbd56c25fceb88eb933176fe831090fe303c556995ca3c04d8319d5c56b19ec9428e0c172d5d2d3ad4517fa104c9486289fb00492368f44d7c51e9cb566d34c868a0,0xf610752c9ace66606c374d846ff30a23ecdb3a490356c2b05efdbba6467119b0b83cc6c4c1295f145e171eab159bdd57dbafd3af6ccffd853e627b9d3ac64375a1d5b73c692e48e420,0x1e5ef3199c0e6df1493ed201529e2d2babcad04793d4a03cf21dcb8a024dd1c7f8c26af830be4eb6bd96ba3aabf9c9f7920fbb1f29b4ad9a75ed405c2bfa915a6d2ff5187490d094620,0x8ce9a1664a37e80646a918306a855405edf52d287300b5dd9a63e8945041e4f31226dd98e13fc6d30ab1bdbb40e3c09c9f49f0f4e0034965bcb3a4ecf5fab1c408bfcfbd9712949e520,0x8490b0a637a62c88815c7da210d9ad407c693462051250e3e28dd36f4d2c05e0d8aa6b394c6f696ca9577b0fd2a0bb6b470011d4b914f7510e0963f1d9cc1756a4bee7e7efc8d2f20c1e9b54054a5ce0,0xb4c7a65a0b497854d4c7315eb4389c8d2ab67d8a03c0f741320ff30c25cf9960c4518e0d91d405cfa94e2268c27a0e26d2abb3b7df863124529c43c46757f0ac3aad9a700a701257ea762524adea0,0x146202891448e002bcbd9e47d5da6fe03ffe37f1bcef982e0429f84892b353baebb9d4ca677cc2bb217d0329f7fa1d4fb4ab6151835b545c81fc9d49e448144f8b959b]⟩
private def e48:Entry:=⟨10,4,0,[0x19b745ad9e9c71eecbb6868bdd35a68e775c9903a7dd8ab9a636650435cc4615b5f3d955a52a2122ab0643ad5872aff3f45b400120,0x12a306c1c282199b0c485dfa6ec3e0b2b2da6e482358404061f68a42d6124b8ee6cdfb3694686db1f05ae3b1d0a06a1c00a660,0x25b4d18f25ca105076131c54e98cacce9c310f33640a35705303f7ee43950a78d771cf077da29a4612535a2be3862a8c5a231022920,0x2630a408d77409509e6ddbc1b17adb6407cc7ddd470d325b802d3e25c2b581030242ac01ba1d69bb6d701181005eb5c4af7d658ccb24084a60,0x6d26e696590b597b2a66768cff713578c3e1aeacef1b14fe646076ba779502c407b0d3b58502133179d093f76a00ab050862dc99be0,0x119653cee308940fd6382fe68ac4e921d1d9cc9fc58ff4e42d51effeb556ba79940e1e24bc6feaf530a9393d3d90d63df1f8afde0,0x10e5dc3bf8103fa3bfad37e7ee50adbfdef54273b4bd20b]⟩
private def e49:Entry:=⟨9,512,0,[0xb83b648fe58f4c1fcb814a912c716d665e86115d66e7effba896713fbc30afad18331ac9f8df13a0cdbae652b0b11b9adac3d5ea861937819283e9b7113e36070a85734d4a30696b63ec46735b725fd9414d9406400060,0x2f6e4faa5fa2d6132197be4a9f04685cbb0b0488968405fb4c067554ac5838d415d0e9c459567da4706ede7a2a2de0e2b6dcb4305acd99521c3311fd55a420378fa901673a0245d5522a28c09820,0x34c055f247b7781eb8077b15299aa18d3684f54bc5e8ff9283a8898475bee6be8708645340c63f0c9a6ea2f6ee067f1fd1e01732fcb4d7cd9aae3c01a01c02e1427c4a781bf5a9423a55880ace0,0xb8c090c64e66c86b16d9a7ad1887219cbc30932e9f89f981459bb71d3a32df332eb8fef3e0008cac75efeeb60ec377eeb449fde02c0e8bbaa096a3ac7a64a469da27a3bf0e4f2a01380f960,0xf91da1a6145fa3a4755123ae75e3594319508abbe5e28e926d806630e06ba53f3902de1c14aa4dd1e1c4afcba5b8d744688d05b3ce429d4b84cdf5e13ee33cf584503074888d901c98011c35ba0,0x808ca67db71f56bbec3c704fb3eb9748c01eb0291dc9cdab2c36f6a417c94c82b1fd40009f35fcd17e7501b7b8a4bb88596ac267ba39dee532171f5831ebdca63a9f9581cb0460d99a1deb1a8a0583a520,0xd1a30bf1cb72ae61bf5e09864c3749c1ce5b2712d8422ac2b017a789720ed3f424257bd3b47b77552adf7f1c394e8d7285d6c9aa19585b4e058320,0x667a68e18ff92fe54047b7b401edc7ee3aa3ea2855fd883320cd2fae2e942a5d050423035f4317122e2888f8c3b6be029e5e0778eddfa52822ed29c7ff34c58b20,0xb39e191b9afe0959fc2dff7ce3194ffb6ab87eb061afe1293c3c106379b6502b50c582609fddda1f55927bf38235f95ec47898b0df9d3b122ebc11d071f5ca882d948a0d123ab3d0736b7e58cdd958b2847d6a0,0x142690386bdcb4114966c58bf8377ec869ee94700a791d21805b07ebc5b5a065260467094da7b753669fdf51f1ffdc88a142f3d114521233e8a8b3e89c245e268090adf4fe2d07f6061c00f92b485c60,0x513a85babdefe04e378df70e5d3688e68e71b3e8cd98e6bb07c739334817636c8fd68958925fb0d60c385652b5382c2f6635cedb8f5a890e289668b1ea9dc38057b19cd8ba3485e2698e18893f20,0x40f741e7628c85f84d6e75e0031cdb19efab744aa93d0a4c1e5d450c825b71905587bdca976dce3ffab5f5b01e45c045d82a155f4b7e4d7b35b2940bdb47c417e37bc010bc9b260,0x3eed40fa214441902d5ba7b4ab7a5490e49bcc2d63d584ba8e988ca549be080d0e35a6971dd8e6ff7404acf2b07e7222b9896890a0a3dbde1c1ac7300d98f961a9f357d658f9a696c28f000a8920,0x460a2ee4cdd7122a37e71b6fc6c1a7b272aa5c3180551d566b0251de28493a899ec0df3b4e9a9621b991cd712875edf17e37bcd8ceff7333805b1db5c3bdd8799f8029c6f9bc78c9479e1e394b3f20,0x347f6f78445a16b15da4fb82c559e0b5fdbb771a1363c15f9a9e4c00674b09c33527da11cbc4cf]⟩
private def e50:Entry:=⟨9,512,0,[0x9f79c0f09af2694d0d5ab135ad8cd82207d6660c911d083eb9976dc8585df94ac5516872c865a3868d08339ad30d00cd6fb09cd9c16300dfda454f256ecd01ab9d022e555020cf1b53f055eb84761a3602f6274000a0,0xd42960af310bc8d41ef7c2d2ae61eefcdaf40b0df95d220c861cfda67e9687c1e3c70099d9392a068cd96f64bdfac9cd68a20f70cbc3f3998894320117c4b6781b9402dfd95de99dbeec8952f17c09d20,0xd89b8d25732340779fbd328e8a7a708d8e61c91bb1fa05bc33e0c3595b15bf8372363c05123587c2e01c993e6545408984255be00d7b1ebee2e567e03eb0b69ec97108aa06d2a23440b920,0x6230de1d01aec661a44dd5ba03cf527c6335bef093b445c1e4d45b6956d1f070c15279ab4b99ee4e9da82b9e3c4bb8bd00ce976ee4a53692ef8b3913a776ad1f6a0c4144a0,0x384127208979db2c75357400a58e55e416d1756d021c40aab42c635f8526c262f294652d57b89eab975ba43686f0a959c04fb04b40d514320be7ea6ddd69b411c561bd3d44b996214fd1ac361e0,0xb2386e74b288104466e3800af02fd6dd3a30df33adc2e46f586fed86f59ad0719f62e90dd97fda6ed8d6adf309615a5da0c1374d0b9d08e3b453300c6eb22b233ce33342c384a0,0x7b38ab85dccf98112d37aa8dd752bea5fa837c7f6d1479be12c6ddad264b26764fc9647a0cc4c303e0a630ca532c2acc6e0c84b07e3c6e7a48679c2b617ce84102c43cb1243c590a0,0xef35c5eceb2749a4ca072a85ac2e653bec49215e9710c0b5dc29c7b19a5a1c1b797d28e7222b8c147920773c33d7f0d825a1768e8f784b5cdcc0f0598a0,0x26f87c310e3dd72e429fc5d17b543ed7b22d617c9e0c83538dcdb452a60aa1b6861f6cc37937e1bd1dcd6f6f64f8ce7f9f14a70502c85a0a0,0xef2977f96dd59390681384aba5ab8082865880abeec16817a5054bff7c962e585177e756fcba1eba32cffaf538c79613e1e3addbaec9a15d84d2247dd75100bd6e34598843cc5a8a0,0x16667bf42f8d6254eaec0c20cca7f87482954a6e385ac59bbd6f0a403f19d4044b6110ebbcab77bc37c61e9578bdad05faa79ae07a3d31a2498007c67f808574d3b4df97d6fe148ad4b15aab80cc7f060,0xea24b2653617db1f744706f4eded63dcd35196afd45ebc44b44ca33c4ae24eb4d6b7778777a6854b58f7485972887b13cecdd8b811bf809aa67991c9b7129217b716db6ab1cdbd1ba8793edd0dd450874e0,0xd3a71660928035c130111708715a104592a3301e8e0bc8080de263b872e84b239a9d0e6155c046607e848d8adae5f32cb23b8bc6be1ca164ad3bed94aa9d9cf26e67e3153ea519e61e075f2c054e1d894920,0xa0c821488e751d154af023813180a7c201bbed879e098549d61cf56f0c24e8a0c27e3f9da83f989e6b00f2b9998ca791573e59a6a31a39c2f46f5acbb2976a1161effc609ef380583f0d23291213320a04a0,0x2ff72d8fc8558915029e5797206ae42bb29f8ee1a00db99c00bdd3591fab81ba9ce02ccefacbbe8916799eb168c9c66123eced05a7a40241a0aae319955865153de9b3afc90264a8aa0,0x129188003d564e9f31de81dbaa198932b5bfb8dcab2e7e9e084a46dd964bb990285d3eac9d69ac4b7e07bfda191e5d23b455c2229643c83280f61ab7c37c6d0354b2ceedfb4f053d1681a4059cb0620,0x2e0978a69aa5f859a5a5e38dc83b746be417979244852f2ece34211a81c8237c61fdb2e49bf7b778ba84ee25c99f3edd9983024a7482512ed73569020b7398]⟩
private def e52:Entry:=⟨9,131072,0,[0x1b7bc782f2fbc7c65db85f7b7570ea203fd7d44a27db5020aabeda1004ba6fbaa2073f185977eab5460618ebf02f269eeadb9165b2412998acf0c050b712f02c9a1986a5d44171319b91ee29cf348d6af4f40b45c832d6e092455fcdd14a85ca187a64e9bbb38310a2c2f6c35a16b3dd72b7d2390fb4d52337b3428000a0,0x10866dbf72b2f4a498a789dc2f4c10a77867e63bf1b2659f003f2e750aa65c2a7aa971eb3a7b404d5287e075ba17a38fde7734422cd26335b7f70b4049ca1d8e81b4ec864703fd96d71489013121258e2af3705820eda8982ca993278f4ab9539d40d078a1226c59c2abbe71daf9d9b2ed4aef31ec09d20,0x691c39eec40cd2f2a9672b7cf2429c2215b51d2bead947a5617b5e3b9b64435423fd6ecbf86cf7bee31ad5f571362ce638339ebd4dde546cd17742abf36440c213780c39a70aeabf1f85d5a9abc98b77e736a15c747b6724b59c86fd980def6f743d97a478b6728ba9fb0cdb0b0847f646aa98447d57c1c638dc79d4a5402c0be20,0x314f7893a6b05a3058c5c5c84f7feecce0e1f24254cf22d358b39c2a5602e2cf987a8585156675e9a7af4814555f9b1eb255d87c4fe392a0fccc30a72b58e685b71041629dd0d5790c036d8f72c07bc2327316a5de5b2b908eeeb3c1c25a1688a4822dcc2a7be40276fc4c2b8b1eeb0e7a606f210137e0,0x210a44e8354c50b442899e2541dd9bdc3f4d30ea63b27efa640ab8c28116142bc60cba96d3397cbd711a9b03db47c8761744f9aaa1ebc5e730dbe4dfc61d05ed57a0e959c13970f415594c387105a837f345b0ccf397f922c2b20f53ce967cd6bea4c8eb46742cffe0d679734dad0493240e0a5628d6978c802c367e0,0xc29e338d4cbcaafc1c20bf8931af7da66cba4d1dcde564b3470001a71b572ae059b08f026c0443250d0d72ecef74db177780235d0905a43d78117ac39e0d92fbb495c0d15bb03c5247623b0ed65d8d1f12220bf51f7315733b3d49f2c4d453843fbe88c18c629169756d944e0e5961fef25d6289e20a67645519321c83ada0,0x7501095d3c50b9e24f2c9f0d91331ec8a006978b3305003ba0b8747b87750b77fe329c41ac8d5a9fd24c24a4367aa50c317454d00de9deff18ba68493781739db723e0e3a5807e42473df99bf2cc5014959172525ebb24c9deb8c70ef5ddc0d4461931dd6422e53305aae0,0xcaa884ad814d9cbd0f6b606ee5238d17a068c062cd104d77b1b3cc7f1d66115dab506eac225b1abfaae3567ff1053f953312464e06749d9907c08e383a3564f347c9e5b293da82fb36c9c7920db8ba6e51cef1a2ccc469680b84d7cc64571756f03a4173a913457514be76613f2f64645b2e0,0x232c27316c13b461a83258c3d065ca58e1a6e49d7927a0934b1bac49f701fa9b67ba1619db359c9b3216e432272e3a2f47b35e087be7a132878d4cf0f36c40bdb9ac78d2ca255539f4308d38fc299812cdd939590570efe32032a2f6790247d98b041b88fbc88e813b85bae0,0x13cfee8080ba7e6f3a4675b53a98763d206dd7da5ef6cd505e887b55c35a00c006bc592c4153e91a5880d95315c43458acba2b3c2401c774162f7f4bca52d1ccb8a86128759eec46d37bbd53341ce3263cb6e5a1e9c2a8fa1e315bd19b521d8a4bc94f040665205c2e0,0xf00eb1c33b947d005bdfb0e6f7485ead7c1f349032674cb7160c11277e3c4c611aae6d6831e333a93d1a776208b43032310477b63213b66b4e53bcde6ef1dd639d6b3dca0472a47ac5318f6182b9fd096f713d2b82cd502d0dd61c2b266ef4284c8d99098b50f226c1ba11430268664f05cae0,0x2da85c3117de02192927ada5cd0fc91a91ab44e828ff140794039d94f965605d1377725074398acd8c03531ec54fd81772697d99009df03663dcac8a23d4517bbb73e0be263c30d7d86e34b15d019455c4483b83fce5d42ffe48aae2cabea6ad546dec04f0e43e9940937992f47b88eb028f81e48673384ec1847e4a0,0x22e041cdce5aa036268ad64140e4072567213813d8cebd76c0b75d3531a5847f553f909f37f48ca1e945211e6225531e810aa8e23c86fe84716ad3199e4a1c1f104d8c28737951c1865aad0846f5ff1ca4914f13dead1135240a9dbc7efbac1657d61e2bdc0b073606d900ab4d06d029b6e108fa4920a78e61c1c486f20,0xa537517a4a7263a7fd776cefbfd6858f378148786317a595dde189fdcee5251721299fccc04ff162fff22fb37e8d7b41e88c4140507c6188cf0c621a811ca2e945d7fab31599e4fcc5c6d6ee0c97a766f1c9b24ee9b216c8aa491f665c07c60f5b9004c858d73e0d64cbf471c847b8c46fb1a835f3ddb96df2e093de0,0x8e2440ce47f8c2315d9102ef289f925aded64c6a89cec9cd996572281d7ac75d2a91b1cf7bea26587563284a46187e12e089b49426efa0d02a58cf562e2f662da0470d8852fccd7cb94dc10c700b342512cf470075257a1c4a43fd3543432c9d9f76f2cfdbe5ae90a579cd253b17950e23484824d180142c9ab60,0x7c9233f8045191d7bc7eb301b6eacc81da6882c027c7a90230addaf75042a134ac7c7ef80bc435028510398e109fc32bf088c65f43b2943bad541b38ac43b13c7a1a6a3b45ab03f1041f339c56c22d5e4981bcee18884e1235da1713b10967d3c8a515831b8aac373800d0829e3fc7a4f12e796a22c62cca1f60,0x11c1fa08a26340018008f208613b2f75a568a35633a305708010d088788ae7c252733718be189c373857981db64d62d6ed0db391ecd468d0f2448cb218b57a73c593b42ee1e691ef704085e8109a3c6e334d401ebee8a29d34784f906ea58c6297bced5396030cf321299e1af1b5f83e93dbd36279dcf9d53f9250a9ae0,0x15bea38827203e783b9135adc5b48e7ae92274cfe5610a1319b055adea10bfff513cfd7c00029bbb76505c74c4806f84ce87d693a6789b5db7401505aefd5113e2461c31c918dcec51c8831cf61726782901f1b3c9ce801400977c6e95c676d39417869b69395dcc5f6a716a64141baf915da7621ca0494b4860,0x4babed885fdd3ecc19f899eb61821fcf9e32245469307c983670591f74332755fc8b832730364ac378684f42d80ad5e7ea3f0f1f9739e5d67ca385c526ce8c0230950a0468ad783844ef60f50e68ef355b81260b620e8846eebb10f8776beb54691de49cbae1a]⟩
private def e65:Entry:=⟨9,2048,0,[0x12d189bf579d26cfeafea09b007c28595ff0ef54097850443dbd3083321ae5632c31f77683ece51ad67140a84e3538383c161cddc53371e2d8ba872a2860d11ccdaf782df3495739481f52116b8e31dbe41ea919e1da8210e52b02d4431c24b22e6324b0026700d4000e0,0x19e25445cadd24be32ed2b8b71834ec9efd9b8916eedd371a02a5ca389b1d44b65c4058f50ee42aa34e608bfd3ba33b94b349a6fa34f287e332dac9aee641b866a10d0d66ccc476c521f7860f2131fcae8368b6481fc3600ebc84044698d4f7a797e6e759c0a9a0,0x3a2d71d5a170e54cbb6959da9d50a3e18e79689ea5e72482529ed47040df45ef8b25782824dbe92079c74bc6dfea544e10b6be9596f4ddb58574197c2ee4cb63cb4b2a734c188eb63bd428423c23260,0x13b66f6c54270120d134f5062f93953047a3a8b0afa5ce42e4c38bbc2937e1bcf347a6f419cd0e7fe929a692c063308b1627a27b323445f9718fbc2c0ca10e844be5ecc34dbc6ad353f1616b682b15792509ab7fa5bd18f393dc0d8ba3c1a243b8e34b835660,0xb0a3e6b9ed471e9560f3dcf0429795e09c1a28258ce2949b2caaf1e6817a5b24434b4c9cbef9df235b60e905e76b96603096f56beae0d4092ad5c7fade12850a65e2fba28a6f5f98683204fc68336903c67bbf0134f12f6be411cd343f1d85cde0,0x974ae944f591fd9fee74dbf5a467856ac1943e439d9510415e0a7aaea408b06e33b971ac67573260e5ebee14688b533d1278d7d16519d139e3e16acedf5dfed42358fbc3ab225371da734ca7d9a87921191bacf5ec4f72c938f11bb9f6edf9d62d081da0,0x1319257063f3dad20835e317223dbea8e7f2bad1fa12f0ea7e1a22e6fab37bbafd8ed62dcc8523afcd304b5d2796cc12a14d569961d10aee196246e5b8af212d87b736d924e0ad31706e564f87618456e2eee7cc58a46b24c4fee21616202fac638132c92220,0xdb2861c99a81c6c584356641daef4df3bce74548a4d2a6a0919da867143998dce25e328189664029d039075ce0ac6a0f8ba07b96a98c58930925c99d72c03411458a7a10b2cdfb427422dc3cd27b58aa1c08b7a4ca456fa9f2ab6f1f48bc58cbe5166534a1a20,0x7df736b7b4fe6fc825149861c828922aee2ce0b2046d2f7dd07d354d016ae1ee93711c75de87fa92389ef730b607f6225301ea78cafa7c3ca2c70bffed7e1975f59bfff8c851a67fa90a8e3d4b5217]⟩
private def e66:Entry:=⟨9,512,0,[0xa8ba210869170b0b8871450441009afd09043ecfb5129e0ee1ab1399f99909b083a03d9deda10483979a69ab4217f0c0aa212f90dabbded8ef74296e053fa13c00a43cd8935f8676f9c278d97c7229fb70c7f310009a0,0x137bfcea397c5ef3237be2380d757105244dd19f2ba9b7f66b8dc50a64bbf10e1eba4d282d29a545cff80cbc505990a35c05002c1bf2028c59ba80154107030eab2180667f5b57dd9231e0f8c1cab9136ea44c760024097e0,0x385c9a5afaa641854254f38b3832be5b9b18539a9e581ed8327dbb1b7bbd67938763fad5cfc55d7ce4f90d8ccf3d91ad0de78fdcbd601d95054196943ac202c039acdf29d7485018148e0,0x2571df848125e2d607596381a9c8eb4398bd647b446b6d01f075c2bce44dc0cce032d5cc830d2e1e72151e8f499333783737226cac7e59d6c33df66864bf1736bb66cb330241a0,0xc67af4f47f5e8fa683bd97f18369c578e262180317b5b075fde90b4d2922b3d87643e476007da0766ffce67bc8b90e76d44d875b071c7f82054e7eda4e5b1fb7ab0db0f2ee61256f849840cc7e61536faef1c654f790dc365e0,0x115235b76cf54e1b2d5f4a0ffb0b933e531ebb5028dcb477e8101435fc54c23f511efeb38c3de36dbef390c684bf7bf23fc0e5f0728171c646c2c1f0a79b79fe86e6bc61b5e0aaceef193e99963085d260,0x2c2eead376210de8ba608c7b7e94b4b764a1ccf5d47fdc220c699fd56c9bba386024bf4d6b5dfff5058c584e9f8930fa4639e9be1bb3c5b8ae2953e4125d622febe6b2172479bc453f1b027613187ec9e147dce05d50c82060,0xddda553ddfdb600ec7b1bd889c742c81b68df158eb89b017569cbf52d276e0a3609ece4c936a287babe1e25c401c63fef158f90de7d4089cd3e420fd64c409dc2f1c0c5ccef686ae25794d7cff7a9bbaa10d3ec923a0,0x10a9692e6a73b01d7974ca71f0c9380a9573edab3fef0bf2913433bc1035c654080da123ba2c1c5a1c83e93113424431eae463e0c91645d193cd0c1c9beb31d7098808757b3480a7eba9b557e31eda52cb0a0604c9efa0,0x15243733eb7b7e32da07376bf9ffebff916e275209dd4e21eb43b3feed522b775480b4660316aa7edb0b2cf308b84d0c5d58684f3fcd2b90fe8b6ef71ba856f2e49887349081e7301d420fcb37b43e3e6292f40d4229cae460,0xd4309c39405f7c227a9471becc63270bf0c5]⟩
private def e67:Entry:=⟨9,128,0,[0x6700b572342b1300a5953147339926dc372b28d0c04de3eb80baa983fde666e7b61ebb3bc403c1ffc0d7c629580a44e80367a4972181a4050aeb726598dc1c6615ddaacf471b987c99e9fad4bcc278d33589258000a0,0x87a10191a60bfea7af87670557800b65556ca5045855c5348a8e680d335547eb77cc69e0cab88b3e315097003704137bc63fa4a8911b4279d69d21b96f1a6d815904670418a011ad637a170028097e0,0x7ba6406761971ceb4fb2263ef2f82e2f8700f2aac7a7acd4264e502505a8b691003caf0b8b4822267e7eb7c4d332280fc8e9b3eaad78a260f3968436d0d4a49c1a1d4fe6b69049ce83000b920,0x866c763cc31e738bc464eb262e83e2f275335161040993d4ca1bcd15442cb962d4badcc6fc0bf1e22b4c04e17b9039bfd1b0b4d837338138a0,0x14fdaa617d01c28cfa7c7ae7067cf524301d88c3f6f18ecef93567f28c600619ad07eadcce498d7553fbdf76ec7f758a52c4e9ab4e2d0e19982e34e203c253b893372908297a72cc24d60,0x8cfecaee75f1be75a30c84ed3652dd3d956d96c5fb23542433f141c560ef005445ba7370f3a4d8808b132f077b8b3fed803b359d3ff0322daf4fb48594895fff5a036e60,0x120bab1250b273022a66fe6eaee3bb069069c45ea0d3679acd7d954656b622165c38dfe139e98baf658ae51333ff56e5885d560,0x20fc2cf50177ed832582f5ccc553608cba0b120c617e10a8cd8ed084327f8343c1fa51bdea3d9378911564d2d5e8ee336d7b0b8c601abe7a923bb79e1cfceb96815c7f7a91bb0fd227ddfbb9efcab7f795285dd60,0x3d24352b4a5b315bcd3b6bf6d476bbad686ed6fecacc159192284cc5c24f25427e0628dd36b226759760da4ef2441d3105460f070aef7b3accd8a69907340d5080c79d241c1239f2405293aba25c822e0,0xb0e79fe258786e9b2525b8859641e0b000364c4381de726caa91eb096d644e358ddc4073fbd5a064b08c0c8f6a9cc6d3b70ba586f5f7338d9806b9579fb96b7c94f26c9fe062cb20bb8932c866a0,0x11c6bbfd961bfdb2ff792701cd83a162f0d74e1d8ce7c14ad6832ae36feed0d33525845f612a93dd2de593e5a579d5223cd4316cd67d0eeb305e7ddb6ca7ac16ccba4be57231b5c9861fff67137580aa222a2d221c92420,0x60d2f3d92fd31c6299ff326f55deb08725a9ba6bb447e1b6add4e5ea20dc4869d1c0aced9ffd924c6d6c241a3fa6eb7ee2b8566ffeef436668d3b77e0d4c608634db3ccd10f3b5a59a7d922e4ed09c989a0,0x2b47fa07deff53f2f2c25212db325c3d387bad68f730a3322b013334e554c82c137492255f460041d50bbe8a8034352a693fecc67451481a847f796c81c8d2034a09a0,0xf0a7e7ec43200402b8e2e4691b418de66bed81fe7d3e33d4cedafe97f261e7b1a3f15a33e7a755638fda0d5afd7b5fea2a06dc79737306d1015cfe46dfad3ce93cfb2273dc9e38196aa41646a598a9660,0x9b435cd6ee81809ac9f04aed2111156fff968a9ba01791a8cb5bc73cd965c76cb77fcc75f74cb13b77a7db265be51f6035395f9f634aaa901244dbf84a4cbc8436d41f73c249a55987ce651cffb652e44088b4360,0x19a67092c42920cdad9fdf8854036a241aa042e066226e7d6c5c358d724acca8de6c62fca925fe85adee346b6e40a644cfd4f0bda52]⟩
private def e68:Entry:=⟨9,512,0,[0x4a0a2adbd6e1e262e4ec2d76c790a75276abb01b8d834cfafe154dab2cd933449248f26136ade39359518c4e34c3580f9ee66c3fdd9694c9bca5dd88f5b02b32abf600d117544fa5e6c6ddfbd80002c76cf985272debc4f040a0000e0,0x7ffbfe54c74bdaff1deecafe536fe1866e34dc56834c2bedcea143820ea16250b1ba9e2a3feafbfc4b1d51046e7a2a965312f30d4f1e53d86519ef789aa3a7a2c94eece4b8a3cbbae5a28e1c86a313482d9999573203be489a641c40b860,0x414e8e88489b032102d4c4df8adc0b1ed7431bb7953a6e90e2a288c7cd1ad38eb2b33c4fc29500b735487cba0c31f8cc7bb6ada7a6dcd9eb024a55d5e1bf48c8e724824fe0,0x254454aaa36940f5c6fc05d68c39278dad3496c8605be7532ac2bc0755239e296e4d65e22fd5dacba6bdddf70b0a898be3d5c4316332353ce5bc519405d1db36e41b053a524257e0,0x20b2ba7663c0ed4e11fb4bf0a760ed482d0f16f6d512176a51bdb9928b1b3823b272b10669ae78f8bc2b87e811efaf899f69fa8a00d453554f7ba425610081dca467aa1dda73281d796ed8693cf94b913f76b64c44d1ed68a4c15435da0,0xf234bedf8af8b71b44d6504a52b73df7fd789db22549d06a15fe0abd047fd3666dd404dd45a763a0436b1f9dba619ff79f3da7ca19545c2419969b3492cf95c191580cf15c1cf3cf6874b4f5a98016454545e060,0x2555ee7137809d82e08be8e8d656e18d06bedad4c6d89b36d14041113bac666e209ea24ee4c39ef6f6bbe2c09a57a5c864b4120e8d762be9f3a0a67d0af65b992ac8f86856f6a2a70c599b2453c9315e507ea8806e4c1a8845e0,0x176f07d66de500c25ddc19658ef981edaeb9c186bfc034a7437a76cab14b244407d9deaf1d149b0ec9a077453c350a4dd0403db64d5974afd28ef393fc2e5fe32119420729c49c5b00b99fa626e8940acc1d858f7348493de0,0x215fe3142f519e171ab9a54fbfb1c3c3f89ebeaa3bda40f99442389fd09320eb74a7bd94805fb3912580d429a6ee5fd08e6240093524b23cb07a6d30b2df2763544daf401a5ea0dda32dfc122523fb8b79e6eb90464e0d6ff94cc9d6a0,0x35a4ee2b44d09932f11da3975b24069e4decfb93390e5edfe08a939e371a9cb12ef2e6ee3f58c584d175d410409c0426d98f64493ae70a522788ddd4b1ddb594a2b98ccd57604dccefa3af341cebbe550267af433e0ac4e0,0x29913aac91df0d3cfa1be55bafc4f149ce4c5653aa821e238f61901b60ffbaa4e32b0553c4ee3ed16cc52e48c6628bea5a8baa90]⟩
private def e69:Entry:=⟨9,128,0,[0x78d5c5ea28efc2cde77cc0d71e52a543b996b2ca499bd90170d45d6a16ff800927103a317f021b4dc6e7ba459fb3024618b70253d907468cbb16208b4365878b2fa1acf7ff4f993f1777131aa1e625626fef25eeacf34c00060,0xbbd00d7d91875f9cf6e9310bc192a188a5ee3565d785b094dc6b253c7541640ac5efa3ea7ff38941eef1212e89fc0098f147696183c82d1e320886c751c4c67b9445693ca553cc329009ce0,0xf43c1f065dba615026100714086d182c20d9be733ca389144cc521a87d8b0176420137a8f820fdec46c1b3aac1791e9100c9172fcc2dc698683d11fea94880bee0,0x3bc22b08ffdbb8447ab3c670ff52cf1dacc60cf403391321789ac293bf1ad8e403a52a7048ec0fa8f93e7f7013089bdc35e01914710e9758dd31014de0,0x360d3ce5522793b87f1ac3e458276b33eb2620a7a49321099f29f12dde944d62062e6724d23a5317f6b5afc295df1c2f9f950f5b19253bc2610dfbd314abcea4ae31d529c21567cf54ddf5d9c56835be0,0x89c08d8143d0532c52b7cb63b410bffca8075af356d8ab1120f38b179dee4d28351d50ab22d420e7dc8e4ba956e410403a8a0,0x252ecfa3d146373a289a9548ec244b15c74c2853db40a3e039d30fe8f1a02ff71687623015d239257d2c97be7a55a87f6934185e460,0x423f1fce6699f472be090aa7784b36f6ac1b8aa0052e35e9d265fbe60e983c3501a11bf185195eb16a37647959835930a0b48dfbd0aedecccb781168c3abb9e3f0fb52008175247cea0,0x230710910f0012c6dbd43998bdf1916b6d5f7e4f99fec78ffa8004e265076985b015a58b83c29a75ac85bd5dbb8de1fd524b5ae217b7b9ca28f47a4f716bf5d527961555e6311d84a844c845e0,0x2dea444f936b36706da17594279491074837da244a66a3d87b443417916bd412f80409f5515068921bafdfd06caac7bcb1aa23264073fcaa98a5327c552cf2c9be38546634ecd83503abe949a9659d11a0d49369fb8962308e660,0x412e386f3b397f961d2a82f1d7b0d0b246000a278fc1ad62595690effec2f9a6e5557d2194ecee09a70120213c75f1ec7de3346f49c1edb9444777001aee0bbc244f11e20f79ee6b68efcb5258c9a4e0,0x43d0b8b1e388e1e9d99733eb7057ab11c4e6322d4f6f570868944469a198be1fb8c3db6cc855014e2d5c5b6db70d5762c8418693a27d396768560322844941da2d93dc8566749e0c892a3802308a77a0,0x5ba9d1bc93fec3fc8fb13bc62b324faec42c43fad9ef358c6f9ecfbd5b11293e232c29c16104ec7bf1240f951d248f08f3fec8e2d9252297ccdbd45a7b83f822811d5a1169de43807743ecc30a45200b16e0,0x2fd22a62774c242122aea36ce5f1310b5664473c5138bf7c8]⟩
private def e70:Entry:=⟨9,128,0,[0x6f3b6ae6027d9eee8e3b1456fd375c752c6e6ab148ccb206266de23e786d5ba9c71cedb1403bc4b29ce997f0b55c8b84430ca7665a0516a3e41cd297f767c31af25a700bbf2a68e7054000a0,0x160b38cb02220a2aff1787ac50f965a53c67b8c531d494da3b07e8e133cf46f9acb358c86dff789f096fc818357fa3d787fe67059db687a812fe22b2ad356fe461f376c895a92b757c09960,0x527a2602c96755374d5a4808684c2fb36e5fc9b8289f97f8261ba9c8e3fbbf9ea6330a5d2722ce41c51a202bf31b52235e03463ada74be872f3ea9557793745f8d1232d1290d40ea20,0x1bef190cbfb32b14c7b5ca5d824e3d044a9cf0cc1d8722cdf510191f3f82697d223f644c4e7af7a3daa2a173c91fd8b6d00d87e14f7f4791ae20d3e026460,0x77f6e035522067d17181946630690ff8c626f98bd46e1cf924f963e6b9d5d809011ce7f5f87c84f5d0152eb45efca73b3626b9cd797a21534e308684df377f8745aba64d74995e0f035fe0,0xbf842bf80f4854333faa23683ae9c29fcd9b9b6cfeaf672816ce039f2bfedb662d146406bc52ebc1af4d9aa58e8a14944b535ce626a789da8108c3c560,0xc958cffdb3f9d1600e12e15c9dfd48c2be7dd241e56cbd2a61569608c935ab1641ced3397529c62682e05ee20,0x9dec34b51b6c717822d6770030616d3b37188afe95ef9679249e02691b167d50bdd14e8336c7736fd66d31fca39a4964fbad9a3bb09713f0385f620,0x266c8174d43c80b909967066e97c1af37a550c7fe438f025932109eff9e456e352864d8650c65d9863a6ad54361ebc98a5ceb476c3db08d5342f679f9f41df74ee1447d6e0,0x307e037e7bf64d9874be988d180875e0f809e7424b55be72d78e803f6d9cb1d855de7ac59626a635d39ab52d4214e91db4c396a7a88211ad555a337b0b53896f34c84ca0,0x7bd15d6d0b522dde8ff2578e0ea5362befee2edb20be05380ae682724b7bd65695860e70fdf69890f72591662b469f656b77beecc722d31ce23db27795b8837f0409e5822922c8de60,0x12c18051dc2c42118c8521e2d1b737f2c9f468c01e4c1716593a4aa8b11a5d2e6cbddfa92f7bc34bfb55750f897028347a8fbca8b9c77511884e8718bf46c94b60,0xb81d292b9dd8baa1b24c5678a3e2d7c0aac9432610ee0a53d52af173ba4baf2777a0c145d3c4bb12ce423949882cf9771695dba34abfc6ced28989792fb0c14249eba0,0x2261dfd43713aaf525415ce623f86538b8c99096d15f4492ba53fd465b7dcfac308b7ff9ac0378dece0e4a0a987c0ee48360152774e31efb6e7a1482ac1008ca6420,0x3523f83be6a15cd53f1371a63c259441b8fdcd1eb9d6cb75c4d9397a534c92654495b7cdfc2f249d41f572d2af31c2f821db92d87eacc5fe9160617e3461a4402044acee0,0x74b50232eed589e60fb5e8486abb46b61f184c0f9c1474aa87bf6bd68bbc4c5e69b15c23e5b6a8dcbaf6471b7eeaa2fe6ad9cc7689a67b86204b6820,0x3e59899fc0f42aafd3b48973da35852b43aa464bee87]⟩
private def e72:Entry:=⟨10,128,0,[0xb4052974d8b26acffd0797a10ef61400ae25c3a965468c88b78363e5e174b901b8839edc6c454f17381c2e134df8dc4328b84cb855a63045ca590d4d8c524732cb0ab5951cb6b0cc020ac00820,0x16c84e2f8938776871a788486a7abe8d9ef3880232892a8c19e3ea625ff8868f12dba4ac6e6eac5afdaa8cc9e5884e87047e7e771990891e6de86ce9785d4f377c07009809ea0,0x375c5b81a2ee7e46812e40872a0aee360a2c4992dba19a0922a085a399eb4a0e8fac5e1e3485c500a1e7781741766a968c4c451b04c6d4c5791dd3b46c147eebb5f7f7b1d8cc42f32ec0faa0,0x28791b6fe23aafc8992eca5adebce05b5c5cf4a9bdf35374639eb9b21ba76f5ae91c5593be217546a2ca8487fe29314247832114aa8318426ba0,0x149f949103abc5c25930bea7bb69d8dd03a4fe00e5ca6d1be3acdc41536a185bd63bb02030ea1d03b20b8581dd0e7946bb28a29c16d03a8639a0e523519dd9111b00e24ad001d1309b3cc35620,0x23be7a7b5cfcad08e7c31cc3372901152fcc37e2d5a21d253dd095908e3372cf721ca24ab3e1b11f111e7c2473deb5a196f0f395bf6eb08971df4585bda5c8e6398b63547f0a0,0x1d5decc6c6274e13002916854f171c8a7bce234ca183a518bf3067f49e2a97fee0b05a87cda5a2197351fa28ed0f52e4d4d119597e95d768c4f52fd2419388f3bf6d07a14d5311308efa0,0x3f83ee284f37c561cd55fc9ed9166c3f638d07da9b05496e585d71c56099ccca43e54b22ad776f1139389e004beb8f1b370588c1f9974f39495b724d28041b4f736bc3364c4cf3f49ec60,0x318d431a3a0a63f4f28a61a98f8240a6ad42e7e8d68c85ab98bdd58e28517bd18487e62a866d2153b0b50cbccad460b65311ad4073ff758cfa9a64c1ff3c1f0997e95d0ca0687a0f75e93a4aa960,0x341f55bf2f1d2ca4f429c09ad7c9b3b67396919a6cc48da0d1a2b6c080506b576d9f2d1b5b24862974b88b521fe8a622dcbb116]⟩
private def e74:Entry:=⟨9,512,0,[0x5005215a1f0268cb2231283ad8202434a4fa17996db705ed4467e16f7b0b599b0ead9e8fd968cce881f62b54688a5dc8cc67b630d156b9404482244faa7726afb302da3dd468df6e88bea0cd0051d7efeccdc5b01368000a0,0x12c5bce7f19bc758d1eff0777e0e47bbbf7712045dbcbfd73e24ce2942d9a1581fe250b4b63034caaa9356a06c1faeb8da20f6a4d3e6c45b354a7f1e767f0348788c8ab3a1703c7e00e1eb4d9ab03e809ba0,0xe2b0d550a98c0c105ec3ab3524ed7ff9644b87d3065520e80daffba1c044382460965afc551d2fc78e2bcbbd2f87227cb992429dd779de4ec37791e111a2fb0c348577d9867fbe491400b360,0x14dea640f961a0b66f7d6a532603fcda274cc39c3fa4e78718172ce665d776fc16546ce9d8d75ae87df1b2d9c3b367ae304081ca6351ba00a54303ecdf1ba9e9c9e2ec66c4e1468113a0,0x1f49172625dd998266be880c9845824fae9956b14b1d75e1ef2b7d5432fd9d151933010b127e0a75530b8824e2a07aabb581984b537fd41bbadc96599d092ad37b0744e13685b72c5e3f186645035da0,0x1087b67113d07e55d1d8037de32f1f16608e1e995e7101048d1ca67bbb4e72da53bfc8e33bbd9044ab3c4c36f90d71a4ff6c64f6c159332caf03cf12be6b5f617e06a4cf54d40d0b445437ca0,0x70d360cc585f1af7db3fda826998c8b7b5be66f3d5fec9dd3f088e877a3f22c5b6d936743ce3f09cdbc9e07189947c6b5528cf3dbeea504cc485e07295805faa0,0x179387893fb7312864f8af54da711bcc3e97d8384a864fa91d55bf8e92b08a80fc0cbd4756f42798b7e1002c05c554d893053c602a0,0xa27387504c8abb8eb6e50d342d350014b3cd29751076b4a855c28b01aa3eaf3c01509dee9a9f09ee3ccb018f82ccf118ee1e822b7569b78a61ae2d8c993fa59881a3178e190a060aa0,0x160a96075cab7f2bd898d0687e8f40dd8d0bfbaa9da551eebc54852e022fc825b6f95ef48147d2013fab411abbd7358afa1a1972ba6fe4f79b0357a0d308404b611b37ac434b16ff1078a59374030841e0,0x4fa16a84aa491ded5a7b92e9d5e562eadbaa5d9bcb0b8b51e059c3d7c541176790c6458f39913f4b98b543d69cce9b90c93b291fdc9a0b98f9eedbb74b9a81264b48bea3748a0142fd3834432c870e0,0xde952d8ad77571dd3d52efb674d56370736c07733917bf0f31bc8fde495ffbf6eba41b5199f40b7ca5af211aad181d60deaa72801b4fb623816d4fd4a1beba0d8a44088d5c3cb56f832d121494660,0x1dce4e2702c2e1342264bae0035991d556290122cd44eb48be58b00b68a1fca26f2c01ab9bbb3a4d11844c2cb7164c9726fe7f9e6559b3ef17d004acb055bed15c5045c0044733efa3298a06a0,0x889d62d3711ddda53ac690893173f6544fad863802d7c0942dc5ebdfeed0bbba8429e51402b0ed7a21a6b18a36c70662f5ea7757057d256aca673efd621f45336d5cb51da9064ce82f5286454a8820,0x1dd34c1921d47eeb23c6ae47080854734c82a9c5f1e3a67c583d2fa6dc20f0a8bb650e36bbd3136e890bd1e1afc9cab6c7de5d262761040418aa2d9490193faa4ae6e0028d205fc9ab8d12db04200b16e0,0x242a81490cc64f656f250943dd4ecaa6734d7206f9ad9ff0a912a7ffc82dfd597a3fa9f78e893d946f3de2b5e961643b8baad3]⟩
private def e76:Entry:=⟨9,2048,0,[0x350b425b9da83aa0f695f9edb22e2f48612054c7d9f2c4732b737f16841af1ba24c8c3e957c0b1cf0b278dd9c0027d1eba05ac08147b3784ce5cb0b1520694b8a35b44cd654aba8b02a80453a31ec4556ea72e2e2f43000060,0x42a88076ce5cd7f21a8e043127da621a13256eecdddc958a51bf0ea685b2c7f1b7beaaa1ba7aa6c3efd8d3b4a70ce70030b745d185afa5acd1f64cc14f08425ad594b4cf26c5534a59301ea2ecc993cda985fec5369acc1cc416f15009e60,0x4c018bbe8f5e4f4e402c53b00206f95f0d4b7958eb03ab0c6e6d28ad665464e95f44b5bfcbad0f4a286eb77e1c648f2723d8e7d8c236fd6743583fdfbf243b3219b6ad03b1c6f18cc1b3289d8f2d82b2db842e4700718a9fd3dc0bc20,0x2700eb0beda60e3d1157c7bde8e02c1cac20bff61088ad73701ee8d11782df0233c09d10d7b9c9bd937c26ecf5ee59efd8a5fc5afd1f08301c9786037bff8466ced0ff5995d90587d3e92655b3702ea92f12435660,0x724d84b8ac4fb924630951004c9a29ad7188adad2d8147aca1bfe44a8db22d925d620fe3be048219fccd0741e178571e7ad0c257f2accbeb1234b9658a361ddd97e42eaf45b7085836f5a2c253064f686863e466918f940c37960,0x36823d025db94b382bb512c68f2c00c63554a3540d12ab7fffd6a5b0570bac35730e125e880aa7c6d8247e6e6d4df79247946a4770724d0c459e0f94c4f39b47148c88c319a4c16c5ffe6625c1f576ca487787a3a03d360,0x1db5e6875d4d4dc329a6a14884c6f4034aa11f706011d2946a2fe4ecb5e22986bd2d8db393de9e5ea7ce9bb45a6aa25246cd5349c64eef857b6de12196b3844329dceae5473b928daaf17a10c5617a51461060,0xc4ed23b4c886cf507f18faf4bf6d587b6e58b3951d95abca06e490ffb30632108e216707e9d4cbb59037c63a4e3f2015482f79881059e4ff4b489d06a9c7a65bb0a051b54c461860,0x2a9e52f73e12b5224354bbcad4809f83d29fac379d3e2e79a455b5afd3416b44066722a04869f8a6c9f2b1ece81dc4b23b14c589f3fef3044b1b35321ea44c62060,0x6b0c9a6f3485d28bb269f2a00387b6d22e9305a5ac0a3c9ccbe6839a8c3003bad8dac1e29f3152d22633b252bb05c2f9e90d42c6f437b3c750107442b59530d8c6c52b59fef887f57bf0214fe4c1bc62860,0x4b9f73971d3c6782c62cf788b83caa1c0027e8cf636aeabe11dcc28bfefa0ee2d56c90e52bfab9b9c670a2ba18909926e9aa2bbd242c52617acfd9ef732e29029ea821cf8760cc6e32b2d190e5269e727ca913ed42d084220,0x63c31de87975c4bd2115758f9b2ef5f8d03264d8b03cf41a9c17bdb12b57f8baededb01d4af124a1a2ebc9d1800fae75d4f2196b7e85cf53870e7ec723e06eca05897ef47f1034ea6902b3b309265d007250863a0,0x18078b0a7234392b27d010d23efa1328adabcc412699b7bcb8b4a78c772b798fcd433744940150c26276a5cf6ab8b4a11dfaf58d273c0e2f11be1ade3ea643f4cbc53dd8eae8cc7971a71b56bcafe8d8ce74ed1f1bc8caddb30b01719b5308f620,0x902f20c8404c0a80262748d312315c0e896395da3a795626254fbe0f6527df5e907a1fa13fbb8cf3e48d38c89aa699d4ae433b320f7f622950b47a6af06e625fc4d3b6c6b93407b4220bda43a44159160ebc2d293209a560,0x2f3b779dc5c2bb07392dcafed1ac9418d173b3962b475d709341a8c5fe7c1ca5eccb2d4db9c34376bb42ed6f1e2929b994fa131191e17b92021a8a539830cb8850e97251b9613a2852efc79f1f458a1b60,0x7d000039ebc08de463336a4b4658f44f6c06ac8065b4d7bfc7b76f7f1f11c2bd6483056b9cf814f171e2eb16577317c69a6dc3a69f79279bb37ec58ccb4eda1ad89d7fb225f41e6414ebd652de0aa59a8cfd41d5930d139aec33504a9ae0,0x3caf03d48b12cc7c1e0ea27b0340216e4ea431380068894b8739fc93a946f0a65c8895d677a68aab4dcfdf3dd38f801c68d53657fed03c16787b6fbf4c1777bc629d59e6489e7dec98a0631a485e59abb2da3223a0b4620,0x339da3ac93bb1eedeee252960ef5cbbf910eea6d7b24c5f8e1554c356f149b83416bbb538bc58b]⟩
private def e80:Entry:=⟨11,4,0,[0x3a93d4b56dca5019ced5b601924a13fd270895ada0dfb5e3d58079a3dd05df6a853837d363d352e3e9ea479d49abcae1c703000120,0x1289c94f362a7189073fedc0371987dbb825e7d9bb9f7c5d0cd8fa4724417b6ab0b643c7246b4ae720c0ce63933c00eaa0,0x2528d9401c835c0aff17b7b584ba425b4067d54cca02602f11b0648c267064771813f9dc195356b61aa60f0043dea35376126a5f562c437320,0x256f2a122456e173b0f5686ac4b8d066e9abd39c012c3b498e4015c93bd94f9e7390c61f5e5b31961ba540b64abec2d046bca751484e60,0xa77b12ea66ff695b85efa26c004fbc275fa89479f8686c203439894953cbb4b00997c0b082f561d9f0d18781a4623dc497a627e2d1492d442f097120,0x26b7dbe56e73f7bd6786e57106f33ccbbc661256dfe0d230e6fa7fdee5ec8b5e4ba2de018cb7f18]⟩
private def e81:Entry:=⟨9,8,0,[0x3643ffbb6aa7a77ed0ad9c89e3083ef409b86dafb3d7453c22cacfbd8320a7694ae572522a9d936703b00ef6007a08c31795910c2e984c13bcb8070000a0,0xa6fd4abb3dcec65bc0c46342cd96b9d753a6c8727aa55016633df7225a3990dfbf712516d92f7759b65006f3a875226e3dc09820,0x1507a46a64f6e0bb175aa5c87f58ae6b9221358347f755389c3fdff9db8eb2d94ec4da11f2448661ed3ff0b5d4d3d6037deaf854600bea0,0x12109d32b47d0e2555ecf928723b65b90884cfd5b5748f0fb356a610b85bad843779e111a6105fb9ab673bf626c323ee29c155027ce0,0xc1954faa463bbabea129d22dce911a37190cb033c33fee7bf244bf3acb2897fea863571a238ea36c26a70eaf03716d6118375a0,0x8a5dd1f919e927c2c09f00c07d29c2ac23c6fab5ed578ad2480d87c03e752c7bab1205bddb4e454e5a062ee0,0x915b83d311a8894fc24f3b6058a479ab65a71d2154c0a6b82d74fdbc3d09e50c9f5ac3ed4d79f9a3636669e4144792f10bed8d5365f943410841e0,0x19f0d59eacc05b9a84dd046547c1f7ce2d539117741d0a7c132208456b156d3a70f9af5a1a51ca5fb2047e717120bce7cd9a25613177d4eb255c0e3fc93d20,0x57b1ae5204075beb326a2db228c8441fa7bfbf54354010382bda39a4c16939b585f1f041757ca44c62d64f4376a8a2ff0be9e28dd8d14b8a87e0,0x338dc5351328660673db4bbaaa725a72d0df1edff795b6940feea6bd5dd02422df02a61770d406074b73d6]⟩
private def e82:Entry:=⟨9,512,0,[0xf8bca1f7e119030365f46e43b540a0ee5f5555cd1e4a25be16336c9dac82fef8f126823aa806053cf216dd923a4d87ac1e87c5645982d69d2aa4b5dd761ba45e6ffcbd07749a958f7159eae89111c64117339396b015b35cd59dc670bc000e0,0x20ed63844d02d0a441588619cc8131e1e19406f23810cbc7ab9e609a4e276698c23be94a24e708c767be2ee56e8e89d64ff9e0331e18891648e2a58ecb5398bf9b5c358954bf3ad443486d0362e98d552e40397dd8663e30409a60,0x34a851f5d13634d625f15a9e01c6d0821d03c1116093304107e326e885a5861ea1d23e855f7fb0f50a6808215e8bf11df8f0d820c3cf2b5c412e997cd20752f1575dd4a18e0c012aa83addb3800925c0b3e0,0x85b3fbeb095ad2de1c4ff116ab4743513c991aa7e5feece56ad0b587b12e181bbf04cd55b7ebfcaacc28f013bc5320e5efc5aca096f6f5472462882f7549f54e1d9c369c9360219496f440934827de0,0xdb8feedbb0cb48ad320283bc900d9b589910b56af81d8a9261ac64026f7c73b7a8d6ea18b4010e20cffbc2dfcc037f1f99d2d16a269a46a19a2484c59d839f23a0f08436fe0,0x21700b17a1ad22168e9ba2b0517fcbc014ee4c2ec48f04c6eade2f47bec199532442f7d04f552a40ed47863460,0x12b371852c41d45f6df29a34fb83083420742918fae2cabd203efcb7e8c89a17e4250dcb32ddbd1db0c0c8a65f5737703d2aecefb952f463c60,0x104314faeaf8288196acef673efbb3cce80766dc8ceafab820c55037a88d0259f77b2597ecd20c4b2834c8f276cb0d63f1815f68e4aa0a17b68f8c286e46bd9657a66bab60a481ce963ef76581e6b402122d6b6f8abf9aaa4aec31aff35ba8f16064460,0x6263b1097bf2ac3433cf2125a144b164fc308b6e44d9e2f6471cc4bacbf2d76340fe71e03ffe38b68671e5a66a89d2ce96255d0fba8e3313985931266d45e40258c079c95a89dc6bf7cdd16419cec7044841a0,0x88c080d3931656ac1e3bbf2ebeb37bcce5c952cd9f559108740e9e88c41e21a3fbb0b0316b234fa301e2129aa34f974f5ac210a29221d57dd5640887e1ce8a22d8722e348f5727885689193c08afb6bc014718bc509080ec93acf3ec86ce0,0x435214ae0bf59b1c5c549d8bd2cbabecd7b908b3f231f81ffe5a479078a5b0ac599271bd9d663b92de80ee8562d3106089082975151c4f854a48a13702203a8dbb6c614438dcc01a3d6fc8e117e599811dfc25c5d255a441e66f4c019c93e20,0x340e4aa2142a013a087b4d7427bd90406fbe076c3a67ffd77fa331d0ba5bb9b976c222454d23c91699f4811fbb626a8d5f7a5f6513907098fbd620b438d93e9ddc423283e31a0f29626185f7d2e2c2851c0a0be0,0xb930743426518c9db2c6de1aca2bf6974ede82455934702527c67689c6c6d2e98e0b8cdcb6c6a73516a1bfc98f394e99071010aa94dedfa3804f8f789074a798bf158103f10faadc8671f88095c479b6114eca92a0,0x50eb8a9a3afe1b301413ed1b57823a08494d75f8a699bc1ad99f35a47bf31e2eadd81216250f8e5576f841b0b59ac897912712e0e77b04229c3d03bd700da0faae561c42bbf61938826380e0fcb41e0,0x45c23c0f676f6e077be0419394a6b49dc8bd5d6718ad00bf50dfbbb084bb1cb]⟩
private def e88:Entry:=⟨10,512,0,[0x6597a8304919b4c8a23ac9d0b6c930007fd6bd30099170d097f41718a32ef972ea85fc09d493be8c37da70cd0a613c46ac494f1496fd5dbbaf8469fc7c60b6dc57a0758174b47a9e351d2a516c000e0,0x92c5db93af598d6aa675b61c10d4b80ccffa181171c87dee0d9cd60846d16f256f9d1ea5e85158318d15070fb272b268a2dbd042b620cb3506b5e9dc1d8bfe69ba7ab65e9ed850880f00aa60,0x841269103bc85fc4bd5b6dd938cf91f0f35b6eb1afc2f85afb78b2708c4f114e8abfde4954eb1bd19691437bcff649724dc1e3406b0203f406231607fe55533790825f9f18ef722be2fc0cee0,0x11bd31a923d727e085496a2aef745a81681e8d74e13b10a172686a6bc9ac95e17c908b79502b240afe6057fba860942c5101e8e9bef430a70b861fc1eaedd01696b68c8f21c8516c35620,0x1c8287c52f335d761801dde35ca230780fd43820bbfda81bd3004c3cb19372fe5becccd61c6f8005409eec90b8d55df82e1818542e47083effb5f002fe5fa9ed6cf5e2fa9101438be0,0x1aac03b3ddd3099441275f412feaecf57c37458da494c0630ad0edacb7f8d3587cbd807ee32d3897d61ea96ad106e954e5b352744c4afb2989c65e3816780c024bb44464560,0xb15eb1f9b05a7e1d74bf8ac4f1adc9e2c005c7f2aa2fd83c031f9805dce27920cedf21fb0bf4787e9a8ddcac2486977c0310e38e22d174c11c2a864d60,0xfba0730810f3b2fc56b0a4c1d36c3be3bc84d5c22340f3270b3b1ee6fb73b75e27c8de3492e60a7f16ca2b5ee63d99edab860241c65560,0x1eaca2fae0557db78f81ae36b3f4c14786a3188c2400691595fa5f538d0c7fffb7b8b533d780332818b7de68d97107a81c3c1ebe838f03ffa05897d98d636558067db24465d60,0x1d54015da8a6bedfb954ef682a6287a7425cc78c72f645a220ace5d450bb6f7784a5861156adc6066429fbcf541de25f9ee09ce346bbf64ab9ddc2be14ad52a3eef4e214afa4c40699f842e07e520,0xaf5ccd5e773381ceee3942cb35b945435d9b075ee56a7bcbe6e408d045db0e68ca6db782d03bd750635a7d541fceca31492d9e1a3f8edf6d66b6435c34eb4c237fc10ec2907a75e553c4b085c20,0x60410a4c6152ebf549056ef480fb8233542cd68e340b63b773571ba65f7d6864a69d351714a994292e54276a4bb333f735de4cd5e5e41f88fa8a606f6bcac4a7853acf5b5de3c04f2b851c8e860,0x187f90bc9c23f073b685e12a203afbfb2c46e1cd1946f1ea15bb8c2559daa8d4c5259b52a71ba9fd45a75a17128f5b3f4fa68b306c27b8f2392b0bf8431bd14ad064bc11b9f4a949eed54095920,0x78b8db5ff6a00afe8a99a31f3787ac70bc4c61697324e74a6e1608076a163928a64dc04040700039c782a9c377fe0130e0664215161eb4b92505746a50230794fda5bb311f205ca0920,0xf1f48648472ca0b4139b3930dc70ea27c24cc4055a2e0afc3601852a54f2680a382de532c5c11babcc08b42bd0186415a42cce5b2b55e68b0849ff7669b783ee80d2b0f49c3a4c9845ca9060,0xa14e0aae6f89704e3a39205296ff4af0a5387c7c49fa5305ad0e4fd300df0526a85e8a244dec97280babbc510119b6b7c2fd0df4d958b7f6b0603355743354cce5e6dd581f52bf57b9258b2e60,0x4fcf972aaf64c06244c40b25947243e93b3b78d2bb69b7c60c4ae7c5400d3a0377aefc5f3efc2dceb85644cac7df5bbaf832b6afa09c2e6c087285ecdb410ae2c94f9633b8b85e0,0x731b6d5df24e4c1802]⟩
private def e96:Entry:=⟨12,2,0,[0x31f7ba4afd162c7975fff124413cfcd592639ee0ac9d78ac791331440e21a0f8cdae7b04af589d365103fdd7b3a0e800120,0x5d9e38a2439e5712be6f7d82f159742b4c49fc32be94f1d4ae373cdf1947512d277cef44de1fae677195080def73158407035fe0,0x35a831efe4256d14e6e70b41a10b2eefcfc0102d81d85031c4cb4aba6e91ed0cb0124fb54d1452f8a00106600723a093ee0,0x765dd4195d5ef407246110a6213892e632cbac4c]⟩
private def e97:Entry:=⟨9,8,0,[0x2803ac0857d1f028c70227aaabc4e1b30a513743c45f5dfbd4978fa225d46b37e8af0a0e801266dbfccaae4d9e70ca6f73eb1a000060,0x2a7f1acf343b1234aa22524a5ff6a3143381acea55f2d7ed14cf35b0103191d9d762be25432687d747e36218b6a299c1a7b14464f284099a0,0xd919a23a6bb3eac2bb0053c3774db0cf7f7aebfb2d9bb0454d0c2210a9ac99fc07c773d4f6af99cfe1aeba525c6f84d7e37181f00b7a0,0x279fd47a42ba124d98804e3dd6dedc9b6350fa7ec1369b6fa77d349ea86adfd2f0e108b7c2fc0b2879bb298088146e0,0x3bf8bedcd46769750c1ea5c152708a50b269fdab2ac64363eb737a8b0fb1d4ca1fbe894e82dd06453c0b6516f4bade9837c36160,0x3a0f55c4ac4e7aae9c2de6f9d0b7cad5a767accdb8364e7487247b254fb9cdc71e8dae1eb23ee7bf0d21efa654466260,0x4726822923d0e796778aaf59dd30130bccb69ad28050700f5d9cece788613f300875e7378a7fabc22f2a9761765d52a43590624484a60,0x1078895a27de1a3a0f07cb9cd78cd0e12b090502763a3e5734f5f4d9550919395767022ca0a9726285f07d2b877114e501d17140948e0,0xae6bd0a71169418778471c6297151b057443a47032f6f26d6b6c3e87311925a0283e48b2e52b0e1a15e4758a8e25f6bff7b7e1aaaee12a757bf32ca1ee0,0x322c04c22eea36f781edf962e5d44819cb311ae7c9a5fa2b7af1b6554bdfe1803cb76d2]⟩
private def e98:Entry:=⟨9,512,0,[0x1cf2fa66437b38bd99fff51008ccf834cff3f9478593057e82e0c4fbdf5b4fda6a7ae2e865e2a81d3941ceb4551b15588abede2114c076eaedc8c66cd2442e7dfc3cc4065183195629d910203c253b8000e0,0x1c707dd9244bb663954ca25dc1be5a6149e9c7c83f0ccaa29bf8c9e72b780fcc3aa174a77de80a3eb9cb399c27df77bc31856f1bfb1b5fe4500b919c61188a5aeafe9b2dcfbc77f626d30009820,0x214d1cef2e7c4fac48e0e4f993685e89418e4e24232cb64711bf7884144adc3848971e075d97446daf78679a607f112a271dd39aec3eb274136e5e34c9269027152753ecc0d14c47218e973080b260,0x3390a2a5c07e7ea901e1ae43a6940b6a72a81b5aa98e4bfe2956d95fc2d08bb414f2af21fea2dac8ba47a5db11202d4d3c0dac03e60fa1afa054de171870e62df59df1f5ec0244209946e40010e20,0x1297ec8adccb2c5cfbac6eac3c18f96afd3a750d9a32e7890abe2c72ca9cf7db4f26e59ecf450a1789c45b648e1ab3ccd69f2a6c888b1d90c8f77d298684b2b54a796203c99992a10c36360,0x2b7fbeb9aa3f94f8cb9ce464e4f1bdf0e36bb13def590d473fd2a307f437f7157b4d7bb82e2c74052225d127faa5baeb0e8d7a2d76323fcb7bd80458cacc06bf580886e30669f32f6ff2744f05c3ad20,0x20bd66a91c62e5446d973345ed05e56588961a7be7c62d3711cf7a9cf488cf3211ad0b2166a7d1f6cef7f7e16480b8b6e9bedf0b50e066820,0xe5647791ec5338ea63f72de6790325052c1bba08a15572fdbf30fc7f01a27f5e28ca399490c8c14668c081c970976466959de685d480483e4cc93450dff3dcc39ede49c67020,0x22ab8d90769b77ab7b3edcd411c705c2899b7485dbd51cea08b2f7ddccbdacb33f7a4b520865cd1fcc238cd068df2b6f114757e697cc20f03f0cb56179d8e4b66430098b212a2d1287dda0,0x70206c2af3025c585d8d3421e9e982ba488892b5dc33fd32908e189ba026c206c0dc37c8ff6a3a93fce5090de4647684c8893c8e14bc5530bd6d791abcf469d23cb7980a4fabd084851a0,0x427d818e41f97009d8008575456f3f8b72625862e73d6b641d406486f9c75c5680a59f682281ca01e124988c19216bef385201b746813be6e079fecf56c4c9fdfc76b79906fa05e161e08eda0,0x22d639a4b4777c4de181a85bee4f0e6432f84bdd23d8f5913d308549491b6ab3a1566c85807c300e7df069e4fdfc447f46b6368002dd5e626851e7a4fd45d99725fd62129315c124d02a89b060,0x1b95bff2d799136468b826b3f12524f0b261ac6f3af4fa59c433288e3099aac771636ea10146cb344b2188a64cf6f654fb734747c293ff050a533544ebed7d81e1a9d7d0fc7db25364a78a0,0x175e872cebf313eea94878a673479feccd0b8fa0dfb5b99bb54a42e985770506441c9b030d7857fd28ae16be685ea4dc8eac59bc5013a908188df340a5b47d9ff8a8478b3320,0xc231143e07f2e960840fec203b7047f1a38bf9b5245266cc65ce012865505433857cb64e0bb5cf]⟩
private def e100:Entry:=⟨10,512,0,[0x7b85885cb323e6ea6871e27886b43abf6207c77872491eee38e954a6d1c2e080fa3b8711b828ddbd93599fb6e4c7dd223a3a897987d20fa44dcdc8bf39c22a76bd2435aff7faa33a35e7a01fc000e0,0xba71c550f0a2c1aebae6b2d356626b01486b472e2ab0d94e45f845cd7d25d47ba4bf7debe74fdbffe375c38e4024a0606436019c348b4aba5e234b9466af38966e3491bca54b3640a0a0,0x1d168b6af8cba3b9b3aae3f59eefc13f66a66d978a6e1f3be860bcbcc91219340e4f43d332239e9ee01cb2f99e39ea1d22e391ce31df5c262ffadafd867a3fe37cf6fab55a5129c714550c0c420,0x2e9d03d00fb5609affda59df2349319b7d8421179074cff0bf121610b89cd40266cc8429b3fa3736f5d9e7bce21a36320f2073f5d0c8e8e39cfe9470447c492723ab20230284a0,0x76b6f142528235a7fc15e9f4766a368e82902fe5c547dbcb5b7d78c9cc7090ea1f1a52939e184b3a4589ac618c57b0c3cc7509ca9019f7f838663a8d6519c2abc49044c579992bb43820a1dc9b378368e0,0xc295bd5b91fcfdfb27bb240ed5fb55cdf0d2361ad3e447f125102c6700f98580ae2ceb9b809b6f0139f209f0f8fe528fbee404237677b3cb7448ee13003943cfa0,0x26aadf43c9b8d7247d4eff2e159499aedb1c9fef9c38d4658107f3e1e0132d92eb2163ccd41b3158b15e11094fccdd0472e4ab5ed6c5ad22bcd1612faa2f604ec676e0,0x4925ed802a099333e8ddaad8ea95ce3a545c2e847728ea9ee2e33242977b2920bc542f8989abe73f9d364c3a27a26d8d841f30467ee0,0x782c4407881a2cc642f6fae4ddf0027c649adda9f86c2a3f4481c6956fd0dab8857b82ce4cb121e4bf41b8c6c3387d6ab96c0c33eecb599364b40f713be020686e0,0x57dbb590fb8575bc8a4f27d140ab742f20ef80862a02445bba2369b45d235a5eb455369a601738b8818a87ff0accfe41db69577cde33164f932fbcb2d034561b2329952003aa731854b5642ce453bc7d6e0,0x1a1be817450d23c7f5c3016d534781e233fc76769cdc6ce4e82049490bace4a079be50887acf07e6e26db77cb65992c3495ec0f40ff765436e7c15238734c9b2c99f6e84addd49315faa59bcf56c85160,0x9e39eeac9b9dc05515171cae923f13c3a7d4388ac45548bebaaf3a423afc0caf381527fdb397b20f8d79d6550979d97192a480c18ff658acfbb1be9e82402897a8caa8575f43c48f120,0x18f6f05d831b2af025c83450b957b276b6fefbcbafc71150296ca184c9582a7312d44f14302056d9209b418535b6f05bff84de76b0f97ce444255935bfeb9f6f462ffe215d2148a58896160,0x33594c8e312e052a609b34ee0f8cf57bae0df619e2de188f19ed7acf7c7751124f292edb76fdfd0906ebdb7d8d232193e964534f74298ce8e7b19614288bdd00852b666cd241b0a07e0,0x50b103e9d104b3394620d995c8256de8b88edcc4f98e6c29127119027389cb2c75f24f31ce50601fd3eb2fb3fd141ea5713cbb58b6ffc3289ec51c9af176e39c964bdc1ad55fa8b49580a75e0,0x51b1a52c5d7d69dcf8949487e9ee43d433053659329926da4a67924de9cd719bbe68b1434f121eb29f58b06a7cc9b0a4e3d1a123f7d9fb75cfbae1376ba1ca3b17709bcf66efb4e6d7a044b0160,0x45645c5f928561b61a80b8704cb876745d46c9148152a80c3636781c9b2c94c0b540bdafcf6c962913f842c334768481e22849d2fa761378236a0fae94d1ba264ba99b]⟩
private def e104:Entry:=⟨11,512,0,[0x1c9842abbede31b601b0001bbda5024cdcd5e8830e08d563ab6ebec7349bb6ae05b11af4386da4d50d2ba42b0c86a49b776c8a5203faed77743b4db726b91946b58800120,0x2f2b2e6a63609d9baf3fd3143b678913ddea44bb78c300201491e8ad4516bbeae090b9ad43fd53895931b11cfd5f0ad1123b30dd9282cd455e1b28bfcc297b5e232e4ec1e009ea0,0xb2e345dcd299dabd5c960a23fe9e78186c63a43bf0eb245deda9ac825a8c44e0a42ee5aeba076198f25c7c5085bb93757a085becdab26b9c45a1d0f9068df4894c89f0531afe8ddd22d40d220,0xeace9ecf3ca62d72d7f4f1af0b9b0721a3e8ea56bbb79a8247579e9db3ef36951affab45af06f85718d77e382160e0ee501bccd3c869b959bd5efe6f004d5f16acc3fc9d08435960,0x12f14c65efac1735a7c9d9280e971db9e4d2bd3503c99186133137e0ed79e06d0424281da953e90b86b2c2fef5e760ab5da9113fe4e2b3c1c2286e46d4156cfa7d67952699e2393721a0073e02c39460,0x18a7e08027642f80c3faf206a188d1c3f3235ecdb933bf31a24834e7a23764adcc0b7c17b4d1903a7d2410d7be5ca840227de97f2fcc4249d86057c98b757c68e60,0x1dcc80746860284df722afa3ac07a4620eddd0653f3137acda9f20bf5f7e550a5e13a4bc167d70220f459ba62856dca4b469660,0xf30de995501e8992f2ff322e825d0416706cfce895b921eaa041925aa97caa7b48d147b9f48ea09fee1803b3967fb21af3d6f7f56335869e60,0x243ad44f0e8af6ca0acc69e650d95ac44da40f2088311d6ece06b5345a4cf20da9edccd847b045db4cdafb5c8f671cf252912a8d77b695bfa79e74aa497fd539a4487d220,0x19100afa20d0bacc9ebf5013d07e20f158d1776c8644f46f5e1e07fcd5a5f1cfab4ef36a068a7249b2f324dd57c188338056a18a5b8e9cf6f281d1f2d0c2f842c794ec84b20,0x311ca045a9818f4e52b0fae923a160911c5ab8c33f2c3212b5dcaf83d5486038a03647038d61781cbdfd28f2f0d9f20fa0b1fd5cc9d5c09b90c5e87c27712ef1367eb3f888120,0x22c1df8d621a78dc112affd74ac1470185c138843fcc5e50986b25b11ba081bfe14c9be8a4d623d30851c0a4b8b070e7d37c64a7f24a2ede4c712506c2c3f0937839c8fc20,0x21a2a22096c6653c5feb92e227883ce5a5fc9afae2fc126a7bf0fc05757e8b9fb91ae4bfa2d3e817a200582e7951cfc6b1aa5bee700040d6c405491e4cfac625d757938544dc97420,0x1fb9a3c02c5e8725fb1ab900705e6a286837b2756cf178ef524c530471178873b4f87cd3b6b2fe0172a4c23c30cc97e79dd353aa190d0a80fd9af10cd0e4bf7e8070a0e60,0x11e149d286785ae1c8c7a7176a82b2ce4810ea723dd2134d1fe16ec1dd0d86af0cc7829457d5f2f2c98b2606de2ef4553fb5e91cbdd76310c96d114bb0854ac083f316026190a90a0,0x102a9d895f4b06a6c5067a2fa6d315b68a17ae1f8b17f617bc39cecdfe7fefaa3f91b17c7f494f0e1e6c71ca41e9fbf7c13744fa6205362077cd59686873421831706004b1960,0x3f48d3baf870c7433a6984325b16722cb4ce79684a429dee49a2f3d83c239f73ce89cf7f910159b0f6c946555686436bf13984b148ef28048878ed7029c138bacdd]⟩
private def e129:Entry:=⟨9,8192,2,[0x5f715b9e054db103bedaad002b106e6763df4ccb6793661aae386e0f8aaca5083164d5f186b512fc90aae4951fea1eb528434635266035e9c6e53efffa3fad0953bf8866223ec3e295e8197b20fcfc37937bc3458e08e75149c648e01342ee2f37f0d5210c3a9daf2469efe75b70eb377e5c31c008a0,0x8e74dac7c6e9c4c26fb9da081d6a70e126a2aabfe14bd14b5476c1bfef15f1aa5cba6f25d508f17de31fa3f898e4f340f8748b709ff625e47fbe2b4bf9615b4c5106792d700390f02d4fb3a6dca37cef23e350a62597879aadd4a17644c6e279bba03de5a09c00d729a04e07a7b385680bf60,0x12d834c95920c12c3d4e8fe80bf5b0ffe5ba9f21fd71ea079cc8aaa06117f633a666653d023bdb7031d54695583a2a04ade034579b39f054b3286af5a44363773caf3b14598703cce7a33e0c87c459f7600185bfa6a4c309428d60,0x184420675679cb5e719d85d6af5abe71f3f3d1902762f37d784e5c0c00fd7d80e4b5e56ba90c6ce2ad76778399daa47cb9944181af5a5ed9eee09728a7fb2fd5026754cdd2494f349d249150a57edf616cce48d9f3e64c92ec63c7d212858911d3a775395c405833ab1db6a6192e99222af17276431e829560,0x2b33780c961bbd4817f28396db54cf0e026938c157d5641ce14640abacba41a61eb127ff7e08d6cb7c09f46d1b5e43a47e36fe159deeef630c6c674f92d38e9cd9a91a029b10aa99421b099b3244136a5f1195e0c0e69c8c3f29fd5ef0de286db6fbe77daa21206a6a0,0xf2071a71be93c757c4a25310c1212f8ac9625a1f8c2e285d73791347734ca288b39dd3850adec57136522350cbf78354f079f2990e835283df72ed66290bf08421c0769a7ce0bf43a75fde05db665602d4f302dead0fad68bb61f5b8a344741c7e21f351125383622ec2b98f13fc82ee0,0xae379ebb0eba359ac6ee1e3882b8b1134046f88f2745c4b7c886db4484041ceb89cdcaa3a7c0f66fade584bf7ba566307422c5ebef73244632e6d50ce242f92c042eef6dde57d251edccd4ea5f3acafa578256f204153338f97c1afb807aac194d73ec74f91719dd3e432888c920,0x65d21b6753df3802ad9fe7cf139faf53d489b9bfa116b3c10dc088bc73db738dfabb9a71923e56ae3a1569aefcd422249d312dd734f274ccec231413ef46fb6c1441e8200c80e7009be66c64d689d5499a5087803edf7d23414dda0b831c85971312e07f0d3d804c98f20,0x2fe8e004949d6246e1bc694fb9a494e3de50c9f3226e728ed6addb2178238c1c4c5afc0f57d381dca94ec803b0974e3c47bd45881f354cb145adba01c3ab6e0673915b96e965f5a6d2e9a52a49db0082b17593a2fd6c00d6801063793311d7fd995a339b75d7a76e43e22e3d07c74f0a9c20,0x5bd2246e51fd7b1b1cbe000b6aacdd4507425f36fc02449738844a001105a4e580f9fb43ed57d1b777b2fbd071c51c764c10e62b8da2edd261f623a4969a06091e53828a764f3a65dca1a8f7ff4fcbfab496de85f3caca61c5f45b413011f888c0a2969d6d50320b799f]⟩
private def e130:Entry:=⟨9,512,0,[0x21f9a596d11ac5b42502431b286ba97dc912aadd0fd7fb46e11c8d53f0cc5329bcded261c57238ff2a65c8e6dc246707db4d9e95258242dcb079025b32b3260068e9a705ef05543ffde5f8dedf0ae2ee79692f6d140008a0,0x3ed8d6b3fc1c805eb774b783193fa103b5bb77487713564017ede832439cbcfd4de0e6a0fad8b296e9e6673b2865514a851a55b5957d7d807d80bf090c08f37a2e512d700f889586b45fb7b7bd38bce6beaa1cb61293d24646b26096d76842c7e62a009b60,0x949e6f2d0dd761732b8ae7806ee004650c9095703b154054194283e676942ef6b6ac91d943ce091e0d8c3ec88a813f4cad1cf8e4a2c4c2ed4456c74c023c29760,0xe37a79b1305d40acb8c6b41b762d7d200e7e69217fc6c53c5141452832b71497e9f9c45cf2606fecf4cd022f5bcbef6b21e756a4d74e2ebf8e68fbf783fe55b88463a21366303033f829f60,0x6553d89bd141c9551f0de01e916ba06aeff2cc6fbc3d8daa83254586103bfeec8152386bbc76924e8a5345830702053fa1368919cccd9a93e6abf0108be56c7bc9943e9894f784c6cdf465030f3c647ac606e4e6eaf9b07923c0be379a95563b90c371a036220,0x5e299ad52cf2cd273d8d83dc16d95ac074ea582b3ffb29dfab304b8b2d7e8652a5328b2dab2fb80df352adc28352ccbc00245ff0d1bcd321261db8fbf746d83f669a66342eca4700a0ddc639bd41627c7760dc4dd2ed421a169eed63d87e6a0,0x1411cf3b1b25f26055294f4dd03782560b740137db0b35b04dcf51a6d4381002cfc7ca7ae728fb83fc322d3a7121446c54efa4d6fd9de4a99ae403bfada38b608438a3e281b59c789ffcc2f562eb9c2ee16539ce1a48cc20,0x24cb07d58c655dd8de06e842742b470895372b7290c208f8f904b7a62eef3a3815e2338fdffc9ec6f0bbc3566a52b53f16d075dd8198c858135cc33b4e02bc2af097355911c3357dd695d8d440e67765db5b9a6a195b2cd5650895ae0,0x35b3afb9ac12f08e93fd8d501858307bdabe38fc7b4ed07d9aed6b894d8a2d9a16c10c7b54055d1c043b53472da1720ce9985a7143545ea87abc305fbd0c74c069f9ec2bc84b828db5839b9d6c41c93d96d21d8aac20,0x3ee2f77a6a1f5e3017e785d8c6da3389c480a92dcf21262e007b534bc04b]⟩
private def e131:Entry:=⟨9,512,0,[0x20f8d34e00bef4c5b7916bf21be8cfc74858e4adf1754421a1ce79317d8db64af0a7401203b5609e217500419ea45fc87298ca0b29d0a45cfd82e55722c97c994c669cb431ce41c28a97170000e0,0x23e5109dde0331564edf7698ccd72e5d4358ce884855bc5b7322cae09561175454b38f98dc83f160c9c246e50b69bec8d0559bfbad457685704e42c913ba415f1bb529a466fa968c0d809860,0x1065430b099a24ee5583da9263d88b21b302a93e0f7252832691c918e56de07c1ad3c60f0c8b2c5bebbd7aaa5f3ba269756639866f99050121cb590f128d82f17c59782933980ad1d05aea2bebaabc35000b4e0,0x1132cda9fcde4f7f686876b2c23065b5793a78645f65bafe24cd9b142bcab9ed8efcf854e2d7ce5923861358fa8689de62aabf8dcc1b1939effcdf553aad1921cbfa0f79d990838415aa0,0x6688e8ec12f15996e31c6a55d17a2150a3aadfca7832c0c832787ed46cd47c6b620546087253522a52ffd654aa9f660abd62ede44f739176bb8f39bd15577800c3b83354d6faf526a9d8d91f6ec1535436320,0x18e0c497d46f30aa92a7b434ebd589f87b9d48308de1af667bd647671aef0f0f4b1c90dc798f68a46d875ef8a8265d6a61e9628759410830861f5f60e966d99e3b21b3183a920,0x1174e7cecbea81111b4edca3ac170a519a442ba99d8347f60c5fa9449da9f6eb321e24036d56d279090bc9876c395385006c89074043fce0a92f969fb27778e9b93f9262646b160,0x2b800abc28e6a7a015005b8dd5ded8e2aa63f3f73f6d479281d81c95a9ae96b6dcb36690e93af21fd39122065c02d8efb8a3f3e346b7ec698d93b0441b199524ca3aeb7175487db20,0x1ed1e5c455442d861a5d11a4049108c8a68c2799e8c53b32143d3897cfdbf230b4a14eaff3a169d808871422daa092a0d057a53cd5bcfff43be74dc3b8128e34c3f1a88b7101ec6089512485d60,0x3b5927bdeb951e247c79ecc20cc0c44b5a5f56f7462e06a4f883a5379f27ec428405ccda001af9863ee7f374293843aac13bbc5ba710accf47bf28751d081df8eee9da8e2550e75be2fc01493ca0,0x1b407fd91c93b6d5d0f6501e38ea31692a5861b4851390cbd2ea32397f2f93fdbf9dbe7d1caf2b7edb98520ca52adc9e06d73e38f8d1593a0529105c62b6ba56934e6b9fbcab9cd88d01e4d4c499ba0,0xf22fc283e820cf8f1bd81b971bf9cb9113377156ce167ba5daf99e94404ba9fad3a10409d5676150c825ad22d5f24973f8e8f5241d760061a151d6cf7fb7e2cbd388b8832881480a2160,0x10da95fe0335772eb9a3ded0ee78d21d35cf37b50f90e8dd45105ff70f1d481bdcc7249d3bd2597444cd78e9f762fe6779653ba4a1425186a6c7ba3efbf42eedfed4e216dff50a9283bc41910f4acfe0,0x7cfd6d139e61ea7884e6d459cf14de1fe6c42854fa7d1656c82720058852f1035f5f2b917f7c53731106f1e831a4f952344439962f0850633515fb70161f02466a7cff4a1694ab43805a8b6a1f]⟩
private def e132:Entry:=⟨10,128,0,[0x665e0faa4176ccd8940f9a533df3dc75b8aab5c5ff48841775c5da343fc7ef780879610e74bf5488424efe107fefc9740f027dd6d5ddf452748a67025741b800c20,0x7d278fc8f6558a3a32c346578432a5a7411aac4e2928243e2a5418835f1464e55719d2c5e684d03c3cf0e5006a07e3e0bb75dbd880f52f0d6bda72e7e4d955a5e29ec30c28651faddca84984ce1a2940a2a0,0x13e09a8b276eb287a32ee442e0c83f8332ff01c5ae81aa18022653a725000d8f8afaf02d436127a178f5276ee9b7b7db6938b2b70a9285c327feab9fb83ec2aa60,0x383157753d1e29b81a995c51f4a8bfad34a37585ec70cbac071c4a2a164488196a3f14ec4c375e76dd4f0cfcda20b9f5e1c0d8f2dd82c90f7e0a92159241a6809d7923ccb76d146c41cb83658bf1893dcc30d100e01d4fa69a94fe119c360a0,0x2b7346cfccd723a5ca90ff7d9ac3fe8ee97efaa4379d4b9b09917ef0125fea4e10945784c03d9b270aedeb9d4439c1b7c0b1ee78e4e5a242d09db39e172c02c89bbbd1d4d866585b24ca226f0a909c1506b460,0xfc04624d44e022232b84af3ce8a1cded266711207753b0ba486ff6c44eb1841ff1084e7f3b6d179356bad4b8cd37934794357e1050aff5c480dd1deb1c3190a968cc8815896158e7b5687fb20,0x2204be9d0bc144dd24c7594e464c1c463924a78f7ca83e19ea9b191c4cff950d4fbc330b474ee2a9ba9072fd4ff75c3878911f4930f861eb748a6bd9d37adeea1213dba26b80704d1b096a8dd51272cea08c889a0,0x133715b64d2fa1c1eb355c1deaed8733b1f111f025fa7b2f2465c07d42ced66860145c99c1ac8963647891cc0ec5530e6e50678b666764c0ae4c0b0a4fb2534540e6c7d8533487de4d089ccd24b895620,0x94e598aed50605d570d9e19acf8a584593d03a05d9f5ef8f2a532cf1045603c0f96d83047b061c1bae8f57428f30d86e1a74b53160b39ca9862973bab91c1c78c2e22ff1b28c20e1d5624a54b094ccd27e548a1fe0,0x1720abf3553384f4e104e5f68344385506f8930c9f2c434f66f739bff64126b94d7d216eb146adad2ed9bc3cec50272929af6bccd1df7514fc3f7666b550c83b58cee980c7f7d4689c3e55b24a76b9db464b1060,0x227db608d703ee8aeafd0acbfdc5]⟩
private def e133:Entry:=⟨9,512,0,[0x1ee11030c938fb3efb11e1bdfc044fc9c37e7944407f5eebead547c22ee1032bac4edd118237fd440f4b9b70e79fc13dbc25d532a5b6a143170069da44158f7324bd4957579f628040ea7606400060,0x5f4baf573901f946bf905fc40230000cd8ff93ef9db820527aab96b5a2f9d03e8f8ff84b10cd64cdbd5315b531178a9bac0ae7d75d0ddf8b7c387826a40194ae1c2b7b887bd523140080a0,0x46b54917ba720f537dcc2196b2f407619e2db0a656c631fe1cf7d916dff1b8e77b50775ab276a9fe37640699c295f26df6574f05659222a13c1b758f4b915233b06f271d050fd409851d9f6b2900a6e0,0x9ee44cfe2a3450ac60e6305b2ef44e5abd2201dcb4f838690cf348de087fe52644670c87f7981e435076d82d41d29fa01683f04061b03006a3f856aadec85515f647c84547aaa89a3416b6e51e00dd60,0x7dbfbc9fedbef6c4eff82e9392f35b0ca4747b8b88ad176899d2edce0e81b2379d77d773a2662b8cc16daca27b37a543e073bc2e6abc63d467c4704c42b2a0,0x3d3372ba6172761312a270e3cc61f67b83ff511afb70e5e52eab0da681b0ce68f8a9403620b8996600f6d1bb58ad3ed0e87ed43d17e56c4e1807c9f9e5426470965d7f58b491cfab8326868009035ba0,0xfe43ded2ce406ffc26a6ec64667d48338d5a3af9acd0eb26c72ab310bfabb04376058e0b040bfccc67104929ff5c8a6a7ccdd30381e9e0dbeb642c40620,0x419171f132b2a35f49a594d1d2c142ed8ad5dfa2ec5f7e89a9eba9b76cde476e0664ad4ae363baf1e1cd59be5ea42f978a9f215b2c412fd8f1b69025b239783f5f7106aa4eb75fb507ec35a87c960,0xdbf7578542d8c43be23e35cb8d8cb9e1c33d9323c8f7b6a3bf765baf0b68be5f08e34b36f1be3ebfed2f90cf0cdfc2689f16aa11a7b0fe8bb6b5d2225745f1365ff3b713e08539315c10a70571ffa80786e81bc84520,0x3655e9c82e5c4d683e47ea9629397e7e8bf51e59f46f6880780f2608252791f0e735e9af4f7fa294a4234c36c6678f919727f43c235b7b58c90232d69c7ad7e36c596de84dfb2b45a025a1bbc0c2d88e1e0,0x6937f08e3fa29c31514b3f432a4d9b4048ca6a7c0229e4333a0280341f86e57afdb6aa8e7123324f474142e29e3fcfdc2c020b12532e61fb67864646b4c7e8cf9f4cb76112c5e168e4831095c20,0xa913264bb917d2695823567c94b673924b00e4ca0b7b04db1732481822e5b6c569202065a984907b615c316197dff73e75c25e4e837df3dbc51dc75095dc098e270a22a7df72075c31a8a0320,0x4f1bc51ce09f2438a59c2695cdf56c632b9fcfbce3e32ede9164046e7d85741966df0c05e672eb8c1591bd62a15b38e02c076a0026141818422c6039321b583cf52c68fd81f4a48291c8a8ae0,0x19b4852bad9ecbbe5b2996ac09e13f87a1e1888b488d57188d89427f2a2e5c02533259e247c49e9b584dffc8ed454c3e5cbf705ba1dbe25ffe39a26ee008f35250e7fe7aab0dabb8b9378b3520,0x2938c7f9818e2ecbaca8023df6dc798110bcd05]⟩
private def e134:Entry:=⟨9,8192,0,[0x6b620c10065be6d9b297b159373e6b7d3df10c04998ac49986fe5ff1ded3fb0c3e5dfbc1553f76a5d6c3e0882f316c4fa40c76e2e33ee7d8655ceb11af856165df9f339ae3ccab9cff74ba47d8e515ac7db51c6e9cea18b47df0f738a8e7ccd716acc54d42a73af628c00060,0xfc2822e992a30d277d4ee43b99152e1e5c010e4a25a2519d7500fec62b7a4c01c21c4d3fc306828bcc22f498de39c7a5114b2ca693198cfc48fc0b0f082414b21dfe7f7ec983307bea0b2eb6b831b8551876e3724ebfd898aa2943701693ba8843a5886c566c89a2513c09b60,0x78f646a94f6e428b949460794c6215cc2ae1c284aaa5e3a65168981952a1c1c64c1cb2a13d57539bbb6a120a9946314d902bf8bedd0971d7ebdb912860b264da6933982aa77cf749670799022de15b8d0ff704d2c087e8357017e81497a6d28d3d338e5c0500bae0,0x1a3b9c2f019fa12286e7eb1c5dd16aaf78cda421570c7bf58d2329bab54e05a042aceaa3d72a6e4bcc7568efb55ec16029ea135dcf7bc3c01e751f2e42c680386fa007544ca326c85ba283057dd2981b128136d8943dc2b6e0,0x183b7702a3b467ae4b13bfdcd217f2b860ad112b14e22b5b7da9fc668255f74b0b7af72c421067302647765b89839a422db4c30def3026fa9b432df023ad4c03db7fbbd9a927092743b48be9dcb23b3d2990bbc0719a6d6a3b5e05fccfed57c3adda219b0cc2ff38e5b255835fe0,0x42f95f5141a96753e95bcc07a6f4ea9fbfa631ff11d26aa5ae55cf18e01a596660ef1474b096290abbb84179b90cc11bd97a17046bfc73738ec6f0fc09c1b38bbb8272a682d79b6fd0188588675a135bcf3510c3988eac7a162edcf21083b320,0x240417b7b1702597e845476e941b3090f787b44dc1e6a54a2e84475629dc46b23216f020e465a4ce3b9370870d5d86b9079787f3f31e99e5615829f69797a1fa8eaf81df977f3ea33a63ed57b2086c320,0x41aff7e309c1e8482922d665505b21778f9818ffc2422ceacb78b9594bbe29edb59a47b0c42337e53d8797fc21452e44661869ef21aeed07d6b6923a455ead63fdd7f5ec39aba1871977f3d155657ec74f0f97297775ae7cb589d5e26028b1babfbb7fb37dd8df310ef62cc6cb20,0x1e9f8d891601bde88049bb8d5dac2e16b6d085f50d2ee82ab71c1270f4a8477122b14c4c6621c07ddecf0a100e6dc67817ed3d42de540177ebf005f8835e7c8626ce3ecbf4617037d9276d53c66665b48ec139e22ac468f99d670c240257e3dcf505cfe4dca754cc84220,0x75725c53da2784293ce68e096da3e9781ea252ee0118d150f388c755bfda7559ae87528be54b0c4f6a86d4c5751fd2adbe10afca206160c690e3622badf2f105976a1756d17cb8ac50421d3da3f511fccd4522bc2f54528aebcbcaffabf3fb555f55c570cfd9bac8864f00c86fa0,0x98cde8060af3a68404b59377bacb1407c87a5ad64659c0d30be80c81cacb247ea24440512ef96dd55a21f331b441f28b632b82c472cbb26cf36b5d1c2218cfbf1c15c839277795f4d0afbe5ceed4fca498f4429bd85d9b3f441751998c3c7624a7ebeb534945e0,0x3b6fdbc99ce556dd7e3ac15e624242cc94ddb11bd0413a4f3c6a469556631af808ef7d19171332fd3ffb99d36c0dfde860307e941eee564c63cf8c65eef6036bf86926a3e86c588c0ea870ad51a65b5be6ee1b5198156453d1f5827d15610ef655319cabaded32b854188f8185c30cc9aea0,0x111ddf465e3f9d713626c20442c39f862dd0050867615ebadcc0b2a6add92173309ae1e6a20a2c3eb217e28b8fddb3ebad6a3a1aa688417dcb1e683f571948a6675c595809c2458b5ddf19488cf63208982fef8e1beeb56c7b6868413a4d246090aaf27d093148a29a0,0xd4dfa6514d1d3d3341046c253606f8bdd34bc1246c00007bde2db6f19dc5bf020049276ccd416558162cf3012ddad272ad5e0b049fb62550adeb792c10f7a4b3a920dc558a6addf323a4c300561bb5f7308cf511bb02fc4f8cf9d5a00a66d4f9dc4a357d22202f458474ad0e0,0x12d2faa97ee5730776aa512094a2b0a1042b8de0cca8683517d94c41037b89751952846d43905c943dd0b7eeb4a31e3217ce102a2dfdffdd1bd80de74f63304ac757ece330b3e0a09de727581627f41358b6f58]⟩
private def e136:Entry:=⟨11,128,0,[0x4d98d590a88e2ee80678b509c8d4b3e666434e03026e4438669954ef2f395f7acc472dcb0d4c054f25bcd2000fac1e6d03b3536e00bb82eb7dcb95f46217aac1958c3103ae39303800660,0x3bf30e469db66dfd83ccd1aba12fc6e678ca2ed55d9dddfba424d9052472fb1b2a1fdff9aec55dc5625ba5b7d42626aa56581187c0ab70499935cd12ebfa28716ba4a5741c492d27a4f01b3afb85000b060,0x50d378a53244a93da74460a1b384a02dd2d4209ea2e53407699408d5ee4fa081a33f754cd51eb98405c85dad816cfa4a13e4042b9e0,0x5e52a83d18ff7a6583bf0757a4d8ecdd3c4281e078b0acac16bb3b44c5af0cc7aad99921e8b05272a1b57c718f0a3b0f16a1d08e265ee2d0a35d051f10468acd438b11967d1071e521191b5781558b4a435ae0,0x1160f35afe35f328100aaaad0b974b29be0ea4c2f87fda340edec08e1d507acf989b659cf1a52c29c50359b1cacc0f92f3a28f548946ce637c44f62ca1004f72eb68d1d2f88d35e30de369e253407df20,0x5f88a00d47cb2989fb11de6e990aec6bf561915eb28b8cbb09e9d286213bd4a021095bf1bdc380ba0a7e0849da16dbb046f8d1281786aeb9e5fb35081a3b68cbd239896f3aa1edaf39f2772692cab62895a88df20,0x457c4a7124cf030d161a597f0b7fdb336ff78d5396df9da43a1f99957611c0931fb1a07f28e5d57983f2e9240a26af783ea559d95b8ee50b665399ca0827fba6862acd2298be5e25b9bd468e29b943d09aee0,0xa3b35c871deeaed03e5257ebd760377891c3e289aa33c3f97cb203935244e73ce7a56b4af494bb9b8f13d76288d0340437b85e7bdb697d67d79886cad7f8c63b3f90fcc89415b0890ae35f8d22000a9fe0,0xb06b1248d49cabb95c06d15b332a29ab254f79a514b02817fa8afff59674443580823f229092d51270bb112]⟩
private def e137:Entry:=⟨9,128,0,[0x3a981dd6dd197c6b367fceed531c0fe6028ddb33aba5f8c01281035d501539c6ffc1962252da69d27f09661ac854afefe47aaaadd5fe470b1eeca029fecc87197aa2a47e103e8da6ea4098ac29d3f0d7241a38eb4e735400060,0x1c6c1443ea5d3ecc70ed441b66f1c079c351fa8d46d9d43bdedbdc9ee2241cecfe11c56eaef7f6d471af003db8874af04396c9cb1454a718d0eea7ac7d28e66a025378f145367f38bdf093fd55cb7c35b7fcbf2567322100082e0,0x77883fa10321465baf3ab8423ebf8c00249c4555bb877e9d82ad13a7de10c20e4e0df894b3df9ca7cae7c45a4e8a6f5cc8c7f389418c27093c4dbb5f954f6e14b47c0afe0,0x58b276f785f01845d7aecfbecb3d8023d8f343cc2e0eb4fd3cb47fccc5cb4d71fbe0afa91f03395c9b4e73fef79f9c75166f221a3735808bf256c15b20,0x365f456e9c258888618478a89adc11d6c88ffdae446df1e0de5f244e8b2a3c20e83d793678ffe3900b37f04f56a4066a6a0c6b1f69f0422ea6bd530d4cebed0819de13158bfc0fac655b835ba0,0x2cf2a2b3e64cecc7e55e1ca0d3729f4431b27650087a3c3ea3de3e76360f8e751bcb141eee715b67e7a62fec9fbd834fe18aa7dd14ec3e7a0,0x2915afe24d0f86acfaf1e5abcb57fbe30f12d4e3d5167b205083150777612bfcc4000c1cee9027cff5b30c884bea454953367a80d8397eccb597a1fdebec037699ddff0c483ee857034144e43747cce0,0xb73269cda94b72471bcc401521f158985e9cedeb03b4e3146c0d934c9bccbf972893ded04bddc1b0e209e3fa3122acebf00ea10f4fc68ba8573f2766cd70cf08997f9080edec5466762cb21edeb29c84d20,0x2c73b7532a19919cf42e04d984ee9b06603c6e55f6cdb328efbef4dea55a9c816ee95719b86a291fe6320e91d0c00dbc525fbe609057caa5f233b533c01e26c5ff266e5d45b862bb43048e320,0x2ad81b8c5214f9c56c9b4bdd10703f170024b5d601f59ccdbbe0f19ac655ce8c795f18264ea5d6d63825b5891c9c36563a389d76fc815ea4cc46da2b1d4925e43bd308525cbb070184bc95520,0x6d8cd56ad248b6dc25de165fbab4c8bbdb574c5badf36a5f153e2e477b529ca1319f1c7ff2c2e1355c7a55b473fc3cfc8ee822151f3cee4673d9ea6395691af9fef8bf5ee9bc90bca13e0,0x11a6b9b0642efe3775fb9f31726881966342865c7c0f41787b79371188b14f3116b422b44aa4c04534c6a666cc4b8a52d465d6de92caf37b32f498dba08781559c1efcf63340afae0,0x40c0e2f1ed43752eec84388227e76ff8ed261ca6ab1fa40492c997ff5b28f58b72fa3386467078bb10f]⟩
private def e138:Entry:=⟨9,128,0,[0x18ac38c03efc96dae643dde846871155902a18c9e38165a6f7aad677733ac8402d8b76aaea04a920f8901879a82353349c00a0e2c8e5953bba2a30d5f425a97fd869a2b8ef0d880e3e6197eda3f9d30e2dad2320000a0,0x202e172f4782452ef707415e537943e212c2a392010a3d5043b933a365f6d7ae8f5cee4f899bdd40a3320d90865e9c784da558620d3da7a45cdbae31242147e96751dc945ae8a15c2f5ec40791eeca190099e0,0x87b208e0c55d514b8d12e1b5b71a6acb61f513b916c1209c924ed5afbfece85e92eeeb79649c3d1619ca436c938511b3ba24b8475848e125390c29b0b1b7f4f8b1871471352700d260,0x21104e51a39d680a5a79a0bd3c59d049f51105149e197c803baee7c625d63596f97238005dad134f46e6cbe263b2e413aeabc44e1e4f3dcdd97114a4d3e0d572b4d7e950f0357a0,0x1b335b83f102094efb734699f60e3e16f201feb98064953ad351b2d6a5b754368ce931e361cec851aa38824cbeb507884234bd7c3d606437b60,0x4a6df936f3211619fa4450cf59324c09fdeee0df52aece1ba67133a204e23228570d67668c4281586d460,0xf4f9194da9afe775cb17b09cb487f685ebe67192364431e18865841cbccdc28a584504771c9b32c52e87b2a9822e5ac0c86c759b47f7a13881fcb02798b3ba4193523152015a5bdad5158033980fc0f01d904c6dc60,0x168ad1af88fc7ccf9474b837f8e3190dafb83f7b40e517548fade654ef12e9b9d5c460971a86adf240e6c35a5fc2ab09f154bdc7c7089cec133e801272de97b14140ee126ba417c84aa0,0x388f4198902fc41f4c692d1b4adb252b07039f07707a1dbb92472a4691ad2c92e6fd39adf104e192d780f83145406a7dea97b00d49f488fde280bf290ebe253b82b2608e2e0,0x46c756383c9144caa280a2524b2d8b1e3bd533a8f0cf7dee1713fcfb2e36a47231cce566552a50b361425c7c2e9da2c277c22bb4b378b5957db50b77864c1ddf607b237a4d80e857094da0,0xb7e5395481688390b78b3221924fb9076e7ebc4c131c027466a31adad8a64a57b78ac01d3c1f4e44b090914a890ec1aadb825e5d16693f7afe8cfb95e6205bb3e2a9c9a0014168a06a0,0x2be8a1b26cda6207c7ac44c8bf3274591d0319f0dd16545016ce9b238f8ca6b8fe5449c62b290dbc339170e2569355fba4cbf29ce9f0550d7e0b2609066178afd0bc9a8598a8a20,0x7265f9ee21b3e027aa58e313c12c5300fafd7b31658648d2a43ba5920b30d0e5f544fa110ca1a825ad5c160810900c6e347969bfda7bb5263abf7d045296cb150aff20,0xb9b7a1fe584fe9a4fc961c2a517a352338cf9423cdf41f68018bdb8b48f2621d176facd31345a8ec01c9b8f931c7bc45424ba914]⟩
private def e140:Entry:=⟨10,2048,0,[0x48c530511c084d5150dbc1bd81e16aaaabd4f9566d4c02505976a170fe6bdd203c11c70ec2f44fec42796dc1e76a6995d60444e050d82e24222bcda4f28917cfa1e4ce51268c8f97f20aaf00997b42bf486df0c507c00060,0xb2071a4bdfc36766691f238a3c27b62a591ec53c81905c5f093bdf2f885e17df9c0c0a8d2eb5999e51285e0429601fafd3b867f90af3e0951c285001c7d3b10716f3e70ff84178ce81562e197ca44b669746409ca0,0xcf399bc44cb176db0d5a471108fbeeab50c0834bb108e2b377c3f0e628e7f34b7879b692e76d54b5c93c62cde8adf54684860d0661e535d8e9b3a91681cde44824063a81e9f6c83b06c17241fb5e49bc12b1d77057df6b13b04ac0cde0,0xc30070c47263e1e0f45b0caee8815ef111f4e605c9218921c429ce2c8cabbd5a7aa057b8e3d05f69463ed5384f90e54f868ff017528db4dbad15187c096e3a06d0b3939acb8d17251c4c637ec06929290ab1482c7e0,0x545881ada0924ccbac8bad34ae4349420f502eef39c8e971322f57a480f73f8bc620451e0c5b71146f9b02bc3ad5b6fa5cf1d50b707bc835fe4ecec3e704e6a80d47d4679b530913acf89a2f29bcb74cb8bc3b68b48436d60,0x3321cd76fa38ea6a8bce93b6d1066f293f55129859ad97093d1ac3c23ceaa4eb3ba1c5a8c8351aa44b1a3c76d05791fcacdc1f49af9c2e305d4176f29341f521a61e79dd2d6ada15ff70b8be8d2cd6877d63cf941e0a49295203cbe0,0x15b77fbb52faab1637d242112e07f3afd8c30ea521701ac3347f6aee7f44a0b50bedd9adfd09919aaf0944215e07390e315a7a4786201ad2fb6b12d50bb850d609805106e2a0,0x201de3abaac9e8a950afb9888a744c004d1aa93f9953c308a3615f8e370637d744d4b97276f2ecd7c083a7dc4d9b3f23fccc74d64e02f2b4ac2d970e61910a32ad2b4f9a60a70234a86eaa0,0x7689aca232484b308c6d33ece7f2506483d95dc5dfd81d22c2f30cce680413b02be756ab469cca4b571dd2043c5aaafabe1d0dc11a87b8b27332ac130d20718c6e21e49a2b5872938c53462b7404f254d9ef4547cf60,0x12c6791566519e7c9bdd6233b1e58a38e158a56b76bdef2b6cd1b6e856d36c622421afbd22711d135defd9ad0de691886d0d5a826851ef5e8817f9087e9b737c535a537d2ea8414b6ec8ef42a319880755850bf91b085020,0x17965dae3b3c70cbf01f38ea890b0348deb68f46ad92da401b290961fa34c11cef873bb0c0ee4ba7971bf28b8da0efc8e779efcb7a4545fd3a71c01f16caf5db40731fbf0ededc61a577f044400e2f3b68bfe5188e1e0,0x2b4da76ef5c57bef3a2b9f1750ca1208c3029957f7bf58ac0f0349b1fc7947157402be4c517e43c0899bc98c17f7b136bc39a2d8d1e486c36e5d1180315ade2198609dde8239cbf90ac921f78a98b0998248096960,0x2470c4135c6357790ddcc6b5a9b242ad4f85d631bb365b8505bbee40e7d458a32284ffaf5e9f7e287684105a86af60040fe4c37cc127742833e3a15fc110a3e5c097613f495e15f50b47488b22874c79d8bf2489e7a0,0x88e3b72084cc6d5ed3f49ffc9ca69486c17068b326818abaffac8bba9211f77e7b1c2ee29fc0adef903811a244381ff0f561146f89e2d8337c985c297f69a58ff346168c1bfafbf68cbec158d8b97ed49e5a94f0a7620,0x646d8cc87bf38e711ac8802aecaafc3d69d6d1c3654ac4c4f38fbe8644da435be1a2de99b9ec1701aee67615bb5bc2dd62c1f3a29945db95b016ef5cf1a5d229a69d1bb194c2290d29d88e80346fc003dd42796c703448b3720,0x72bb37c461aabe92f4b5a2169310c64b3a992a4af3b111fdd99c2ef5166e6e88ae0689030bb9cd]⟩
private def e144:Entry:=⟨12,4,0,[0xb04e99045a4a38413e8a67bcfd2e3f0c5962d70342662a53190b150657b3dd32cbd22c80c14b457ff514400120,0x19c76a967500d8916bad98f9e72c727161c6b5182cc3ea685d5c5be3e722fe4bde9898ca314fcdcca61e9f1fb4d40f060,0x739048124509bbf3a54899059dc5814a3a8483faaead7864cc3d55c6e94b24bba8cf7bc8dd2f8d13f040a20,0x22c07c4ccfdf3afec768b7e99b3df2d3ae437dddcce2ed10c46f15d60901cd3660dfacd8fadb0d3c9d4df1e086920,0x132631e7b9ee2264af33a3e1c095f1186ec54889b503eb24bad6c1a9661733fd268e586dc4df9a07fa4752e5fdf2037a19496c20,0x1f9b2e56b1e949174817e3e7f4e77a76009604d7783067228b010f]⟩
private def e145:Entry:=⟨9,8,0,[0x93ed318b5e5ee0507656473939adaf2e510f8dd18db57ed3af54eb2ad93a3b8ba3ae5f42bd2e442be38b235ad5e4f3ead2046ed81d169d5bbf835a400060,0x1601573b7c90a9838a9ad3adecf1a4ed55d074da2e7766af0336b43b493fae643a53ae649abc395238d695885e266d42d488f8b444242967c48816c09a60,0x14dcc5685440cc9ca1080e017cd3ddd29b64152c386e5582df4c2e95d95585f1e2a5fe71e04eb1c7175671a489896d46b68287dac44e5180c160,0x7cc419f55d7f69825c870e700025d1688e66c83089994abe82e48e8e43837c95bc85ee5d4f951472cbd77a59252b48f9ae947c35660,0xcb4ceff673607b3989062beb68f2b7f29bb19f71363923b061276d6d19dbd736ede065aec45e50f3848345c3fb60,0x130d6a5814a0f5822d331c57c8a2da7a013c43f07ad94db9c91857c63d93d177a1a48232b1d64646058aa40fd389b561e2a01ad40724ad2b07d1e0,0x1930c41818a9904eb5f7ada288ac52cdedd0be8e6a71d668b0b642d634ce1f00e8d8aa4c556e642b2e4a836c9b46ca39d58301a484d7428869a0,0x526fbd9406e829924672e54d334c8e75e00d8a53d1cec67828d0d27d9a096460033d35ae29df28e002e5ef48594c4939f7d8a306ccad6513557c957a0,0x9e0565100e94f0364ae2ffaaa52c5c04b915214bc706570a15651a968038997032e8d9cc570a094767b5a1c7354b7aa96a87e8c30863ca57b9bd76448acfe0]⟩
private def e148:Entry:=⟨10,512,0,[0xda53db2d93a903b6599c97e8e383bc11bda176bea7c9887bb09df31425b872c7c2937de2ab0a664040fbc79e7929c4a1ee66357d672cbf1d8adc88ecfac241397d6bd74724dc6a26d00c4b273ce0b3d000120,0xa3ac0ab7f2a3fc664f79320c1dcbb1ba551609bac1a6464c35ea35b54ce5fc877b3ada38436b264ed904739184674db6f056b2523191ccafbd5b3f95d29f8f9aa97b4eb80ff9f94e78f48c09ae0,0x9260ba55aa99fcfb69a2cf264fb9e3f7f0b162ee7ef38d7586c93bfa8e5466232be890130ec46beaa2c5881df3b59b16666322405d161fd0ea876dcce925093b63ac4cc3fdb92a0ec3d14e8e4a80c420,0x30e138c632303f3e3529e25def38a25d4430718090b82673fe26cad2b95ae6a07a823514d8dd51a6de56825734ab0ad056e6e99888346a774999e907ccbd4a742a71efc0fc2cb20,0xdb25cdf25fbb895932033c7911a9d45e0c37a975d329f887ce152ac1943480788522f011558abace8e3b07a48517216d2657c3435addf86a9d1e81f1cdd01d52e324a1216859c2f03c3f036860,0xc23a9c0bb8a61dd40ba9dcd4a02903ce268826b13e7e8b1caf238df3001cd3560a5a05a02ee0571dc51eb79c79b829fd8d20c050293b0ce982815501fc5ef843cac492ff2db66f87500643c6a0,0x1fd8b4e8cc0b7e3cece37d198e9089c16cff59c90607906eea3c8b2f8314d7b0bb7099549c241dbcdbe6fa68e70742a521fbc9dcf11ed3f06fae0,0x1e2beee54846c7c53ec806fa05109950117fe8ddb3d2feae69550e3fa7aaeb1e6368cc43c057063b5a2f78a957a8cd90bfa81a07e2a9c771230702e0,0x4c0c6e6af9d2a99f81acdbe32d405ee71caae4e9e0e4a7e9b1ec02a5ccaf803844a7e948965eaf48aeeeecfe73630be87ee884777c35b4f25bffbeba1d1f6f2f1fb81c27d437b66c2e42c7cca0,0x42f12ac8d7e734a841a91c71364f084438c66830043406666cb97b65b7eff0a323cc274bf7bccd3ca7cb5acc8e6903a6d72519f8b5884759d2f3a59e4ab4968474a76a4278344af6c1602084f60,0x1476d55cf94217c0505e418106e66131c69470acc3695c7f967f1f14850b22a5794ef94e5c1caff47ec106dda5b5f933baf2e3b39536eff68cec4b7128afcdd4c3d4217893de0,0x3296bbbf0835b838a535d46dbfb3129ad032fe6d208e3a98fc975f966a78bef026e9f7906b79fe1194ab15d17a0cb1d172769ef60a7669242a3dd70175e4aefbe453288a7200149a660,0x8023b2daf42f5db840ef5ed89c22603f3721d91b7366e976e9a79c55975f16cd1b700bbd8b01cd2a9a244a0dfbf27d21df94c9a1609045f9464d10ee1f2600a22628d6b72a180a1320,0x4d8f5ce6175b84ade46e681a6fe2e4d89f20f54cc8138abb1ebec04e3a2ed13b6c071a7b9cbc207b5389a8aad8c988da166f8467b3f9c12c537aa4bd8728cf47b6759c9b09f3d5789568a9720,0x87f5cb17f869375dba1d02888c807d21e88e34188a0d936b8513f0dcf21116286232eb87884d73687ef55186081c47342306eb4277322700bfdadc02a0ffbf6e98ad02894604f1594b57a0,0x77d7493c85dc061e8adb1efcc399ffd60b8ddb320bdec8]⟩
private def e152:Entry:=⟨11,512,0,[0x1002528e4542599162744767172d730b805c5790ac3e660284e061990dc46e72864dbe5595d6f007d2b0c751b3dd77de758db2189aa3c5853b621617e8c64c321e155400120,0x121c17e975d2e6ff3e4312e238523615111828da4936ae7ed94c3d5de3623af4171261570c0ed97cfd1de95d755dd1def55e8eaf60cbc8c837629da3ea17874924ca01409ba0,0xcc6496284b1aeb0a328bcc9c92f35901e866859417380fed50a230d42001d60870352d9b08e5b15539807473404221b2ce0019e4b008670787c2860c997cb25aa1a8a473fa6e01faadfd211ac0ca60,0x417f821f127845fdaa13f4d5cf54959df4dff9c6552cccf301b01111d8d331ef24bee990873c2bc8e88b37355c30a03ee1182c33b4dff11525e095b70b96293ab9b00c82cda0,0x1b958e6c5465dd8ad4856cdf7e7c15a0c57ae766faba6d3fe1e2d376d2a60e660010264e4ec4fde5bfd49a67c51728aed7b2be42d3130d288519e4e67db1fb4319b4be8309436e60,0xdfd1b22dd557256f47832582823db0f190650d3946437f3999fc661043bce605ae9f528a622dfce41c9a0f753c04a7f0793162c6de081379074d8d0290c7dadad768ac58bf215416f84673175ea4f83d0a0,0xb35471c5cdef6fb66ba5c534e57839d5bff216fd3b31479748e2167e1e36e204bfae7e07aa4dccbd277316eaf289b0b049c70f20,0x6f31b766c7065ce36e63404679dee760f223d3fe0bf275fbef65897cbc1aca550377dfb554f0c98e24a24887cd8e47e87a09bf5ef48cc3f4d871720,0x1e413a881fdbbf638550b61237c94723ffbe02b20bf0e6aa968f289895a12b9505e710d9642e367fbe92b40218385a01fe911acf057030db7edba5a5a3e500a73a01f07d9e0,0x5b7098113cc021f54bed7b1d72c1effecaa1885a809552d1fa55d03d58920251cf3ac23ef8bc281f7999c95d49a5ccc38b4591533d06787418a693bb04797fda10885b60,0xab4b2fead3e2c0f58891a1c38919a660d18a9778afbfb81b5b9de57dfb0da498240e5d6d537e02e8888dcd88be9ebaf5cd44e765182181ab40acac3b0f57d148ccca0f7a6ee1185948e360,0xfd2748114278e7f33323c05b09570d3fdd3f1ad448b3d0805ebd639121977d9235e242ae91511a542c73b0bda2997ba7ec5aba8cec734b93ae83c4046c73b1aa224899c60,0x6c07e492d9d6772a02b8cf60a919d1466c58e78705d8b3a85090025fceb9ff167e4db2d7eff6d672b850ec2c7381dd2f6ed073c6cc0a227ffe475cfa31ac530a0a60,0x53b78bb6dd0e232b38cf8affdd8ee71f6b6a8c6f61786b6465366e9c0648295c1288c439c88dfe5c1d5bac1ec86c1b2a85f6fe15672810a2e0180809091ba5c3d714fc19ad14a8a8860,0x27a5470421974ec16b869f5bf4e8ac73ec9857e76073822be75f26dd312de9a79840619f99e1988dede547f22bf3798f4a2ed80b683fdeab1dc2675c84c36a0521359994171284add20,0xbb5114b16269578a997c006ef28b82fb7075c6cb547513151f8a42ca1cf2d5c3d63c34ade7ac00da79594d5d20a6d9fabd29253c5aae9613d6637f930885919dcf43bcb6620,0x95e731dd7df80eb9d5b13dedfcaba3c1cca9d39b035538ae1b8bdb4a]⟩
private def e161:Entry:=⟨9,8,0,[0x2dbf53be04dfbcb19ced490a7d04cf9b161c880e110f1c34f69e8d448d17d84a1a4dc2572856176b10c0da358509cdeb58fe9408400060,0x4352b4720344a4b2e299c3f3757db0a36e6bec94f435930a23040f37673b02805b73836d7a0dbbcd20d7dabac7312a68c519a003f4b4aede321c009520,0xc22e44a546981edee5e1fa7111071f1b064c468229430f7169a05fbfaf4584c9da85516d8e4590bc7d67eba1d3316833c96b65174b0b40bde0,0x16b8316f421ab792439dd28a424c484af906cff90961d7c15a478df90194a7e40db376746384a9c24afd0f55542d060,0x57408f86f03537fdb5caa361d43b88463cc786e5d3f527b804966345b3b236a6ecc5975462ab109a50eeee63a3704c69206c37f0680bc36ea0,0x3c7b44e2616b95f06376c814cdcbfb32be6cdbe9b0dedfc723dc89993e519ed9021da40c6b2e7a165357f1e89dae982c396a95420084520,0x38e635c10d1fba649250d53d36852077f9082189bd8296c328fe6a1252cd68885fe6fcbf53dcb9620756f0c22d33423c4e6dab0a493ea0,0x142f7f4e88e8574d6dcaf496eab090a7bac691b7e26721189345d1dabdce025cfcdf8fa447e6cc3a3e9561db74b97f84e1f3ec26a6b2fa68526ca10e0,0xcd1d4bc21a4464d1f480b8bc345]⟩
private def e162:Entry:=⟨10,8,0,[0xacbd31ad9d3b123c8c13c072e3a1f962dde3df2d61493824c33839b7ca29eb43b80909749c47cd9d36d4e5f4fbd1f400060,0x9c8a404f6236048d873b7d829021f99d9e3fb9a03b812246c3bfd2ed30b273b2e2a9a36010c51b72eca5907621c831c72a809ba0,0x12047ef5e1b4c54bb98bc14b0ba4f21ff89f84dbce046a9a3f05d176e70d185a609f80dc5f6e9e737759819931a900600cf60,0x3395de7960f14f523d7decf30bf83f34898358ae350574a1373377b3f012c7700cb0178f4d6c6bd129a244f629a8b6a685748c35e60,0x20597711cc89417d51beab61f6c327485255c2c84e6045b5e3a2c38256c213ace54c4af2600e10ad6ccf0943eee0,0x15d3091e9d37eebb5acb48ce0590ab0adb73aee9365619f06db76fac75857adb36e4c78ded96f8269d706065a2bd38c7d1e0,0x117100f35932e7e39b38f7b5f7588e8831d0ec2eb5fea74f584754cefe97c2267b519b54f2a765442e69b3a11e634ee104486020,0x102c8d323c1abcb62e894e6d5d1985a7d546d60ff1645f1e4f93a3e72f3c02a60364927ecbbcb6f40cec94cb0b0584cdb17f9776cec51494aa0,0x499fb04f039ed4a955d0098bdc09e4fe92b6a45f7e3706405ac4921c1b8b53df35517b785e2f88e33e6b54761803c91250d0a7ca0,0x1539b7f583a27068e55a86be146bc5acbc387]⟩
private def e164:Entry:=⟨11,128,0,[0x3557dd3f00e23954407462be0dd4afb93fb65992f8ff5a6055cf4c3d6c3f1bec9043cf03500dc13421cc47bc6394620adbac5185de51a7f20e6f3035cf10760775bcf234400120,0x6a77f56208c659d1ef8ade46be6d5b6e680c60e1bf6fdc7e378bd316910b5ec6cb8972ae4d3b744dc26ca6b5ef904f5c7a195ade816ab4119b3a9acd6f851f30956b02009d20,0xccd6f4e369837e71fa2ca5645dcdd2ccb1344befaa6c9a3db046e76e9332f011e6c32555060f4f0683d36343f66c697fa7e156be9460ed9f5275806d2f000c0ca20,0x7037dd2e8752ca250e6dcdd9bf75a09ba7a757a649267bb442425269965b417d71c5ef6274eb0eb3cd9100ea34171ec9b70d94c5c0de5c9d38f6762006a114c4689803d835960,0x3b7fef67f76a628f65cdc4cbacdd4cecab7286a44af55fe34ee9a83b7448576ba896d35fb39b2394cbab77fb258c779872956438420,0x4b617fc87089ed0157b8036ec31c5977d1c0c44533f44b44f4db8caba77f96c9483f2f17433094725a0,0x18b2e88d0a15fa52cfd474332bc7e36c4aceb0aa9098087245b28e300d07274842835f4109bc111a3b28dedcc95a2456e55c5f6693c9494bed2457b7c6e8ccdeddba1fc72da0,0x3ec64e8d5a53e76ef24e89a9adeffa923ff20c80dc867c3330458e342f66fd5970bfa14f0371dd84872d1cf2c4e10ea0b2982d8488066394c28d1e2ef622e5d45ba76c5a480844e0,0x1248d2849a575124fabbe8271138628dab293fc76f6e91dbd39fc1013c4028098802174641067a5c4c378a848613cb2dd9df02f13d0a8f03afbc468322eb08c2e144708dfa0,0x229a2c43cc002d7df6de1a5191f22749c7d01c946dc0ca2fbc93ece00367098bf58310740d77623200ee566cb16f6c2ba3be5399cf06a2f38af965885a6ee762893f2f494ee0,0x4b136fbc7dfc2f200a3c98197d52ed1c86a3df6dc32832105f5bb9b429315b5e6ce26c284183e11f279bcbaea2a1fafb9e7d8c1177c058834fbf471e44f2a3280a0460,0x2464a2d929409e82a3a4262baf4c943fc65bb961e1a458f3294ee4cac40a4979ec4b0e70ae5932d55e94f5006db1e77cf7b4ae3c4d5a85bf68b008b37ffbcfb910ff4e520c9468a8b60,0x4ca0b98ac5834b5f0107f350e8c91ad0340e245dd18468cc21c269ee2f69054fc8276bfb3c1e492e63fcbce4013df1c46422e361b1969c10b921e4d822a04d186424b3ea0,0x3a8e3a57beea09e51a10e999b33f7d466b770539e33264bdf0a]⟩
private def e176:Entry:=⟨12,128,0,[0x607f4426697d22de3e278eea5912c847c057d851e12cdca19907faea956789aeb768d03f840039653937ba61b7465c3876366999e100c400620,0x1984d7b11998cd4fb6e1b4ee16be8bdd8f9985e61f722e9b6902fdac572c93c4b86e67096cc86f030e8a8d1ec2539b687eeb2079c51d3000aa20,0x15a793d305436979cc53ebfeb04e1fbe07a8c06d4ab63d4f1ec865c6c2a5dbc01df0294b8d81fe7dc6622c356c5de5759ff9a8a5517b4c40d920,0x75e8ff4e88171b1298c63ca2ce25ef9bcd4a6f83030887adfc7366d83f9cd0f6fd5ec5126af557ee41522f2f9ac3e515d0a60f61c8160a0,0x638fff74534ef5e2d11de049f2dd67d58d3b1fe7184ae07c7158d90649baabbee06e307405be8b5658fe5a6ce719ca001f889d723c95633b037c60,0xce865e54669183a8edef697cc4fa851f32591cbeb48bb8a88a5a38e4fd14f5ca576999349617412c72fe0,0x16641291adb148f70e3bc02fba4aafa970ecaf8234edc0bce402d846b0864d76fd71b3b0a0938a4dded0ed5835e945423d2db94687cce0,0xdce8070ffc63639efa43fdb017b3c00b4ee453ee3ff6f0bfd966d0b0bf15e4102006040a95b8682140596568d69317b1fa40a201b9945483520,0x322beb8ecc0797845ef661430e6b03bc375a532fa7f6edc0ae9d236674cc5c44ea54dbaa794d5d08434d16511750495ca538cc3d3f588150880e0,0x7d864cc1ff5f221331e850b65c8c5b48efe2e9dd9c474f94fe994fd49af992a8f1cad5425a1f0face879ed5a960a350bedd7912401ec90be0,0xfcfe48dbaf66c4aeea40323818012101c7b436182c385a0b8aa00f7e91bdb37ba1fbdf028194e98b1303cb9de06b636450a92d9283fad26c96c60,0x16299dc6a8e3880d0484d83a46c9b3f245cdb36ecc4330a232e171ae0971458d5f3f90d2a6ea1feaf1f797f981da334cf21e2495c52009e720,0x69ec90417c633bf1c8719b0c59ef47fb5fddc0febf6f8214f9be3efd49ca76710c0a9f619bd1f4603a455e9e5b3f21bc5ddf19c65ef5084a7860,0x1f22fb299f0f6ff52e9f6f15ce84e23a7bf224200919872ee128e74cb14ad5bfe3d2ff493c5642875904d7fa47d9ef695fd4d3d43c04bcacae0,0x166e24c4c5d4241ab473cad387b64241366c1aca8c8a07b5ded19424cd95a11c4c242da19239a3856b651dd003e195c93628e6e56cb21e0,0x60cab6db741d7f3459f5f2341044e1e02f7e32e99d82e18921abde82dde25475c457b9076e8258a3742581856c03c519a8fe6c3248400cb7e20,0x1066c34c142e5bc27590c0944]⟩
private def e193:Entry:=⟨9,8,0,[0x95f9b778c1b551a4a9cf958e4e6073001d942100cf7c3ae59c88d3ed6d8d29b4e750e2c1ca43e8263125a88df625646b2a1a99519576b4edb540b63f800060,0x22ea0df07d2097108f4bc94e5efbc86474d3c9fdbafb382cb30b69a558ee9344d7e213ae40ec42bcea1ad7e1a0937a4f4204c029433e213ac09520,0x72f120cf9be999b61d099ae0af76145bd2555a8a5fd936405446c4d98e53bce17a9e6c6da470d76898db34ea2d4869e3180d4a0,0x1af4f6a3d479e4be404ba46d2024fda3239ebefc1773bd9c6d6279f13546446ec695bc3a364a63ddb044501ac9f838f69849f6358359e0,0xca79af3c6b20c700516ad596c525b5faa284ca452b732dd8273714df78583706c6510e479a86cd7944ceac5201ff8608840ea0,0x78e1eb437d4d0dd665e82d3dac8ebedd891ce50a88ee59003259b06e89535812cceac57178fc8fd27a15048d1f94530f0a8d380bb568b4e24c84320,0x1660c5c871f77264c845786c469daebdab6df983bdd30d958f2ffe0a4477807b0987bfbaca8b2baaea2be3ad3eb2b1202f581b1f931093ca0,0x67cab148c84afdb3741af909a69b4b5e59b4e0c81649be286f13cdc33522147336ee7f87cdc2f43c39283be89e5f9cef3ebdb35e2eee5b0a7920,0x6308d1e22f8ca3ca3e9ac0eecef504696298bad88]⟩
private def e194:Entry:=⟨10,128,0,[0x4d2e4daace8981bab5b5ba4e131dab1f2b1dbcd33247034fb2de82ee584b30da4f28adfdfecbef14234be88eaeead64455a0bac9fcdd5a4268dca218109ab4c60279968bca79934e6ec5a2d2cf6de310000a0,0x1070c15f10b8a5050ac9f8ad7ff83c209683a54c06862119dd3509a160940145ce1baa4ad32c7c466646c7fe519dc092b1f51e861abb93d53cf75d47a3333c954cfa856cf54a8752a4b230097e0,0x3386e55558d614037023c067f2fd95caf0ae6452b6e658540a73a6435984f5620e168d063989071888f5418011252ebf6a0013c5065ee25da0fd13513f8b4c00cf60,0x1c1f0e19ffcaf3d8aa063072714d4a5cab62287f313ffbfee0f34abc35ab7ad9cc62e59d416670b568578437a1a5a7c340e79b5a6ed1abe407d2e49c8ad486232e68d1a738f582929435ae0,0x1b71ccdcd67346ee64802cbd4acb512593ce65e865bb36cbcd55e4b0c4bf54d4b041be58eb7a6be008848c44a2d89d282956e45c5416b089fc413837c60,0xb4e86dc93768b91ede7da900000883f36eb6554a7b7f502f21ff21ad621b9048b57b5386efefed2a073d20,0x2a258f584af294e561471e08ebb9da51b3be3631082619c028843592ccfd4f646e5ac9c59966261229f845337612db97d467e021e4392fcd86a75a7b2fa75d57fe86f8a4adbbd3bfd430874520,0x16dc850a3b6cf77a191aeedbdec18d865211c67a30e0ce87ce75608bc2d3e33abec7962cf36af871ace8d0aa5acc4bce127a9a14106ae22c3ff7f6a9e49621ac844a0,0x9a7d78f22ef5923a71f71c939742871a918edf1038c51f9bc027cfacbae76cf23b36536db6c4fab923eac80c5e93cd2d5d24b7b300f123efc4ec61af88d98690d9095d5d19d193ea31454887e0,0xd0ace8c32e521b5392cf259f31fb569dfc8a6327168ec149a3902280d5afc76e2466fc99a91d76d29a2b558c7df0154cc3f912f7a9e97530abdead4412af505afd101c52894aa0,0x25f91232d2d07d85fa10e0eb2cceb4bdcf7dcffacb95c95d6e487bb93f69238463c12b2a1f8dc86b053e4b6e47afeafd191a76dca67321c0ad6489f3c5f811073e495ef059ad8ccdd5a3f8a09e0,0x522404d5a55be566ab52ffd60c9e248cb0f5eabb83a12a82400cfdc7ade4b4119f1e76185eaea5bca49c634c06a35e5201f540bdeb2472b60dd77d6e54bef01c9dd40cad0a0,0x24bdbba7467ae950f4491a497077cbb679c77e5a7409f4acc444d0dd368e6dbb4a47fc8c65a72b8491c4d8f65f486d7e6bb4671d464b6a99]⟩
private def e196:Entry:=⟨11,128,0,[0x2b0658edcdc18e7ed76c98be3c72095fe8f52701594d02a0268c56c6c45ecbf5a91a02d919467fc89a8233d395c870f745e136a9eb2aed564f423e4f48605b0a350f72e67a4cbd541a8000e0,0x29b9256414c0199b0004ad0ff1786cc5bedebb8a9a51dfc3dc52e521ad36c5661b1fa910e5f873483b4af127879687a60d212c173e4afe0b465e79b5f7e64300a3e0,0x1ec1370f23f15eb5c0ec21b81c4fefdfc4967c2c01dadf53a7e2ee2eb59285662fe3b8944626603a469da9e145be04cdf29837950ec30ed2b93baebdd67670bc0e560,0x50e520180b0b25be216a23e4a93e33903784e0d364b52442cfea0c3d8b87e7d0f893f14ab256a1d39371ef1b29b494284d967705007af8fc5fd7fb0a3e8dc6e204359a0,0x79d3ac347d1b02f2322d6a003c9f29867253ca79b48ddbaf4eec83d02c24bbf6d0f70ddc02b0df60aeb241204fe7924f93bcfaf6438438420,0x5cb5b324e06b5640cdea6ebb362b5b2288d9e02f499e7f59d432f3889429f3abe8e3e0ff4e83e874a60,0x67b203a3184c752521667583b9ea459b38826a526c38ded6461e02c79728c086324c8c8fb80ce0e7c2d536013cab74e71e6220fdf8b139aa26aeb34bcedbc3d6611475260,0x34c579cac9ebb9644f9a62b782c2f68ea5d1bfefe5ba3763b63c8f3b7f0eb9b62de03d7d22f1b636a8a6246885666e0622ca44e7837b3a85759818b7aea4a24b2b6f2be0ea8258841a0,0x57c31b8d12f1a55aeacbab7b6f959b2a3df0ff64731324b9674e37324c777fbafdacd20873c4b5918dc5a4c0705b959e0296d5a90f1dd82a841b575ec9a263c7d5b9055cf63108dee0,0xcfa3a52006045e5449544154824f09bf526fb5c49b7b6ab41e9c7e2da9a1b3c0779786e9334265a5b906ed771b558d787a82e6fbad2986feb8f17837e1ff58e46a5f20fbe38a144494820,0x1ac41e0757594cd9556d729942f53ae286b49814619f3d7fb2f21a573b1c2c36088b121a4852d36b391c91208c4a7476ddab78ebc0d4aad03f411ad738b27ec0ca10602889e5a0,0x5c96db98e98c967da097558ae1fa87ed1149aa3a0359958bf045efe7d3e9209f4cd40ee82f5e45cb9cccd0ae9277a4c10f1c803e484f76ab0338f5c28da0e7d8a9381e4a7b20,0x13f7af76410b2df0a417a72e414d1b2fb10f8c520310be08dfa0ea1dd7a14953b3bc8f14c69eb51673c346468cab775e9cc7e54887997ddc652af2b5f198a4003a60030afea0,0x298c3ac6f1c8a16a574dacf67a16a6e746216840fedd46888036dbf6fe7366775f93040bafd2]⟩
private def e200:Entry:=⟨12,128,0,[0x17b25d1c0d9db797ce5b919e64269aa8e786558b77fa4cb587a524c61fad70545f021ccf96377c961cb35884080cd7fafe5511adb36a12400660,0x18fc17ae14a6dc4a93a478c8677b0027614a66301072822d30702f7cfcbd90ea5996805da1df86393af1ef03f1484fea585d8759a35a80aaa0,0x2b4aadabb35f777d668d452e1a1a5923bdb6e90208e5649707afad99279db8e34f66763656db5a56d8b4bfd4cbc8d868624fef861485a0e40db20,0x1d28504a265eea2b38baffc49971159a046fb7bf96fbde35f15320b4003137cdf19edc3bfa44454c54a2ef79bd85eabf2b65e8b1921416520,0x6cf098fc6fdeb0100c5d5967b1ee5d494459c39854138e2b007889d7a1209ea95762905ecdf9a155de7efe2de25629510b89de6759dd520379a0,0x18c9a58cc2c83977444e44b1b8540e4f0752fc0df67ce00d586f7d4eb246338688b9f7627c6305c3f419525c226c75460,0x67a1a9389ab8bef1fca4963e01a914ba4b41e4b2c5529a1a849afa574647c818f206d50a419eed66b5b22ecb10cb014d64cd7c9379f95907e660,0x9dec42b08b99c2e8e4f03784f17ee2fed7a9af4dfb43de00bf6c4456091a3f252d7e4c6205ce1110c102acaa87df4aebf1f865c623b885de0,0x86cade4f5755600de0055b5652a3f8db3d299a12c8e80594b2f166648ca4b54fe114a3d5c36dc1153d163d9863cfa2b68ec8c010fc8ef20,0x75d5186d496ac2371c5d892791c665273f98afb0d9f08b5e6a5f5e1b5c0f54f6998180ce67be4cd74dbcd5f13dee1fab57b5d980fc337894c20,0x858b550e554e4103778de52f025337fd4b03329e07b481448be3a2a72f8b53febda42670727c921c3c41d774a88b34814aa5a5b2509c0a0,0x8125732294b005e4b3a80b8ad99bb375a9575755a83e40b8d4c2d3aa6a3d8f32acf5a50265ea945c08ab13d0e315b8f8556ca1c20,0x1c1bfb9fae961017b27f4aebb0c29884aa8e07bc460251c2a1421a02a2739f119f254b2d253ab0f6080f97c925eac10f9916fda61168a7960,0x1cd7d89f4f8722c002047a2733d5085ee6c0b5287c6903fc53bd6e1e93d36a878c8dddcece3a7a457065b452767de664527fa6f57d602c0ad8e0,0x325aa2321b0280105bc5df7332f126920f3014f26f5d294019400cb01e2b93e39923bc16bdafc9b741c8ae1a650c645794198b3720,0x799bde54c00dca10c3eeb2464ac4027fc454f48981aa7dffffab68537c60a1cd69aafaaef14bce91d3c279fa370c8fb530b8060,0x9611c021705e7bb4881bca0ba77e1e3b161079352e198bdc0b]⟩
private def e257:Entry:=⟨9,2048,0,[0x8bd2aeeb878cc913f02fc4f4f5742faeca35992da41cdf770437fcb8571af1d0037d85995fdf323887ab9d217ad7065a594bda0c5ae2c7fa2f596520f179e295313cab11889faec43b66ee73f1ac37b26b43503c112b4982d800320,0x5db9d3d8c0a2b008616d6adc1fbcab5780144aaba558590b84d71e572cdc04a517c76215f57650fe257be8fdf04b5b51e3ea3369b70cd566026e8ab8ea29f9b9baa6d1725b62d23f709d41a7abbdaa3c32c764358f1837634f1fac61afa4bc591f59d39f75ecb252840b860,0x1aa7e5dc40f9215849c9d595da9c38a62e570f7cd8180eed0a10eb77a49583f9db3625f9923e1ad01ed3fc8884bfb3acf2932c29347deef2c0ec15bb5d7542fff34cfd60b36e60a58a95a12412d4a637db272af6e3b32516144182dba0,0x24f5b1696e0398e425cb1c1329c146ce4d8fd618d39206ee2aeef5ad1646dcb95c405677fb9164b2ec5cbd1352ba156993010b681b176f0fd21a8e98965cfad8445a26ad71506c65563cd7187a813002e3a0,0x143e551f44efb665d9b93a57ef81064441c78c7e395d4166cbcae75c1e41fb282aa2821ed57d3914f13ac80201fbc096b16c905c96d5c2a350ae70832f87347e012be389ef03cbeda41d8fdd921251fc34ee1c10d36a65cd82ce502a9ae388ad09b53c96d53f530357a0,0x1c0ac27db36da0f5602b427a7d9de0c5bda9a783dde8a095552425a8c9b771bc2913c5dbced3351a58254f6cee97c61bfad31ae9cab286b204556a3db0a6e731c4a8f6c6c14964653f0805bce011fa8661d22adadebce2692085f139ddaf21584dc75aa0,0x7ca4a3bd06dd6ae6bda3f1bc9c14814b7b2e2ca225437a2bc3fb8174f11795329df32b3855631d37aea10ff44bb75f91e5e320742a735cb5a27b55b26d168532d67e6e9e76be8f94ae78e4cdd89cd97ca0297a7d4fe909ce960151688b8741506291104200568ab5ac860e0,0x34fe7fed3452cfef08aecbb0fe067bc52249a673a1399218bad315a0de3bae7b3f58ecaa9e4225a6376f3f0f0c6c833e0bf59d0d51c66240883fd7eb493e4da0a96bbbb44c174955e7ed79d4336e7034cdc9c062bf835b16474002078caea10d2ccbf5dc6c8214495f60,0x8dcd520b9eeddb6577fe59409b67205998e44a0c24c4d7b4e831dbf8055fe3d2dfbfbb5fc51e75b52e57aba29939f026318849aac42927091404e12d68df9261355b97ce501b395e28d6fa1c751da245fd04fed999142438bdaa489bf1f76a2896141e36f41735095d0059f5d474aa420,0x1854dbc1fcedac9bb5ad1f263e71bd1bee007f6ae1efe49e679c57fd6e1346fcdb1615acbe58b]⟩
private def e258:Entry:=⟨10,512,0,[0xbb415ed7acf7e5f440a7f14b6d0ba2e173e5c4575a930c35519b43f267e3822fe5a3835ddbafa6b3ba077b8b304785e4f27832fc320eb6c1a64eb68799f49b3c21fdfae547e9b771fb13a2b800520,0x1d40cb1f3bb8a5a19becee40237910060b5cbab0405f039b35bc15ed3de8e1ceeaea362aadfbb0ac750e236e8c1fefe08b4e970ff540aca8afd7d50f9a77fa02441cb7822dec4d42a950cf6625d5eec08530c09ee0,0x5d12ecf0706602c093bc07a7c5f46c88af01efba8aa2673049fc3ba3ecdc6a89fb0b719f31748be77ff4529498e1316ac84e448c559459c608ca6c5bfd7f794dc2ee20,0x1f906e1b126c89439a5ddfd55707c7370a78c54e729257eeeb0b2c0695ffedf6c7352028d8b2a1017503d226bb8ea1c5963b4413045beda3018ce91659e68712a8ae2dae3be4a59ce3b188e7df0f7d65772cc2f620,0x2e404e77cde3009811bc27c5231ca11bdca1a170e2d76b118db83bc85ee3622f101c0068b2ee4422350263540c578bd891783b01cdb640759bbf2b591ca2b0a73eeca775be9e27498801c4639d402aa98b334043ae60,0x214135cdaaee8ae3a1374aa9c99f37e88a84be99c1f53dd6974ac81743dbdded3945b5e95b88e086efbc4e6a528ff27449e2a5646f5a42103d2dd79fb5297d8ee2e554c2b56ddbcaa35fc77413d363fa43f0e3302883920,0x13f9e26db396b319d8aefa91b44b5b4a505edc3bdb49a84f4886e8677474f5ec107f7cc86c8f941227437e99463e21f429dad64ad1c8ab16edfd862d0feef5384d438757577f986d6fcaa5e4c51025608d360,0x5583ad164b3b56b88784ca87f25202e3f9ef1abebf3f3b22812e268920e94e91760c35e6b5ce254852ff0cca91f2ac8862ff2e1c1e18e89d03d3b386844ce7c8934fe5485cb20a78415877ec274302f899fa0,0x15a45efaa3f00041e65b0ba1df5733a309af5a95c15913f4c5b83754cc1c998ca5e1ed3144bb3e93a728c8953231e9c3623f8003093f40a7b7379ef1563465c92d9723ae0df01bac93a680ba4b53ddc7819b8ba6460544263758bb5a765211cca8e20,0xe0dcdc4e97a8177e95e4e12a87c8cbbcfb793f4bc6c6]⟩
private def e259:Entry:=⟨9,8,0,[0xce35d9dad4aa3996bde4f6f9a3c4998c2a9df008f7873ba0d2e07d26d9e1c5c33db0c9debb82d663d9c704b6c12cef802d0135469ed9ad4bd33c000e0,0x84f3a86de4baf775a97997033e541665af03a2704e24e2ae2b1c24d34d1982da4688b9878e7bebad5d56bb38e4935acc81ceb1f0099a0,0x3f8ebc9c6d6d28be0e9d96e98fea512f65958fbaeec4c928c03bea8a76c01f15f93774f841602a506c4333e81e1e4ff11b290700c620,0x7afc77f7877af6f8aac0ab0c6a091248318e1da7c6da965b7267f72cdd2be10ca88f06aa0cac7ea3b9742c99f390570355e0,0x27165330f5e07b5bfe0e5ddf00187e56aa8fbe517e6aa4188dd40af899074318b3e45db803eed7d5351760aadcfa923b43f037ae0,0x5f95c06e27b8ed1098ee431b47e43a1478769e3c58dcfe5464b162e6384b8a432442f492a24c8a71dcf1d24f48c1ae04fe2347e460,0x11a512a77120ad2e91ba0f3a7fb81eb74d178e57e02efbaafa8d87b9d3c8507f15f15d1f896be5c755d80f47dca3487ebb53248dea0,0x78735485a6a35a3a43bf324780c07b93246dc5efbd24e1e9b5b82eb9ad436198ed100c8108f7eb1104baca6664a0789a360,0xa4b57d4b303a0b6bfff09a8121ffdac1662fa5ed1d11e21f774b5746c1516e6c21d30424ae3f2295f48f961528cda5fdcec40e30f330ca87e0,0x132e6bcba5ccce9c5288ae22f157440bc2c8]⟩
private def e260:Entry:=⟨11,8,0,[0x1b4752241081d48e55d62097b15ac9e73578816884b51a3d39e481f04df84e2d99645ec62b59733eb64244e5c653b1d5d4aa3b800c20,0x4e5e764853f36f9f52e49d0861296ba1f66212721bf47370a58717d1275ff802b5d3f78fd0089153c206cda1080cea0,0x1352d016d213a3295cf0807dbb2b740b47e7416d3b9fdf71ad3179d6c871742d9820b8e8bf53f0df840eee7b15033639840982ffe0,0xed35b68ba9bb6e1809e57c6b291a832bc2f42c1da668549c76dfe7ff799226f87eede25213149041b403dafe160bd19d485b2edf3d3415c40460,0x99fdaf2701b95fb88e4033568282559c5882641521581e474315e8575689e574564e5f5d259ea8903d4c463e05f1af61e638db0c26370a330d2e884360,0x1bcbb1e359ac7de443acf43ff0d72ea70d6985ac548ed692d6c05291faa7eb8f44c0fba06b17fe5c6a4f01f2e58cac2638bbf55d5a01c0518f04b094ae0,0xe0ae257d4f3f480c752acaff371ec335b6b6aa6c443d62f5bdf1544965721339929c96173e794f0e4dde5cd830d07283ef8cf7c8e9858d4d0415ca961f]⟩
private def e261:Entry:=⟨9,8,0,[0x18636b9c42de59efc236d30260311df3b31ff54e9557f9eb649def3d780ea1afa2f576ba4955b672490e900b31f87086cca2b31efdd1ec000a0,0x1028c7ec745cc7229f7bf54a29e2ef868de9bca443f637b641cc7b193cda2affc6c7b235f12e6abc4f71362670f89ff4ee08a1e009f20,0x2e795583363f71bb6f084d1f5179c2c6495e6dcae141d54a5bda95d09c0921697c7d9d5ec9b437a07414ae0,0x3b224b9349577d4df82e4654779f9e86b5007e3e175a76f092630e6e233dd70e9cdfd83c3048ca1fb2e51fb6fc2f1d6235836320,0x3c18a419502bcb5def73710d63e1eee3a7009fb5759e4530b502374e51cbec5760fb2e06c1b22ce9016582715947cfa0,0x274ee80ceba66cb15621e26ba2d02e1c2eb73a7c289e1b40d5bbcd0cf6831ed81789be466ffaed3012917a0178a392d356edde1b401333085120,0x399aff7cb5c42996c35e6bf702845383d38135cc3e8086a3fa3ef4ee7ba230ebd2461cdf1c2d015588a301b454573e416755c93d20,0x606699035c6e37dc0e4c1f615b0954c9782daa6f2db648c462d828a1808d12b7932706b2f1c655750f3b1f174ff9ff5e27831af220ca2260,0x33370796f13a102b6b086fdaf20896e2ec3fd1ff61382ca047d7be4a84450b70cf]⟩
private def e262:Entry:=⟨10,128,0,[0x4881504060230fa12daa07b8bce946595118d7cc9e2dd31963557cbd2907dc5c48c2e170046623e2e0687b7bdb76535e7dcf2b97199383174fd870dd4526e2af0e8e9e51e7a92ee42fa309a27734878ce4ba352400160,0x62705a7990cfb665567c98e31be230175efcfa9b12532deedc89aab9755c1e5593067626310b4b2854cf39611981182d3cc54470faa4609244daa50de9159d82f44927fc753c096e0,0xcdda6c41b6d25868fe7436f9be8467c65c630f88a707758e1983890f31d62091505587f13245be1bed5caf91d3fc83fc342b732e144c38a8d6818628d2ac0bee0,0x64a84289213530669f0d5b49f00f5552a847906540cffcf2db54f0ed3f108a976fb82c1dbbb0ca794dd6c8113b17fb6e1697022321dbf26bda90d91ad536aaf1343c304a0,0x12346bbdc3b38f5eb5a57529db4f6db7ca05c8a25dbc864b8528591e06907fc5c389adae907a1fe2e611ab802fa207b8cbe289ce947c0ed34f183b736c33321bb6b1c5e3b036a60,0x40abf43408946ebfb6cdc057739fd6537eec8d073e6f3081dcfa83d1d71d186dfdd5964805f6ba4340769e0,0x283832f85795e2015c411e267dd5d0da9a95644e18528960de5fd1dc0b6d2c559d5c0a40b5bc80702447c351ea2849566bc013d08894aecdb536b06c78266b55a16cd43a0253350771e0,0x15c343c4a7ad2b5be37aebbc3e0a1dc4c6b98cb4601e25393ce3632efd1fdba23f95bee9d7b375b190409f526160e77b503706fd39b55783627cc959b4052416bd501ec7e1a0,0xc5402c144c3b7dfe93e5c6b0256cfd20a4973baac976e395479a4f385c61d0ac87b4e87332490b73a2fb120dfdfdbe3ed38a43ade2cf9b010da47a8f307a58ad8cd532c84f60,0xc872cfa2f17e5f919508e04775d2824ccc106182e905ff558e4af8083ab29285e663cbdd3c532f96126218b61e01aa6ed16891acf207fd5d294c390645704b2fe3eb1d4048f560,0x10b6950b5ace938c837b1d61d976c424203dc98f4f12fba2d5a2def35219d70dea59c4df8df1d58b1b21d9e5e1914c96024cb3750ca794f792c8c1bba5d732a94c428c40d49a6e0,0xd9eea13c56a20865a7dcaf1c67fb27e35bd847e354179295ab9649a7f183adaced6cf26913d3cac9484d3a543117b9db434f75bac9a1c86e77906d041ab0014ce70b7888f2d108a1a60,0x936408b49cb2ecf964716bf685a3cdb61486031e29082d91e62314116cc1675c0a26e7072c5f60a495ef556bb00c7ac3cb6b8660038f223a03600e6d559bdecff180f7a7430ad2a0,0x197c94cce04ba03c121bc89689a547434133ab7eb724f0080408b870ed5490bb250]⟩
private def e264:Entry:=⟨12,8,0,[0x68a750fb78a131bbaa345e75eb9e034943fc6e3b4959aa718511231463ac4155b398a464f14c54417cef9c09800660,0x4b683ba1af4dd69725fadeb05aeeb7e8295265025300220d9c06beffe462ba3635ade20324cccb538e43c6555f5040f160,0x143d1b9ca4d305bc736b8c6619cf6134a1d3a112614f7b88831be40216a11b34557a314a2bf644379512ffd22840520,0x319a1d47d4435c2e7f9c809d479d16ffef36ef9c21ad0ad497962331ed198efa9a7e8ce98d64e3f5f22c020848e0,0x9fd36d76580f2d0b0d5388ec159a93730d885653896bfd4a423bcaeca151555d4ec2533e0e5cd351a511728c8df20,0x29f1e0582721b0d1b4063e082a76d0770231501e43621d9eee14e293571ca2e99aa479186795ad3cf189f2b099c20,0x47f69f786fba80fd6b5dff1bd306009e2b9ca50b7d66417942fa7d4d98c9e85cfcf08c090d83dbd76f655adbc9bf0d79228a9820,0x52d2848c3a1a818cc10c5]⟩
private def e265:Entry:=⟨9,8,0,[0x40681778033d48c9ea01091ec011ae1e74eab7679a99b1da66a18b0d8303460b848d15cba93b87906e28e4e126577464aa29146d92bc9e58c000a0,0x76869392b3f5ed54cb840ea9b23aa7a082b868707434fdbfd2b1c3594ccde209e1bcf1fc3c1d9a9a1dc0d97f2926512b8040095a0,0x88d2e9df79b2eea7ec7c09461c1b1a45f7913a40ef76ac57905c307954367ec4946d5839f556de60dabf1959a354a58a0339d5d6d5400c3e0,0x188020d452b6dac8c0d3b3c0126f81b27d3c68e061d9093899ed55ec1ee41ebabf64c2f88fe40ad455d3c435660,0x457e70048e7227dd5f3b6cc2fc3f5ea1708596a8415bb1183a27ea3d1dc12c6388cb040898c3feaa5b0dd1b9456743e05036aa0,0x12d434378c825c7a851620b48342b3aca37b8600ab841c4f40c21bac7088c8afb9fc6160e0413e5590daaebaad86e6a442907d2e0,0x9d51465bbbafa8419c8eab85b710c6bc5398311a97831207b742d3d08786f7f0459a2fe3ced1c08b4687cfe5a815a030a15e8ab2d8424858e0,0x16e5cab2702669e39ab26f574c20be41f19cfb8571ab6b91d1398914b57e83f8133fca4252681f9da7d9a8443dcf9636be08c50482a0f758f31094360,0x86994530fcde6b9381fcdb1b404e4c829733642c1cbe616f32270ac4b837099a208cd3798294a7cc4d0bdbf0977f6fdeedb672ad238402886318a8a60,0x19afe0fb238bf7c2]⟩
private def e266:Entry:=⟨10,8,0,[0x26e4d7dc96302786958b122285e80892e929306c9c5859ea83f237209092398fb6c6746e92bd83116f5baaa3d3ae2cf0a57058580ed91bc000a0,0x10c0f9661b968e314c7630092d23b1c8b7251dcc021de9db6e33d5d65d147850e9a878f60621d56d93075f2794c360096a0,0x1d866d6b742a3360667036e81f6f74e12632008a40cf29c96ceb869ecb5767d990a3ff702ad8ce1b1aee8efd50b6a0a4363946ff1580bd60,0x24e03616d0bd1c2bace39065a871db7d34d18fb9cd1e805f4e7653abb38037c6864609b6b5dcf4bb9676494573ad57ffc5bf2028357a0,0x4856616fd394b7b36b96f7f531d592c6e6b831bd9cc56ef4dec86c5855b394fbd9ba316b028857d8b8aee92dc37760,0x39595c42e456e9d989346df174f9d8348a4c31cab01541901453f2627d21b55321a809bcd2d979d034b718124c594c8fca74c0187c960,0x1aa47b3f175edd847ea427911a1e4c33b8cec029f77c9f8daba044eb5609085ead46b36aa9ef7b30fe0dcf0d3d36ab87d28bbc78abf3d2dc853e0,0xac979d14bf843b69fe29739c0387c1927df6148410e3f41f6767486d4d50f569882e0acdea51b4fee77797b9ba3a5eac19465a84b5440304499be0,0xd07cbceea86f7ecb2431c0e9b9678cb8543a66b7c70da00ca316a6c67c19d57d9fc033f02bc59e33e56512018b21bfc3a8709fb4156db1490a8b20,0xb5aada18ee7d410878d585d8b45938961607b1c9afeb7a6960b8b700d]⟩
private def e268:Entry:=⟨11,128,0,[0x13ec06072dd64c0a3dc1415459d3e7ad496791fdde2ccec958c9c32865ee54134edc7abdad03169a517a391c9515934ca5ed9edaf8cc706ab81161fbca6e936b84de61f02d400060,0x7db4917381d405f283c563dbd4c568fc59d33f1f9ee625eec55af3e3980863cd42741d707b8930994c153832d5248d78ce10ee3ffefc0032526a97298ef11e46553009ca0,0x5f36a9085e515a70cf54a6a2c742d56b32ac2fc5f089366b2c3f7bab4e519aba200f64ef70f0a1ab5b71c1f9257b6e1fc40fb279f00134bc2100dc60,0x455b6574d1f25a905e2b2c646fe9fc0fb1dd8616dad88fda1c04970cd2f65a591f9b61d66f8a11bb555092b795f99a8728da6d08d45b1931c4545e01e197a088357a0,0xa8a8d1cdb1d06f6807f199116e42c7eff2fc84ad9117917e66a15f666f8f25eaaf8212c8d3402a733580ee1c7441a766157e5456cec38e59846359ebec34c11437560,0x1174ea118c14430ba97f849cfc166f4b9f981a557a3988a44d79c10846ded2e89a9fcc2c27713477aa0,0x21724f8bfac09dac0878b609def1c7f725c27c82eb6695c617b9913b6139520f77aa56cc9c6c00f51717abaf65a751216e2d3844ab6b5ddd3bf07c3bd2c8782a0,0xd585caba84d0ef0cfd09c280ec95e595d338243f7e5359b49811b81639674a8794887225029a4a89aea78f8b9b555caa6ab4360907fe2cb11e2e3bb4298899ab048919084460,0xc4d4824c3492af615a01cb9b3ece3ddc8d406d5a82c5dc10d6622491d265596cc9bd49b201c2f0cbbd509aef6d0fa3ab90c5ddaf9b35450e8f0c955c5881a5ae70c886ae0,0x34b467d800df4f19863477868f2fd8bf58ce3c0a6996f96a0453061cfa8c12920faf0af013d481b3dd7f8ee239c3a4d210220b773ecd49371d2446285779458935e0,0xf1b7ce5837045993b41109c412b4978d31859ec82b5ddf31722b1fece894642ebf6d56a147fdbc88f7cf6dedaf2f02eeb501505822091208315f8383ba9a0221bdb101dd330c9a460,0x1f0a1b01192150b424135991d9780153a366226346988a4dbe1f148f47b99e71617e3da444e8c2aec5f3446e5567d0fec7250b086cab9186517322cc8f5218a0e60,0xe0f45cdd67555005aec1d4ec70ba3274948147475fced3a234bb995d00eb9975242e33149fd3c9b5dc7797d8dad29e7369d172cdf1af3d21368692c744c27f5d5a8a8f20,0x40996a283d0015ca1ee6332b82913465691848396bf327c7476b98114d01218446f5d7b3b4c2ea750ad0dfcc1eaa1331544b6898]⟩
private def e274:Entry:=⟨10,8,0,[0x4d0a448a2acb839ab885839a75276ed4f149bca686290902b4cceef74735bc4c3398cd3d6a5c099f5242ceb8c517135c00120,0x66b15a98989ab66baedfa8e1657afcc95f99dc8cf188c42d31a7dfb35c090e18827d9569dead49513faebd0cef6782ee11e0e0097e0,0x471ccdab41da163feafb00e36610814aa5bfd71771559ca3f1a9e8daa17d641da8398cd67874dd93b67442cc392852b349715c0e020,0x4eee315ac24b03f2ceed9d126947adaab15db01345ab6a785da16691ce16fc07797808d805b308b2d175f5d4236004e69a61b435ca0,0x389c4104dbc203411ac13bc77325860d41f9af33ed032e9348d13ddf079381467469e81c4784a0,0xb477958c1b499b3a0094a0ce25e04b44bc06be7123485953e297033ddcad10fd130f62d57975015923da1f27425c84220,0x50501a88d5306f9dd6eee8d2a145aabc9de2c016ad1c4a74edee3ef2bff1445cdb2ba4178be71721b105b7a9b940326f369d35db0388de60,0x13fcb07573f520095a11ad25e8232e97db1d15af639a1ff0ff62bf20608b867035b6f7aa992c33c1cbf26442949e4e0,0xc467c25484e9e9ccdd7852b0f69cf4aad6235ec0806b136373c750a47813785581c3702fd20f43c5eb28a181fa6f0ae0d158a9420,0x191e90ca2a7237608a10a9ba0bcbaec6]⟩
private def e276:Entry:=⟨11,8,0,[0x790ee3f30a830e4ad2e96721d9fdacdf89d964650492eeadd06a9fcbc6c666adc6c5665e3d6221265383d38c59d4fdc84f83c7051400120,0xa0b1744238e6df651caa4b6c13419633e896f2cb03ee3607a5fa353e468bac08385c33317f214ed9e1fd2e0ba59f4580b720,0x1232c2290098cde6775987bd1b7c1e5f18c6554a06038657223131a4db741a9fef3aa4b15cb0aa173368178484d05c34b4357a0,0x56ba95b7812aae94825577ea01ce2a6a599e4910d0b8eb26b2e01fdec3afabd7039440f20,0x3225705327c58acffdc2fef14df66c960cd6ec510a1202a063981baf7dc3549a521d5a326138a360766a932c7ce60,0x7e44360a33502a7b99c77d2eedf3922b0ec83ed677870921e6eb555d239dff811f3f46f63657e80bd8b3d923d493e35484fe0,0xa193184ef11f7361f110e955247e3f1d0b153434e6eb426460cdf4a9387b5be188453e90a3faedbf3144eb695a2358942a0,0x100ef2159f651723d86b304abd2a38e19e9ead910bcce9048017211d1f9f37ebe23a41ec11b896054d1121ffcef34b48fe160a08a0,0x108448c822bf95fc242ecdf1a620eaf294466992b2fea22b89ac184629d5eec6a64892e62ada449290e95acc3d38a2242e51004d4ad560]⟩
private def e280:Entry:=⟨12,128,0,[0x180d7483f0ddf55c94a2641feac25010d62699212930b00f098ed29b431ffd215351b775bef59fa797334fc6ed87a92129aec79947f72280000a0,0x384844306a31a64eec2f5d7b3feb95b51f8f53e8e8694e643d94d27209abd17abca0f4ad0261f2c4a9d9873c432a2208913fa50598958f5a40a260,0x3ddf2631d796f2c4090d69dda24b012efe9c22ee2e07e5547a14e9adcaaf91546051914dce7a4d130b9d7cb1237b7069ca309117411aea48981a09c0dde0,0x60947eb61b8b54e72e7c47f7169e66155eeb464c36c94d9a5b23341828d5470ff7b3b3f57635e51674872dabeafa53628ce58a76a3fc35ea0,0x3bd99ff0fe15825db1609b9a7c0b019befe33cbe66aaff8982a4fbf802d99df3382ed33ecc7842a7e8a7505483ed20,0x512ecf504654b45f50c36d42b8da052b71cb81a544a726bb94d363ab0ccf055e81293010dcb352d2c79edf6de44fe081aff807f8a7eca310cc48c7cbe0,0x353dbeff8ced9c83118cc5977db0bf9946d88c073395494f826976038a75fc0677801f8b9cc57ada147c5639b5e7e356107141f06084420,0x7e06b0ba5c3dbbcbf0956a762bf7d3e6db7d27d479195c95664f367504a417a66076d4830cc8b827b14a719f2a352f3612614d7b16cd2dc02886e20,0x13d07c858b11e29027bbfe850b05dee22aa88e38eaeee534388131e42e22945c8ddcf5831597c190a01aec3edf94f42ccd29c09b9c59abfe1d48f6e0,0x1ae80482c64a737266707a0b5d512ff8ca22ac85a259338b04076a109f1970b014dd9a847a583ac8539e844aa228bf184ef7c2adef784f2d16899fa0,0x4e79f46ad87a37e7118ef0efd0ec5808d87ab558b5cba6be4ec3018bb2ed5d678600c10adfd8f175476567aba641d53792939901b4a0820,0x2dacbea207038347dd82f11bfe19eaa702d01bee7d4829dd2f00cb18d6aeb4cfe3eeb071475c4a8faaddec780c6b916a8bbf599b9e2452234a76e0,0x1499e4bccb294f396a696a2c88dcdcd423399076099f796c80e8364e746c31f9b43ef5b143c8ee0a6eba6708cfa0657d499903c4d1fb8d0cfc0a8ad9e0,0x13eed69c1f2997487e228b69e1f1053e6e28edb5f182d854404869c9a15f32f40f429cedcb58060d8a9949aa11153c2b49c52b3076094b5ba0,0x10d9bef3946691dd433f514b3f0383dd801215540bc8ca]⟩
private def e289:Entry:=⟨10,4,0,[0x2b947c8bd351882c37245e41e6b124a10883b7b1523b4c74e6f15e59183f0fdcd1ceee0ce8b130d3ea18328c934000060,0x351f6f382b8fbcdbf8c82742741f36e7b48f4d00770ca80244218d8d1b1f09bbf2534e349bdbfeb35715500c5ef5b5e2a8099e0,0x2b4f9c5910d06a49355cbb9bcc89c7e6d67d63872ed6cbd24175b25b1ed05eb241d45209acc7d488112a0,0x1a842668f4173928aafb1648475dea7f1f2f84efcaff82a73394ca2875e3936c2c0d2ac3b40e5fdb94b10eda8cfe298363e0,0x2d0b3fc8360d10d38f8a20e3efc9ee31f52f73a9584479324f434b5b56a729458bb527f3747492c7bb1fb8794f535187bd60d0b5a07e620,0x2f61f1a09fb67eaf241165a3ad7e9881a8b97d3554246f42ab46713e6709126792a574f334ce446bf738cc2f956022952b893d60,0x1ab96558f3366f011145e3fd28bd0d4b6904690f708313b38e6f76a1794c7168d32458637834694641b676f11caa55b]⟩
private def e290:Entry:=⟨11,8,0,[0x40648134c990092c5d088f3b76dfedb722d755d6f85f07125de771e8f66653e07965ffc4ddea81a6b68cdf2c49000060,0x3d45351ac680dc88bad2d46a0bb39a7f7334e9ba6793f7560f9a951aeb83c19cbf74183db896c1bdf3022573d1c3ec09960,0x9febacb81b86ab0ceda8f1f443215e4e156b7bb00b4fae2d054cf3a17eba0ca812278cca1fba6f61e74541b0b07c0cea0,0x679655f08940078b6fa8ea607a3acc8768018692b04ed191f777f5c272cc6c2d88b025522e05e4f3b49d7c15933904850836360,0x177b8eb0756887f0232166a75ce950c81dd1973929611beba6120739d8823928d7d22c1193522d6e0ec79560,0x2d21f72556f4efd4392efcbc126bf65006e3b945ccbdd7fc57f35a51f3d8f5d3f8b12a4f05eae944a43fc7e760,0x1e1e7108f7effa906afa46220804979c6a6a9e67edfaa8f2bc6c7c773d60be616fd889ace28e3c09b320144dbfcfb13ecab2f0b0876e0,0xd5d0a9e3b3b12677b4db4ef0d22001835743d39ce2b939d7b09005f34ebe977a488f25e7e7a858e02163da469c051863d89a3a0,0x46db34fb5f388b41e10e83f0cf42f3d59cb62b49a7bf26442b6846c6f51f154b3393]⟩
private def e296:Entry:=⟨12,8,0,[0x21dd9b66b1be6baa7155ed331241bdcadb48bf388118f6d5e2b96dd31a0445cdffda42574dfc5931400060,0x1a3712e649e2370ecd76346595b7df554daeea4784015fde53e6899c381f55fba9a80a4d6668d168f641c00aee0,0x118554401187c1aceff70aaa435fd43d136bb58a33530e90b7fe4e258097bac9c48b6020dc840e4152835860,0x17ffd9655ea2a7634611fb39e81b89a2b6a6dd6f860ffdb8b719f02985a9d7ffa5fd9be9493dc41760,0x58c7987f416ddde79e18c49a88ad669c7e5f6a191f770865da65ebee7389cda51130938a6d2e603f884660,0xd94988b5191417add389f75442b5bfb8349d6eda4d0ea3bd85c89fe941d724b60d972918d6519617103c8e160,0x4a089aced3d756831fa971deb7404d4bc42ba6eaa3ea89beb00a87e3463ba955fe28ee0af4a455360749a1a0,0x1a82628a3639e4d00e7909b833bec8cd1fddf564bf663de9119e9bdf463c37f61fc991b0079ee85b63c4a2aa0,0x243eca4a7a9350943a037734b6205f22492750c9df9ce8c5f04fe5e63ad2a606592fe0791d31463b78191d0243c4ade20]⟩
private def e321:Entry:=⟨10,4,0,[0x1fd6ccdaeac18ccf3ff7fd3226dabf57cdf57c59f6967e41bb4da68dc38027e13ed9acc37dbe74239553ec97a02ca815800060,0x50f439f7eb65291898e5bfafc4123ad75e40a2c721a3b8901fd671c3d52e54c38a134814687825053a05b361daeacc12bc0242fe7f5440a5e0,0x7a5628269d0155d0dfe26fe939d3f0e9b3faddd455fed56ddbb48b642d9d65991a39051a625b3159835760,0x273604799fe5b63322c3156459e7c2adc71f31f12c53dd4caa908e73d5ea6b0d71b3d3eb92bea472eccecef0e2f6883afa37838660,0x82107e704bf9888d40e023669a8932db868e2857e232193a340a95a365bdeab166b5bcc973e34c56e5b706b8cd207084c60,0x1bec59818156409ac7fd782c23f1fabcc4f464fd31ae781e58d98a9c9de07515abde00f1d0702f0645bed8e769702536fbbd80c2aeca4944ec957de]⟩
private def e322:Entry:=⟨11,4,0,[0x8483772f342fad3468398d6330493ca6518f5377f975e0771d69346409a57712f9d6346069b66cad2529000060,0x13ac5a53cd0fb03192d9b2ef9392bf4ded0bf8d7760d5466151cd8769e2c112a8477af19dd8fc2eb2b1ed931c908fb5880a120,0x13492e31b2b31dd3211663a7e3578acb9b0337dcb08dd476231c8e23ee8b1e82428fd4942e9e1851e608431320,0x967b1dd8faba8c90e55279bf2fbdecf64980d273be434e747576530c8df132c5e094979ff42b0c424d65a837ea0,0x9c7ba90b67ec4341fad0b2b3dcbc55d6ad478cb84ca008434811358a451458f0291163f6ff900c32f2bd3c084360,0x1d4e9996840a57d06e93207bb4c3dd7cdd2a77efc7123d9c11f705f0b6109e31561315ba582be448bcab7e43b7c465512744688e160,0x2b4fc562597154f3bb8d57b0a5607fbf275ef0c22abb15e55f6b8265a1b31049598bd6f0a503d918b56bbf758d51e1da84e0a18e0,0x76871c10940cbd582]⟩
private def e324:Entry:=⟨12,4,0,[0x1b87e2e1baabac5802c821b1369d3a1d986422a2fcba14725a97f4a638b18524b1d7e27f16000006e0,0x105f2b9aa4782c593feac6eb8d4862d7f07b8ec43cef9c507357479ab222b631a1567c972ab0ce45600caa0,0x1e7991fd0083e1febe1765783956b7e8c6c89be8961277dc40324bd28e7ab53d2e97b4e1e8b398649436860,0x17974ef96c68b707581b8863d29b823c51e1f745b42e94cce901307c1491cabb89d3c773f9251707e2e0,0x14d102fe82fb4ad874007d58e95ddc789a3369396f47c0356c93625b379d106048b6d4ba40843c78bf7a1408e6e0,0x8b311d1eeedd10c93e5bd79abde5f27193bb8cabc5abf2c46511d8098aa3fa4fe3fda09dbe02db4571142f273ec31ca1660,0x19cedc3264a19a284be604]⟩
private def e385:Entry:=⟨10,4,0,[0x120cea7d26cb789a54f6edd785c0bd5963bcb2a169be8b4919bea33a0f16edd9424f493cdfee395da7f162293fd45400060,0x20b5a90421c29593fb924ea5a8de098f5c366017e9678425d28436257c0bd5910811176fda5ef55eb3023bb380bec823c0a1e0,0xaad6fc87020071dfc0f7e93b2313aec1f9c286de8435c22fb2d1fdf80f6352dfec914f5c1f45087ec41011c60,0x29aa39f18485e2720cb92a4d67b1d5fa12d39810b2a72b6513635d6ebbff110827d2ab98dc8f012285789bfd3853c439520,0x9d4fca295a9ad529244675ba672ceb58c46e9ed2f07a1ade1c271c886abf97fcfbbc6cb1c635f12f1c6a53a739b5379253d484aa0,0xe868e129aefe7ac41d4682089dc5ac7477f6d353af31d7ebcf8c5b305bb74698ab6d21b7e244929cdb3b03c3e5c8b3b895160,0xb40fa81be2cdaa2d8089a4bb788f337284bac05eb4ad9f957f436bf6d699160afad2]⟩
private def e386:Entry:=⟨11,4,0,[0x3ac31ee859b919894ef18330aba89186623146e0f65f9595fa7688320468529b80391b42b9b28877bd7e42800160,0x19b3e6c7b1764d9eaf3629adb514e314707423292fb041e4b6af0806659cf301fbdaedffcfeeab9ceb179608bdac03b1928c0aba0,0x37241a58d44138bb65bbb09ac61360965cd0a323a6eb723dee096e0df547714a971663a937766f87b447c314e0,0x94d8b81cb5d13934cdec8242ae951bf05a67d0a9cb39b5f7d3912434955c5a29b192bd51ffbf888c1e2bd8c6d0f0d837ea0,0x262a305478aadc805c6d68e35785d3335957b4203c24d4f59d44f881eb77d26caf99cf96a1f17a3d68113d351d22a884360,0x1b3045792e6315f5443c1a9e6d05a726ffce4ce8a1fe064ca344bffec280e5eb3b86b3d5f8d894591370b046e09cf56a15249443c93ea0,0xc2d9d211cedd169c90da1773c47d98cbd4909690c291a7d265b2a73de0cfd0afb0987e65c2172d4b5f6f53f73efe923b0a8e1f]⟩
private def e388:Entry:=⟨12,8,0,[0x4b813d4924e0900f89fbaed061ea64dbd63b2ad9d4498ce5366b8cb0ef51ceff71b8779500f94f238001a0,0x3a60fbe0d24be40e9bf6d86faf6e2e277e5be9ddea125508c965c4cf5adadc6779ae4c1dce441f6ae328c0b6a0,0xe903080cf71e20ef6e23c2e9ab1c95d620e48932ee5e1cc1b87926440886b01bd79e54c835820,0x1f750c9c487c68a29509f6c542fefb0e536b0ddf4b0218535234b8ff01bfd40bfbe5bd5a9525039760,0x364609d9b28f6c129ffc59a85c4ae71f0cae5d02e5782dc6c5174e76f223fd31ccff74ae07cd3521fc510787ede0,0x37f698e8fd9c41d4026d8b7917fcf96f362056136525d94b197b2d3eb4e4a6551e91b363f8965ac8df20,0x28debf0cba6a3187bb09bb6be5a6a7a04fd77366eedbf9f66f6becc8d17a6fc676b3229b2f0e499c20,0x22c6bcb936e0b9a3deea60d37b626bbca9aafa119262e708b7e8ab3e006c88d5420efb51708ecd4fe465ab1518a1c60,0xa05b1647a47de0c5dbe3ea9e25da8a5f7f75cef217ea0eddabf7a9ce7430b3fd3]⟩
private def e513:Entry:=⟨10,512,0,[0x2bf2127fcc4573890d542110b67a91936a57fd85cf0c314165629825381bd921083d06ad95b55d73a015081364a4143a5e90f69a8f722619a8d9d7c850bed763ba04d589ee9bf330fdef4db7f72d3bb79c4abab36c055c00160,0x20a93b129c9a193d11a7969be65cb243fb0ef91a4080f737483b5b732c4a779a8cabe5caf584e167e5d5add82dff7d7a8074fadf5aa7c270dd838ec93c0cf9900eeafeebb1478090064134a0,0x16b1c8a51868455d0961d961e87a7a7dfbba46763ea41b88e0171dc61a0b0068ae30f1fa005a8cef694518dd7c9746904f801510e443f63b7f43a8e069cb478fb6b7b42f831ce0,0x153b403208f7018e9fbebeba6345622d4eda8e668748dec3c6877558fa6752c2818a9864fd9c14a462711956f22c85f00a9d385ccf99ad1784351cadd6e5775515ef5038ea0c6128324e0,0x5a5853991ba7f5fd801167e0e74c04b881f02ff8c9429a6afd845faea2d205fb9e1571baa9b849bd831376a166d2e9022a2c082a93ec344d579b40e007df4a4f1b9d9ba9199f09670f444583dc20,0x70aa7481f13eec4fae5611e36cc99fe04919a26f3d46ebf1412f043304835624b963273e745ed82255efd7ff617b1c6d5a38198dea7f50b9098133098367db91b6a8c445ab04435c77406068dce29c3107f1a0,0x64647a1caf47441f2eeed910ac11fe9168443907d04c98e99cdd666665db139933a26b90ed8c9af0a6ece18f07b0accc0c80cb0f57674a22a59c797afb74503ab7e948f4d2c0e2ff0e0c08ba0488d660,0x24b73146ea8bfb7c22f00654ea46881a7b455e736554cda53f9611522d6e563a4acd60ab774400489cb21191bd0d4bf83c4f5cac8e56c332fc31047d2f2d11976d00da9a5d9db67332aa2b0996e0,0x17f54481e68a7fe43596183bddbd2e99841728dde343c0f3e7fca78c2037c9e104cb8bc107be0665d8be0949d110ebd84a6439945597cbaad39f6cab38abb762f2f1cfc4bedd02b779c1360e0763f85a737562c9150a4120,0xb103f068eadfa819ab4e7befce9f2ef9f8e59352a36d344dfb7f203381f1e93a24e4ba8cc]⟩
private def e514:Entry:=⟨11,512,0,[0xd0025ac3d9b7a8c1abea458c44ab5ec5eff1d3a13050d51fe26279cb533985cde193a3b5be95511e6e3182b3d6c9ab4dc155e50edc411a47e22d706b006fc86755af4b510b44bcc98130d4af2c328058c002a0,0x214d5925f74344038197e39fe8cf4fa5e1163b3673bd8b4dd524dbe4ffc498ad9bbe4e810bada6b195b6737182dbdd506025a9654d15b2d358de194633e5fc2e2de0e98cf4a13b2cb2eb7a5a012120,0x1c2a67e070dde4bae97fd6b296b33e8a5b87b6a184347d097f0e96ec2355401efed714962c23baf3eaf409c335590c196d7fc737d5593ebadf1139fcf415c32e60,0x1f03ee3d74f17cb480a2a8d3bc80d74d8d161d3a1f14e71dd369424291ec9d0c01e5e4267534c2c4a2ed8f03e9738038d795b23cc7dae81f2a138ca82470254328a7c119c3aa35d144bc9fff12835b20,0x99df5a8b5df2386ccde175ac00dcee9ff94fd939e60759b00c582c59ac81bd7006b2f7b5f225866e257995ce57da7e13105080fe698645a3d477adc1a95d62d9cf9189439e21da71387a820,0x1809ef960886eeebe4762d93eebd762038af46db79c63af74588cb10d76ff6251b5ee2af49728e92d404e94c67f82cb42007f63969dfd0f76824e44203a8b40f74b637f9dc367b7beff48340bc84b60,0x1cacb5b8e2f6e04c2d815ac0003ad4e30291a9d5a98c2b2260ed2bd05b994bdbf7c23632300b3d3ca5992f8f5bad14e735179205713aa5b9f0802527a0c116bf54e0893a8c07c90360,0x55c780c18857412fce127e247dc36011da1e268ffd651994d012f55043ec38264d2760a4fa7be8fdffe16e75cf3f3bb8f279a16b6ec780956c04585a54ae1779d4e67acbd8e7cb12e80c3c0442899d20,0x76f4a0573020d2208c2c743734e12b9b1e7f0a6fdcc26d4380baaf14e0886787d393b1ced037957e644f543297359a8b0aaeacac8967e41e125f99ad91392644163635c6b7a75cf7c62b86601d510a8ae0,0xde4c70c6572a1cf1bf235f212a13234257a2bf69ba89e8d850793e07b9e4c46b81c8a44ccb0a32f95705237067b6c452cba3d28ed008457e55e3a2faab460f0b709a]⟩
private def e515:Entry:=⟨10,4,0,[0x4a4b1c5a04a3d31f573bccc62616d294e2ec902e54a02f78c20293150b3bb327b6f2be38935a4c8b17a21dfd1a844800060,0x2985f68496e552547a7edd1f7bc716ccd0a76e364f3f157ed3d58cbfdaa79c2aec32cbe456899a4968b95a6db7fc85c79d221c09ee0,0x35885b73c20572a53e3c37f7ec3d0ea98ca139118e0fb67a82e8fdca8fba6caa4fde6716bce3c811ca0,0x100528fb7cf7038a6d1075a1fded4f9f89b5828b49e7248d88e093452cad5456446e638dc69ab49658b1d2bbe28a24c36620,0x1835d29c56968bb88e611e1fcea7c96b19946db007a2b898ffabcf050eb23a52f47478404650dcc0ef92435c0387d9a0,0x2bb787ab5d3f4a8df4697daf5b28f3a391f7e9377a87d5117e364a942d9e2ceb1d4ad0f6fd9387f051a5201d3364625a127f46893ca0,0x44ea9e1c29f64c144e8db021e7913b1f1a6fd11d562d914af9d2178da60c63c3550732020a97d6]⟩
private def e516:Entry:=⟨12,8,0,[0x229bf8d621122a25024414ffcb65400552384a83489c018da9ec7a547d2550dd708ff7215163aafbb39985d13b6f69298490006e0,0x41c89960c41ef9fb3c7b8eeee242b9d5e4724344ac2a9d7edc756ce8db8eee30bf1467850bcedf33d16c36460,0x1c923c24900740085d848cdbc782f64c7320fb0ebfd7868bf3eb5a1dfffdbabf698205aa70ceec1e93b80de4eb0221707caa0,0x1bf964e84f24027273e16049d24f0f50fe03b1844005d4f322a94812edb0105664f82eb07249edb0bfa797bd1b7231c86ba0,0x18e0547bf698df7df8dd5dc2dbf9ade9a12ad29d67eba163a17e7af74e8a34d6a1c3278003af4da130f8b6f3b4956a0,0x85320c4cf0a51372d3f57d3bbb8e73267d330a2675a1dcda9203972c6386114daafacb16b07d89825c96e213a78f47cfdb8b03ca29e0,0x367783dca03a2709c21cbafc5]⟩
private def e517:Entry:=⟨10,4,0,[0x3948faed6918350af5d5b2839cae517f2fdc1fef217540546e997e1213daecca3f4fb610a6274e93e58800060,0x2ba20e60e25e870bf01bfeef695a59d8c5592e2cbba2e7dc9238ed60c7aab4c36b0bedec5399a0df9444d5ac0ad7f52f809720,0x3e1af51c749113883de570f8a3c2924debc3d726da8028620c8b7521c66a7c58931a84927035660,0xc4a53ca771745177cc4015be3942e2f6984c8c27dbaaab3275cb50c020dcf22bca253219d4fcd258a59b6fcd54437120,0x7aeffb36a5879dcc4cfec2a56b1bac721b3132ec455d4d3f4aa280542461292db6b2bb88a569cbca525a88ab585d005884620,0x2490372355c0c0655656e674deb10674dd353d40eaaf8091d81f144c5054f4aadfbf4011a31cfb8bc580f521eb575d471c094560,0x3c1f2e798fdf7b6dd622f341a43e3a7fde5c550b3ff0e09bc1e0acf4f]⟩
private def e518:Entry:=⟨11,8,0,[0xdb49b7a8a3055c611cdd7bf97db7347178034ea835c53671099ec136e1cd4853962e8488bf2737f64142d400060,0x2b994de1663ce70e5ee2200d3bdcf3047ef22a8c864e658f2caecc449c9202b9c848d7b83027c171ebd3fc0f4c59d56e0706d33900aca0,0x90ce4049993febf3bf874d7d4c7fabe91e5fbe7598faac3ca36965dab4d36363c0049fe13d82e39b6a034356e0,0x19d13684305324065a818a9499c7519ac9129d7ee7e2dde33a3dc9822d25ac3e77a65693651022fbd40037520,0x6d5ecc4d05d30fe7793884e1669d8b073c3a49226618ddcc822f58c5c238cba96df7f8a2fc110de1da4a4ec0c221007cfe0,0x13ef654eb4ebec1f48b0c07f6bdaa413721f30717968abe06f2f29015434c0bb13eb961655eaed0e569b41d04d463c3c885920,0x1825cf059e7b85b2a936b7aa5fbeffa8d3e23822437bf64eb7f0d3c1d4f03b9389a2f9bdb6e5e19f8135ddfff54c35094020,0x3c9779285f61bad82b7c42bc744311feb727603617deed4c947b12af74b178bbcd155000a21d98d9be7b69b09201fe680cf24118a0e20,0x61a315d254c9bbdbd451b0a44f8955bfa665158e5abfbb0a7e166dc70fdf62d4b3414]⟩
private def e521:Entry:=⟨10,4,0,[0x120584fceb6c3973bb23328414b8716c2b52317f8e67c161ac067c2e206ab8bc23dbaef5d05e495ff992ba445000060,0x36fd51ed33f4051bcb85ccabbade85bfc40ed65f127575089ab38af2c317870ee6f6d6cee7b03f5f4f9d320d50e946e1731cc09820,0x21551f033af7319c104f5c6b426c75de1b4ceeae9dd58a383df23ae5648190dffb48e2f07fe0f21f112835760,0x85ac91663246ccd0fb77adbca15b9e6f02cfd6b0fc89fdaccb6351c5c2e2fd298eae7ad4983a41287b260,0x61b928b943185487de9f43cdd6463d8b061d90df8be28a8640604231e2635c025655d1414686e2049add02966d0df3e084d20,0xef86def7daa09e0012805fae9eaa3c7ff0081f74f4badf926ff39049c2462cef82d95067befd3a24441c93e685b6b8b3dc38093ca0,0xfeb58fb216cd230d5b2e97ad9f95064cf80ee6adb7ac3de1416c4c7c1083a78e512aae6788e30b33ad22a7c240a9f59]⟩
private def e522:Entry:=⟨11,4,0,[0x584388913802608f2131ea36691e67d6e6a0864c72920d9e7b6a349236088b46d559bb8b1457c6090000a0,0xa304ebbf9c19071da4b2f9d20e1687ec16a155fc6c2a1379accf57cf52328d03330d3a80135069fd2f58944b101761840a420,0x1297f33dbd63bb00a4e778bd638733cb70ae5648196a43d5bac515c24b8df1c33e3a0c425039f056835a20,0x2f8b607128add9df34355883c37257dbfb0ee37cb9f7d2d793cb7802f1fd4242560bd96c71a13d957d3b4bc41ae0,0x12f4bc6040268642aef53fe6b73c7fa0ac3c3630a51271e0214cb60f141bc7f32bde6d29287bc16f87cc1e787fd473203485aa0,0x2d8bbdc363eab09d012c9d4bb7a253f2ede0b842c4e8204579c7b029b2af20b11ec360f655e20e9937a09fa232f15398a02e0,0x2bce2afc28164c039cbcc44]⟩
private def e524:Entry:=⟨12,8,0,[0xfe4bb2b7074613d9f877183df8e428938442c09832548e27b5ffa809b2db5d2fa1b26e909000060,0x57615f60ded9dc640419aa19a9592985cddd7b83df4de079836fab2ac45afc963cdebd01e3727112f5f7a65340a320,0x791a287bb8b87bec319c902b1c6d659c16bfe8f0f8dfea8b3d58c5f58de483dd74d9b52214d5fe203ec35720,0x877db0bd88ebc08d69f554bd729485d113e852feadb336ee11616590656e0c19496c3e537d141d74303c2a0,0x13d1887f762333ba47b7a6385170c9a2487cdb211e8c1ad706a12112c7237960252c7b7936db0269ec22b084320,0x326b6c43a2b6ee47a02e8c631f479bcfa384d1e705ae565d246a344275d041af21e8e577e0b98aa04748e0a0,0x136f5697eedb611750845abc0b333b169f50628486461a8dce4ffadd57f22ea8f4301a89ad875e2226ce408b5809a3a0,0x514dde010843e73fd79e4a3b90591766d870ddea971bc528d8fbd8bdb60331fe86114f7e51283388b20116441e49f220a9d60,0x2b6314acca79436f68a501074bb447]⟩
private def e529:Entry:=⟨10,4,0,[0x8fc2249aa01d5a8cc4545e069d2178390e55bc3a7caae1c4335d64ed77356f5e13df0aef153c6624373e34c952c00060,0x36477be78c6ed89fefec065d48127404cefbe7a92653322e859545612695eb9967a974275cc535a357eb8b53847c145fc48b4060282d009e20,0x153e93295c2885dd6ad4a51b37760e622549b77cc07894c8c4c9e4ce8045a4f49a449de8736f9221cf30c16b60,0x11598221de3c776b0cd0e2c6110a48c9e7e416cf228547ad39a5ab9fe74ed0772fd55f83594a0fdbd6e4acad93c9503d96e3f8379e0,0x4a7f145348296c81eb0c3b4b60932cf3f8c8a77c011a63ec9341107e05245e9f8a48efbd5252b8f28d379fadc7b0dc85320,0x1d4354ad889ddf6a8872e0e840a8022e70d080a9d6e6b4ca97da5f5403ff5f85ac6f70c4287e163f65443fb2542d4d1133dbdd005a8947e0,0x4f848d422d51958a94795622447cae67a8033cf3a46c0260b138b]⟩
private def e530:Entry:=⟨11,4,0,[0x11533a2c6731a21f9ef1b9a9492bd455c48e581274a384be81f14b64749efa586bef8fa8c7ed17d3df1bd928c00060,0x3f52e6ecfa70bc6f29359274d7da3e865d8a4edeab3ba6fdb25dcd25d417871d82fb78e1994b73898ceadbdbd9002b0f809a60,0x2f107ceaf29c1b8c03c63d9cfac5664031d3c8ec91655f581ff3cbe2679b975fb9db060d45e8a25414b60,0xbb0a9ab0d2559ccea4da9358e7ca9b71fcb84d9d13acd179dadd0f09c6f28080149424acbb6b2f264c837360,0x410b7430a0311b266c16e52fa2b008609f17c92d4542d7e5a06f0f464265713b988ca0a9dc6279b3c02cc7e0e0,0x14bce5f86c359f8998d02aaa5061ce368929d4a4c588b66b5c86baf5fdbef3e2ba3851e207cd8319f1707eb7c4660697f00c878e0,0x34444d297db8cf543e3178f64f99eb8da79852d3d1fa104b87d1632748b52c4229bc3f8ee42dba68e9f684472114e348cd7efd02ca0de0,0x10503176e734378b6983]⟩
private def e532:Entry:=⟨12,8,0,[0x16982ac33af28447d4a28c1d0517b62c3685a65dc15076d3170bddaa1844fc04db71a4d2d13016c000a0,0x5a191d72f11a5a45a307dfe7129af1ba8603caf54bb2bac1ce4921a6d80344d91b449357e63fa2d0ba7e56a64480b1a0,0x12e2708dc432ab3ed39a6497788b7604baf8b3d4d8bd257390c43b8002d02c4972a5b299f2ad80591061b0359e0,0x65d8a1594d319fa7853f9f82947590237b92e360709f196825238191235c808497c8c1dba8df8cbd4ac7cce0,0x27deb3ab92b209b889a23c028d49825184756b45cccb7f6209ec7f312e4ad48f4badb39d77d61b3f24a19484fe0,0x2f569f1383bea47f610cb0417a701a5a126161f89a9d7163b1ae7ca310f85e1c3dacb26d824ec5bfadb82ff22588f560,0x13895260ff160c2e65b76564f23bbd849b17237a46dee7d6a0b27c03028e210fb8fecbb0809aff554bc9e920,0x8f8d5965779387684c20e7055259115fbe6af504ce31c234411047346042f3779cc75983d7fb2d383e1116e02e4883340a94e0,0x61ad44cc1781]⟩
private def e545:Entry:=⟨11,4,0,[0x7a02450d94c14fcd5df5be91036961df26581a263f98e7b54176b1b341ca1b6dbbbeff412e525b400060,0x94ec25f4b00aba3d870379fa06ad7eb1a78ae373a1bd433967574005a1f32b2d4c5a44e020c1e1a6d8a9b3280a0e0,0x1d8a70b07879d58e5a967f42428a719a65f5bf025b37948f13eb3134db2f7f88151bec4907411ca0,0x5489ddcf6857d50a6d9e398e12d5900aea140d317fd056536fcd96da53f2be9c59201deb46365d27d66ac817e544369a0,0xe0efc6e168cc90e9f5b7543999a90155e4f50ea83cf0f1a49b77e6810dd425b0a4ab0639636d093711d26abeb809125484460,0x122428cf08976d9f6672bf2bc70910a49b06d55c651950f60781df668b01a09cdf762d3bbd2e9c404765ad37712f914dfb342389a160,0xb53c4446ea16b1431305a4bea86]⟩
private def e548:Entry:=⟨12,4,0,[0x1c17ccf186f7a3adf90439b6e4d42b0f36e262d5baf0dd46382fcc753493c75bfd1c400120,0x4f98a07c94d2b6732215c742480fbbb1f39f9a99b4ea57066b07f938dc42d6ec23e6021df22aa0b30cc0b0e0,0x589f1fe558d48af0b92491b6a281c3887cf69606d02cfada512bef93c5a64598cf5fa3649a4f45c35e60,0xc62dd3494b80764f310707dffa09adfd5e906fda7e227dac5a61daef737bd5f43c50d703ac992b07d320,0x110214dc974d3dd8a22dd38de1760862ccd550ab1b374121ebd02205557c5bf2ada553a1be2c43bba8f30cc87ce0,0x3765af3d369bdf28c0cc439eaa71350ea35410bfe1aeb0dedd0d9bb4b4c0bd466ec67ab24883c8751a85dad510a0720,0x112d14c2202c5762da792c0bb206]⟩
private def e577:Entry:=⟨11,4,0,[0x1aa7eb75021d5b46f4634acfe419b0f815e7e0390afe4891e23ffddc550848dc05da76307dbcb5f35852000060,0x32d8545bc69966b0caeee6de79d921ff0b489f74eeffb920b8532b426f7b09d1265339ee086176e4032799a9abf962e00b3e0,0x1bb23c660e2aeb96019638a8df9daa0f409ed4878ac81740390be667fc6b0026cd93b8b07c355e0,0x1d3e888bafe4f13a9b27ca1a67d07be65c1e10c32a2d185e2e48269bdf80cbd60b7f72557fd34e0ff6dee072bc3b6e0,0x18dbe742b04e46bf04c63b1b34d53ac9452aaef5402db0d82aba7737f8229cf71e470d78dc8b37ab1aa1972b7806b5994e6b53563b886220,0x8948a33cb2759890af3013e8c2d0666fa1d1aa3bc1bb27ed456ee7b27700d4e7566ff01b2b195c00171a865a4475f487ba194a0ba0,0x20b4308b795fe46a06433a945632cbb187]⟩
private def e578:Entry:=⟨12,4,0,[0xeba412d949a631107376039f071d6f06ccfa6020d7f1a74e51333df7c454bc91366e371d6080480000a0,0x1bb31cae7f3a1b6db55ec83ddb4619060e444662888bb356311586b0372cbc2832f00251a18d94a40be60,0x25588382aaeb24d34360fb28c3709e4facc641d09315565edec206bfd999b3bc7516d05d22f0b5400366e0,0x5cf1f1284a03dd43398e43be23b2b36ed69d2fcbcc59b85a001dd99e357dd9b9d8ac7330526ba4f25747dae0,0x32ba60c1bef97b5a679a57189755cdb0b333f278e1d02eb5195da87fda446f3e6331a29144fee5bd9818465757c8e7e0,0x2dfcc218e05117abb25230a17bd121820da1b7933d05ffaf5c4b464ab965e5806c64e8353115d8a1d23ca8cdc]⟩
private def e641:Entry:=⟨11,2,0,[0xd7d5829952a617d36a6e6bcbd8c04186ba50b8eada08982c4bb74ec5f3057e56d03a55e688b8b4859c2e8a2854400060,0x124818fe7713048e59ebe91354f29d9227085416154767daaaea8f87cb6615f6a2df135eae8d855d1740d4a0,0x17c8810139cd107aada1b1d6200f58f1ada310c6efd7f0700e75fb7c1a2f9961e6af3a984ba77410fa8b5425f800f436de0,0x6b58bf5dbba4f54ae3d84e3fcda097370a4b1575c7447e808b2a0652f011ab67c8fc930b0ab7ab7e1e36f0a6d9d5c2d2e085aa0,0xaaa450e5c6649176d2b3f5b7461c3afdd24ab8a615035bf2eb1860803ba22e6a7cecf32e0a0f53]⟩
private def e642:Entry:=⟨12,2,0,[0x1c0915ec50a0935c5d4d9fd12099e684fa47b95d1563725cf789591b808e3da38dea0786e563cd50800060,0x6f9edb3efe55d14819f4b612debf2ed4e81119cc2835029d7656fe726c26d45ef8bfa720697152710100f2e0,0x543018b4773965cf0323479035758f37ea50f2241603fc99e8cdcfcb029be0ee7604786dd0042e337c7c920,0x24808dff0274530333efacf7177dddb36eb5d6141a187311b2c2f19d1f8ed04b6c8fabd63985407478a907efdf4a5623d093e20,0xa8bb41d951504be483]⟩
private def e769:Entry:=⟨11,2,0,[0xb3a22d8186f5c8609f864e2d4fbce5a39868dd753b392e425f48caa36f3c7dda3f6c46ca4f220805b4000e0,0xedf34db3e92db8e2a403b71420a9800ff81a696770f486a9b111d449ee9bcc9a43b6fbba309db6f4b52500480b120,0x2dd650416d7d3d971df28a0b5c730ad6f0ef8b44e44d45ee99b23de3d4344037dfff01547595cd038b0abf21c835a60,0x42e8f31ed917674c71220b658648ffdcd1899314490afabc4574090af121820886e0da46efa5d63d1eaccddf007352b0287d9e0,0x2afca62cc3a365e1712ef57d3085fe2d3054e629c18394d599dac2a9b3d3c5ea3ae58564ab1c63e4fc9e756]⟩
private def e770:Entry:=⟨12,4,0,[0xdfddc9051827cf8cee13b60317b23441040a7f370b24ed2812c7b4aa1a70a50ac1e5b000160,0x1450a318a3e7071b3fc4d4897eff2e6eda1fda8fc4794e15fae07d5d84c2ea54a8e388656ee8f7b4c04d40a920,0xccaecc4efd1182ffdadca6fbf700f46ae7c53a6e83853073a84909c0a12fa1a4645caff841fba37035c20,0x14768e0546ba0bb82ec6cf17fe8d3c70b28e214c1cee7f7bfeed554706645fad1cda1128b5a6d51f2607ca60,0x1b16dbfea1082369b095172b505e67f790806bcbbc3071137dfde2ad12532ae86dedcdd79dfcc12792cf59888be0,0x9043fffca13d84d8494dddb45c6e19d6766647ae6a437b834deda039f0b53281fafbdc2a1d4d314e6e6363d4a075c]⟩
private def e1025:Entry:=⟨11,512,0,[0x33a2ab9470f075001aa9c66ff4bc5973961e8ac7bdf48a1fbbbfffcafbfce0d347088499482d8eaca7edc9d56b464ded90dd335237fd01ad7352706117b94252930425a4ee6341c36b191dbdcb54dbc0312c2b800460,0xc23c55c555eb592c8af1b69940d3f0a69f2d14c334e84714d95b554523e4c65fe6721914c90203734751408a84485fc4b37faaa55873e2b74f47355248fa449aa61e9688d9a19c2edd51920e35640cbe0,0x246112207c150f2a63456d300634d84e317cec78045310092b55aaa7e1e104bbadf0f4b59f45fcec3ff671f6fa3a3749aa79f99b1297f2f0a833b0b8347e0,0xe7f4db61e90fb8aed0c41f4f85ed18b7414480a33116478d61dd8feea0261c58e10a432387a7759ebc7a21fa4ca1d7aeaa9076bc742c4741803ad74367ef9696f894a5863f717ba064fb5006824dc56ebb300035760,0x145b4053c8d4a28d9448c5a9043989ae56e493b5b45ccbe5dad4bc63da6806150eef1d09105c2bb546e33b052f281011f8de685e614a9587711e7c2783575b9b3063c62e6ec73c0682611c7bf20,0x4043050109fb1cf5f8f1fa7c4ff521115048cc96c1099d8ec500000a07b54dd548501cad687d280dea9f7f5598a9b8caf2f94d02f41d130400e805c23cc7445a6ca013ed3648e7c2cb57eba5f6b30e4849e0,0x619e63beb64335c4d01d4844b4dbc1cedd70532ec9f21d40ba2df805e770b7352b15ad957f2ddacce45999705a7c119c4ff5cb2b4a7eb468bccd0602fb983d6e7f97bd150e5287b2303c4c86e3cd832b9a45c96aa0,0x16e500b158a3117de1a839de89a7f8f6619c65b99c58142abd242db1e5d27edd54e0c50fce9f1c1b07926153619e67b730d3ccd78f7d40f6b7162ef34c10d435491fbb5aaf190bb3b282dd931ca99a0,0x293ffa68dd8d210d2af8f8875e1599fae31f24cc4dc812c4a1ed54a7f6a27ccff6fb3f58686c817f99328f55014b8a12]⟩
private def e1026:Entry:=⟨12,8,0,[0xb00708d43062f2502772a85dbfce637f6752711ca942e5b8a5d66b74e7b4d0698185a43b8768d2e3f80fe7ba63f2cc001e0,0x637076faa7aa714d6805bb3a6dd7f385d088d13a73e9091a0b52b86492fa40802c618bf7640b44a4322d035160,0x24dce0d69462b4ff66f07405e20f5e0405c08d80d83bed02fb0aeea2c1e9e8ea5713ff148ccba6291de06d1907c3e0,0x21e968ebbca0b76ed2d8294c09d2f67ea734e488947e6492de943528cbf01109a960a84d3a4065550447b7a2d886260,0x6daa1a7af90f7bb77c0d8e23dc38c7cecdfcda1b16ac1d882bdded05b72a641c36ebc7f5c87dd2310e946f4b8957e0,0x26c5dea7144ed8fbc59481162775417bdcdc86579a9807f6b8cccce3411c8f7c0f3184746bb6e7f9644eaed3d323370a87a0,0xacb02fc05f5175420ab2c691800b159ff448fa79c1235b48144b76d1]⟩
private def e1030:Entry:=⟨12,2,0,[0xab6ed72370d9293a6e28a02bc153d677ac0b84aab508e901678d4c8455de00d51eb5a9b88000a7f01000060,0x120511007b6e81597da0c3c9fbeceab8ac54126d3af7eee42f56b5f51fc85a7fcab30be899ad76643c16d20,0x2217696577a3f6bde1b0dbc0c9ccc37392093d42da640159d5c43747c866e31e7f42da643292b64647e1a0,0x4c7c8200b9d135c4db503032b578ca8e93a2c4d302422135228804b816b2d72c36369c3b3b2eed0c7871688e1d89a39b]⟩
private def e1034:Entry:=⟨12,2,0,[0x1e9e752238c69090bea6b77fec2c734a14758e6d2cad4a5022a81099e591d22de547000120,0xdfd20360856fabe523e84cec580bacaae40723b11aa0d1e46c08d3f906966254d27802d69e1f115f87932980bbe0,0x18417b3f6d8a545c7b211e86a9091d0d4a206a5f24f518830d0debc8fa773091298e22cdac6d49d0001907c4a0,0x93df75dbf44c931108ab237cf716907bdc8d59a1d605918e038ccdada4dfaa983479e3d25b4ed16c2e1fe15c40fc95fdd]⟩
private def e1042:Entry:=⟨12,2,0,[0x36005017ace642f58eaee3e7ae7b5d6bfa181c16178d71fc672ce239bd4ba9ce255d34d408000a0,0x13d956471979013eb286908e35a0aafb4a7d4f180ff9159b51ccc3d875fa2effb60954449884cd62a6ceab4f80ea20,0x20988a776175fc887228821a75cdbe1289266fc686a6fc91140fc9b066941e4f76f382c1e479d31eca2e780dc2bc7cc20,0xfcc9119b04722f207eea0e578b96ab3f26259f02d2666599269f9c28050a2501b65997e22cd352d54809a85a]⟩
private def e1058:Entry:=⟨12,4,0,[0x848883e823b31fdc189dbf172e79f277e6a4a21637e97d43bdc87512a5f8304e88e07204a4000a0,0x66bde389b23ec5f9fd1f46111e76686b9aafe4eccdc1fd777063acbf6b7774150588632a7a12e40ba20,0xe354a4b9bb938a8fecfd6b85fe7d9c850f59e23330764d61b5045333a3e737ed978ce692827f87343a56c35e60,0x89361f53c316896362875e78f94d6601bb9c7d6f477a626ee3998d0dffb8795538cd9f8afc75e9b09c7ec60,0x378c116ace83a6764c3f6d3f9ca9f34793e71ec0e99f44df98b879a20a7e9a6d0c6ccc85a7db5cc21bede464134488dc20,0x224459c5920f073373baa6a1b954e25f3a1bb5f867e6cc38597a6601cacf11]⟩
private def e2049:Entry:=⟨12,8,0,[0x1c9b12ded0da838e43843b2784d86dcba86c000bb706440c106460483c7b0afbf979c560f055eec9b304aa5dfeec7b1e420011a0,0xf355b6ee219913de1b8ebf9c891652380a86e71d96c22e55b346b53d0c5f1a607cce6cb3c9436c30963d35019435460,0x1936fb0d6306cc118f1fa2cf1cf68a3e241156ec859f0f52d1bde4ea4d19b1a33e41c953837686e1111f4687c6a0,0xf0894a99cbe413f9885a22d45a701f9e5a1a6d6508bcd8e0ad4511d9f60f720dac08a0fff4a43d302844e887a60,0x4828988b04cbb66f9102dac0ed0e1cfc2b7ad5e27e80b0dbd3b8dfe78cfb98b4e43d91f943c1b12b4a369fc7591705896f20,0x36eb56b09b02603161150ba8edde32c3da852c74a97f0c66a433ee4ee3046ab00f00a018f1e889f4b98887a3a5bc01ca74e0,0x35557c7135f75e81784eb47e9c9f4dcf1fe205e559a21876caa6474d4c258b6795]⟩
private def entry (a:ℕ):Entry:=match a with
 | 0=>e0
 | 3=>e3
 | 5=>e5
 | 6=>e6
 | 9=>e9
 | 10=>e10
 | 11=>e11
 | 12=>e12
 | 13=>e13
 | 17=>e17
 | 18=>e18
 | 19=>e19
 | 20=>e20
 | 22=>e22
 | 24=>e24
 | 25=>e25
 | 26=>e26
 | 33=>e33
 | 34=>e34
 | 35=>e35
 | 36=>e36
 | 37=>e37
 | 38=>e38
 | 40=>e40
 | 41=>e41
 | 44=>e44
 | 48=>e48
 | 49=>e49
 | 50=>e50
 | 52=>e52
 | 65=>e65
 | 66=>e66
 | 67=>e67
 | 68=>e68
 | 69=>e69
 | 70=>e70
 | 72=>e72
 | 74=>e74
 | 76=>e76
 | 80=>e80
 | 81=>e81
 | 82=>e82
 | 88=>e88
 | 96=>e96
 | 97=>e97
 | 98=>e98
 | 100=>e100
 | 104=>e104
 | 129=>e129
 | 130=>e130
 | 131=>e131
 | 132=>e132
 | 133=>e133
 | 134=>e134
 | 136=>e136
 | 137=>e137
 | 138=>e138
 | 140=>e140
 | 144=>e144
 | 145=>e145
 | 148=>e148
 | 152=>e152
 | 161=>e161
 | 162=>e162
 | 164=>e164
 | 176=>e176
 | 193=>e193
 | 194=>e194
 | 196=>e196
 | 200=>e200
 | 257=>e257
 | 258=>e258
 | 259=>e259
 | 260=>e260
 | 261=>e261
 | 262=>e262
 | 264=>e264
 | 265=>e265
 | 266=>e266
 | 268=>e268
 | 274=>e274
 | 276=>e276
 | 280=>e280
 | 289=>e289
 | 290=>e290
 | 296=>e296
 | 321=>e321
 | 322=>e322
 | 324=>e324
 | 385=>e385
 | 386=>e386
 | 388=>e388
 | 513=>e513
 | 514=>e514
 | 515=>e515
 | 516=>e516
 | 517=>e517
 | 518=>e518
 | 521=>e521
 | 522=>e522
 | 524=>e524
 | 529=>e529
 | 530=>e530
 | 532=>e532
 | 545=>e545
 | 548=>e548
 | 577=>e577
 | 578=>e578
 | 641=>e641
 | 642=>e642
 | 769=>e769
 | 770=>e770
 | 1025=>e1025
 | 1026=>e1026
 | 1030=>e1030
 | 1034=>e1034
 | 1042=>e1042
 | 1058=>e1058
 | 2049=>e2049
 | _=>⟨0,0,0,[]⟩
private def scales (a:ℕ):ℕ:=match a with
 | 0 | 17=>0x1000001000001000001
 | 3=>0x1000010000010000020
 | 5=>0x1000002000002000002
 | 6 | 12 | 20 | 40=>0x1000002000002000004
 | 9=>0x1000001000002000004
 | 10 | 18 | 34=>0x1000001000002000002
 | 11 | 13 | 65 | 76=>0x1000001000001000200
 | 19 | 33 | 35 | 37 | 50 | 74=>0x1000001000040000100
 | 22 | 26 | 66=>0x1000001000001000080
 | 24=>0x1000001000001000004
 | 25 | 38 | 41 | 44 | 68 | 130=>0x1000001000040000080
 | 36=>0x1000001000040000040
 | 48 | 289 | 321 | 515 | 521 | 529=>0x1000002000002000000
 | 49 | 131=>0x1000001000080000100
 | 52=>0x1000001000001010000
 | 67=>0x1000010000010000040
 | 69=>0x1000010000020000080
 | 70=>0x1000001000020000020
 | 72=>0x1000001000020000000
 | 80 | 104 | 152 | 260 | 322 | 386 | 514 | 530 | 641 | 769 | 1025=>0x1000001000000000000
 | 81 | 145=>0x1000001000004000008
 | 82=>0x1000040000080000200
 | 88 | 100 | 258=>0x1000001000040000000
 | 96 | 144 | 176 | 200 | 264 | 280 | 296 | 324 | 388 | 516 | 524 | 532 | 548 | 578 | 642 | 770 | 1026 | 1030 | 1034 | 1042 | 1058 | 2049=>0x1000000000000000000
 | 97 | 161 | 193 | 259 | 265=>0x1000002000004000008
 | 98=>0x1000001000100000200
 | 129=>0x1000001000001000400
 | 132=>0x1000010000020000000
 | 133=>0x1000001000040000200
 | 134=>0x1000001000400001000
 | 136 | 164 | 196 | 268=>0x1000010000000000000
 | 137=>0x1000010000040000040
 | 138=>0x1000010000040000080
 | 140 | 513=>0x1000001000001000000
 | 148=>0x1000001000080000000
 | 162 | 274 | 385 | 517=>0x1000002000004000000
 | 194 | 262=>0x1000010000040000000
 | 257=>0x1000001000001000100
 | 261=>0x1000004000008000008
 | 266=>0x1000001000004000000
 | 276 | 290 | 518 | 522 | 545 | 577=>0x1000002000000000000
 | _=>0
private def src (n a:ℕ):List ℕ:=(entry a).groups.flatMap (YangPackedEntropy.block word tables (n-9) (scales a))
private def late:List ℕ:=[7,14,21,28,42,56,73,84,112,146,168,273,292,546,1027,1029,1033,1041,1057,1089,1153,1281,1537,2051,2053,2057,2065,2081]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem late_ok : late.all (fun a=>decide (196608≤key a))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem group6 (p:ℕ→Bool) (a0 a1 a2 a3 a4 a5:ℕ)
    (h0:p a0=true) (h1:p a1=true) (h2:p a2=true) (h3:p a3=true) (h4:p a4=true) (h5:p a5=true) :
    [a0,a1,a2,a3,a4,a5].all p=true := by simp [h0,h1,h2,h3,h4,h5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem group8 (p:ℕ→Bool) (a0 a1 a2 a3 a4 a5 a6 a7:ℕ)
    (h0:p a0=true) (h1:p a1=true) (h2:p a2=true) (h3:p a3=true) (h4:p a4=true) (h5:p a5=true) (h6:p a6=true) (h7:p a7=true) :
    [a0,a1,a2,a3,a4,a5,a6,a7].all p=true := by simp [h0,h1,h2,h3,h4,h5,h6,h7]
private def c0:List ℕ:=[3,5,6,9,10,11,12,13]
private def c1:List ℕ:=[17,18,19,20,22,24,25,26]
private def c2:List ℕ:=[33,34,35,36,37,38,40,41]
private def c3:List ℕ:=[44,48,49,50,52,65,66,67]
private def c4:List ℕ:=[68,69,70,72,74,76,80,81]
private def c5:List ℕ:=[82,88,96,97,98,100,104,129]
private def c6:List ℕ:=[130,131,132,133,134,136,137,138]
private def c7:List ℕ:=[140,144,145,148,152,161,162,164]
private def c8:List ℕ:=[176,193,194,196,200,257,258,259]
private def c9:List ℕ:=[260,261,262,264,265,266,268,274]
private def c10:List ℕ:=[276,280,289,290,296,321,322,324]
private def c11:List ℕ:=[385,386,388,513,514,515,516,517]
private def c12:List ℕ:=[518,521,522,524,529,530,532,545]
private def c13:List ℕ:=[548,577,578,641,642,769,770,1025]
private def c14:List ℕ:=[1026,1030,1034,1042,1058,2049]
private def cases:List ℕ:=c0++c1++c2++c3++c4++c5++c6++c7++c8++c9++c10++c11++c12++c13++c14
private def tailMask:ℕ:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeeefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffefffffffefffefeeefffffffffffffffffffffffffffffffefffffffffffffffefffffffffffefeeefffffffffffffffefffffffefffeffeefffffffefffefeeefffefeeefeeeeee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefeeafffffffffffffffffffffffffffffffefffffffffffffffffffffffefffefeeafffffffffffffffefffffffefffffeeafffffffefffefefafffefeeafeeaeaa8fffffffffffffffffffffffffffffffffffffffffffffffefffffffefffefee8fffffffffffffffefffffffffffefee8fffffffefffeffe8fffefeecfee8e880fffffffffffffffffffffffefffefee8fffffffefffffee8fffefef8feeae880fffffffffffefee8fffeffe8feece880fffffee8fef8ea80ffe8ec80f8a0c080
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c0_ok : c0.all (good src entry)=true := by
  refine group8 (good src entry) 3 5 6 9 10 11 12 13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c1_ok : c1.all (good src entry)=true := by
  refine group8 (good src entry) 17 18 19 20 22 24 25 26 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c2_ok : c2.all (good src entry)=true := by
  refine group8 (good src entry) 33 34 35 36 37 38 40 41 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c3_ok : c3.all (good src entry)=true := by
  refine group8 (good src entry) 44 48 49 50 52 65 66 67 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c4_ok : c4.all (good src entry)=true := by
  refine group8 (good src entry) 68 69 70 72 74 76 80 81 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c5_ok : c5.all (good src entry)=true := by
  refine group8 (good src entry) 82 88 96 97 98 100 104 129 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c6_ok : c6.all (good src entry)=true := by
  refine group8 (good src entry) 130 131 132 133 134 136 137 138 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c7_ok : c7.all (good src entry)=true := by
  refine group8 (good src entry) 140 144 145 148 152 161 162 164 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c8_ok : c8.all (good src entry)=true := by
  refine group8 (good src entry) 176 193 194 196 200 257 258 259 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c9_ok : c9.all (good src entry)=true := by
  refine group8 (good src entry) 260 261 262 264 265 266 268 274 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c10_ok : c10.all (good src entry)=true := by
  refine group8 (good src entry) 276 280 289 290 296 321 322 324 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c11_ok : c11.all (good src entry)=true := by
  refine group8 (good src entry) 385 386 388 513 514 515 516 517 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c12_ok : c12.all (good src entry)=true := by
  refine group8 (good src entry) 518 521 522 524 529 530 532 545 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c13_ok : c13.all (good src entry)=true := by
  refine group8 (good src entry) 548 577 578 641 642 769 770 1025 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c14_ok : c14.all (good src entry)=true := by
  refine group6 (good src entry) 1026 1030 1034 1042 1058 2049 ?_ ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked : cases.all (good src entry)=true := by simp only [cases,List.all_append,c0_ok,c1_ok,c2_ok,c3_ok,c4_ok,c5_ok,c6_ok,c7_ok,c8_ok,c9_ok,c10_ok,c11_ok,c12_ok,c13_ok,c14_ok,Bool.true_and]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tailRange : tailMask<2^8192 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tailEntry : YangIntervalTail.includes 12 196608 tailMask=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tailBit (n:ℕ) (h:n≤12) : YangIntervalTail.includes n 196608 (tailMask &&& (2^(2^n)-1))=true := by
  apply List.all_eq_true.mpr
  intro v hv
  have own:=List.mem_range.mp hv
  have hi:=lt_of_lt_of_le own (Nat.pow_le_pow_right (by decide:0<2) h)
  have got:=List.all_eq_true.mp tailEntry v (List.mem_range.mpr hi)
  simpa only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true own,Bool.and_true] using got
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tail9:YangPrefixCover.valid tailMask (tailMask &&& (2^(2^9)-1)) 131072 (YangFiniteWitness.bound 9) (src 9 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem list9:YangIntervalRankCheck.listed 9 (cases.filter (fun a=>decide ((entry a).firstLevel≤9))++late)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original9 (F:Finset (Finset ℕ)) (h:IsArithInterFamily 9 F): F.card≤YangFiniteWitness.bound 9 :=
  YangFinitePacket.finish (by decide) (by decide) cases late checked late_ok list9 (fun G g e=>YangIntervalTail.close (by decide) tail9 tailRange (tailBit 9 (by decide)) G g e) F h
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tail10:YangPrefixCover.valid tailMask (tailMask &&& (2^(2^10)-1)) 131072 (YangFiniteWitness.bound 10) (src 10 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem list10:YangIntervalRankCheck.listed 10 (cases.filter (fun a=>decide ((entry a).firstLevel≤10))++late)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original10 (F:Finset (Finset ℕ)) (h:IsArithInterFamily 10 F): F.card≤YangFiniteWitness.bound 10 :=
  YangFinitePacket.finish (by decide) (by decide) cases late checked late_ok list10 (fun G g e=>YangIntervalTail.close (by decide) tail10 tailRange (tailBit 10 (by decide)) G g e) F h
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tail11:YangPrefixCover.valid tailMask (tailMask &&& (2^(2^11)-1)) 131072 (YangFiniteWitness.bound 11) (src 11 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem list11:YangIntervalRankCheck.listed 11 (cases.filter (fun a=>decide ((entry a).firstLevel≤11))++late)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original11 (F:Finset (Finset ℕ)) (h:IsArithInterFamily 11 F): F.card≤YangFiniteWitness.bound 11 :=
  YangFinitePacket.finish (by decide) (by decide) cases late checked late_ok list11 (fun G g e=>YangIntervalTail.close (by decide) tail11 tailRange (tailBit 11 (by decide)) G g e) F h
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tail12:YangPrefixCover.valid tailMask (tailMask &&& (2^(2^12)-1)) 131072 (YangFiniteWitness.bound 12) (src 12 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem list12:YangIntervalRankCheck.listed 12 (cases.filter (fun a=>decide ((entry a).firstLevel≤12))++late)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem original12 (F:Finset (Finset ℕ)) (h:IsArithInterFamily 12 F): F.card≤YangFiniteWitness.bound 12 :=
  YangFinitePacket.finish (by decide) (by decide) cases late checked late_ok list12 (fun G g e=>YangIntervalTail.close (by decide) tail12 tailRange (tailBit 12 (by decide)) G g e) F h
end YangFiniteCert

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem OMA.solution : OMA.R_arxiv_2607_23004_R1.H2 := by
  intro n lo hi F fam
  by_cases small : n ≤ 6
  · exact YangThroughSix.original n lo small F fam
  · interval_cases n <;> first
      | exact YangPaint7.original F fam
      | exact YangPaint8.original F fam
      | exact YangFiniteCert.original9 F fam
      | exact YangFiniteCert.original10 F fam
      | exact YangFiniteCert.original11 F fam
      | exact YangFiniteCert.original12 F fam
