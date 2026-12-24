import OMAReductions.R_arxiv_2504_08327_R1
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace OMA.Proof2504

open scoped Classical

structure RotSys where
  D : Type
  [ft : Fintype D]
  [de : DecidableEq D]
  rev : Equiv.Perm D
  rev_inv : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  rot : Equiv.Perm D

instance (R : RotSys) : Fintype R.D := R.ft
instance (R : RotSys) : DecidableEq R.D := R.de

noncomputable def orbCount {α : Type} [Fintype α] (p : Equiv.Perm α) : ℕ :=
  Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p))

noncomputable def rface (R : RotSys) : Equiv.Perm R.D := R.rev.trans R.rot

noncomputable def Vcount (R : RotSys) : ℕ := orbCount R.rot
noncomputable def Fcount (R : RotSys) : ℕ := orbCount (rface R)

def RRel (R : RotSys) (a b : R.D) : Prop := b = R.rev a ∨ b = R.rot a

def compSetoid (R : RotSys) : Setoid R.D :=
  ⟨Relation.EqvGen (RRel R), Relation.EqvGen.is_equivalence _⟩

noncomputable def Ccount (R : RotSys) : ℕ :=
  Fintype.card (Quotient (compSetoid R))

noncomputable def twiceG (R : RotSys) : ℤ :=
  (Fintype.card R.D / 2 : ℤ) + 2 * (Ccount R : ℤ) - (Vcount R : ℤ) - (Fcount R : ℤ)

section FR

variable {α : Type} [Fintype α]

lemma exists_pow_mem (p : Equiv.Perm α) (s : Set α) (x : α) (hx : x ∈ s) :
    ∃ k : ℕ, 1 ≤ k ∧ (p ^ k) x ∈ s := by
  refine ⟨orderOf p, orderOf_pos p, ?_⟩
  rw [pow_orderOf_eq_one]
  simpa using hx

noncomputable def retTime (p : Equiv.Perm α) (s : Set α) (x : α) (hx : x ∈ s) : ℕ :=
  Nat.find (exists_pow_mem p s x hx)

lemma retTime_pos (p : Equiv.Perm α) (s : Set α) (x : α) (hx : x ∈ s) :
    1 ≤ retTime p s x hx := (Nat.find_spec (exists_pow_mem p s x hx)).1

lemma retTime_mem (p : Equiv.Perm α) (s : Set α) (x : α) (hx : x ∈ s) :
    (p ^ retTime p s x hx) x ∈ s := (Nat.find_spec (exists_pow_mem p s x hx)).2

lemma retTime_min (p : Equiv.Perm α) (s : Set α) (x : α) (hx : x ∈ s)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < retTime p s x hx) : (p ^ j) x ∉ s := by
  intro hmem
  exact Nat.find_min (exists_pow_mem p s x hx) hj2 ⟨hj1, hmem⟩

noncomputable def frFun (p : Equiv.Perm α) (s : Set α) :
    {x : α // x ∈ s} → {x : α // x ∈ s} :=
  fun x => ⟨(p ^ retTime p s x.1 x.2) x.1, retTime_mem p s x.1 x.2⟩

lemma frFun_injective (p : Equiv.Perm α) (s : Set α) :
    Function.Injective (frFun p s) := by
  intro x y hxy
  have hval : (p ^ retTime p s x.1 x.2) x.1 = (p ^ retTime p s y.1 y.2) y.1 :=
    congrArg Subtype.val hxy
  set k := retTime p s x.1 x.2
  set l := retTime p s y.1 y.2
  have hk : 1 ≤ k := by
    rw [show k = retTime p s x.1 x.2 from rfl]
    exact retTime_pos p s x.1 x.2
  have hl : 1 ≤ l := by
    rw [show l = retTime p s y.1 y.2 from rfl]
    exact retTime_pos p s y.1 y.2
  have hle1 : l ≤ k := by
    by_contra hlt
    have hkl : k < l := by omega
    have hpow : (p ^ l) y.1 = (p ^ k) ((p ^ (l - k)) y.1) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      congr 1
      rw [Nat.add_sub_cancel' hkl.le]
    rw [hpow] at hval
    have hxy' : (p ^ (l - k)) y.1 = x.1 := (p ^ k).injective hval.symm
    have hj1 : 1 ≤ l - k := by omega
    have hj2 : l - k < l := by omega
    have hmem : (p ^ (l - k)) y.1 ∈ s := by rw [hxy']; exact x.2
    exact retTime_min p s y.1 y.2 hj1 hj2 hmem
  have hle2 : k ≤ l := by
    by_contra hlt
    have hkl : l < k := by omega
    have hpow : (p ^ k) x.1 = (p ^ l) ((p ^ (k - l)) x.1) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      congr 1
      rw [Nat.add_sub_cancel' hkl.le]
    rw [hpow] at hval
    have hxy' : (p ^ (k - l)) x.1 = y.1 := (p ^ l).injective hval
    have hj1 : 1 ≤ k - l := by omega
    have hj2 : k - l < k := by omega
    have hmem : (p ^ (k - l)) x.1 ∈ s := by rw [hxy']; exact y.2
    exact retTime_min p s x.1 x.2 hj1 hj2 hmem
  have hkl : k = l := le_antisymm hle2 hle1
  apply Subtype.ext
  have hp : (p ^ k) x.1 = (p ^ l) y.1 := hval
  rw [hkl] at hp
  exact (p ^ l).injective hp

noncomputable def frPerm (p : Equiv.Perm α) (s : Set α) :
    Equiv.Perm {x : α // x ∈ s} :=
  Equiv.ofBijective (frFun p s) ⟨frFun_injective p s,
    Finite.injective_iff_surjective.mp (frFun_injective p s)⟩

end FR

end OMA.Proof2504

namespace OMA.Proof2504

section FRProperties

variable {α : Type} [Fintype α]

lemma frPerm_apply_val (p : Equiv.Perm α) (s : Set α) (x : α) (hx : x ∈ s) :
    (((frPerm p s ⟨x, hx⟩ : {y : α // y ∈ s}) : α)) = (p ^ retTime p s x hx) x := rfl

lemma frPerm_sameCycle_p (p : Equiv.Perm α) (s : Set α) (x : {x : α // x ∈ s}) :
    p.SameCycle x.1 ((frPerm p s x : {y : α // y ∈ s}) : α) := by
  refine ⟨(retTime p s x.1 x.2 : ℤ), ?_⟩
  rw [zpow_natCast]
  exact frPerm_apply_val p s x.1 x.2

lemma sameCycle_fr_of_sameCycle_p (p : Equiv.Perm α) (s : Set α)
    (x y : {x : α // x ∈ s}) (h : p.SameCycle x.1 y.1) :
    (frPerm p s).SameCycle x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hmain : ∀ (n : ℕ) (x : {x : α // x ∈ s}) (hmem : (p ^ n) x.1 ∈ s),
      (frPerm p s).SameCycle x ⟨(p ^ n) x.1, hmem⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hmem
      cases n with
      | zero =>
        have hval : (⟨(p ^ 0) x.1, hmem⟩ : {y : α // y ∈ s}) = x :=
          Subtype.ext (by simp)
        exact hval.symm.sameCycle _
      | succ m =>
        have hpos : 1 ≤ m + 1 := Nat.succ_pos m
        set k := retTime p s x.1 x.2
        have hk1 : 1 ≤ k := retTime_pos p s x.1 x.2
        have hkm : k ≤ m + 1 := by
          by_contra hlt
          have hlt' : m + 1 < k := by omega
          exact retTime_min p s x.1 x.2 hpos hlt' hmem
        let z : {y : α // y ∈ s} := frPerm p s x
        have hzval : z.1 = (p ^ k) x.1 := frPerm_apply_val p s x.1 x.2
        have hx_z : (frPerm p s).SameCycle x z := ⟨1, by simp [z]⟩
        rcases lt_or_eq_of_le hkm with hlt | heq
        · have hmul : (p ^ (m + 1)) x.1 = (p ^ (m + 1 - k)) z.1 := by
            rw [hzval, ← Equiv.Perm.mul_apply, ← pow_add]
            congr 1
            rw [Nat.sub_add_cancel hkm]
          have hnewmem : (p ^ (m + 1 - k)) z.1 ∈ s := by
            rw [← hmul]
            exact hmem
          have hltn : m + 1 - k < m + 1 := by omega
          have ihz := ih (m + 1 - k) hltn z hnewmem
          have hy_eq : (⟨(p ^ (m + 1)) x.1, hmem⟩ : {y : α // y ∈ s}) =
              ⟨(p ^ (m + 1 - k)) z.1, hnewmem⟩ := Subtype.ext hmul
          rw [hy_eq]
          exact hx_z.trans ihz
        · have hkn : (p ^ (m + 1)) x.1 = z.1 := by
            rw [← heq, hzval]
          have hy_eq : (⟨(p ^ (m + 1)) x.1, hmem⟩ : {y : α // y ∈ s}) = z :=
            Subtype.ext hkn
          rw [hy_eq]
          exact hx_z
  have hyw : y = ⟨(p ^ n) x.1, by rw [hn]; exact y.2⟩ := by
    apply Subtype.ext
    simp only
    exact hn.symm
  rw [hyw]
  exact hmain n x (by rw [hn]; exact y.2)

lemma sameCycle_fr_iff (p : Equiv.Perm α) (s : Set α)
    (x y : {x : α // x ∈ s}) :
    (frPerm p s).SameCycle x y ↔ p.SameCycle x.1 y.1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have hmain : ∀ n : ℕ, p.SameCycle x.1 ((((frPerm p s) ^ n) x : {y : α // y ∈ s}) : α) := by
      intro n
      induction n with
      | zero =>
        exact Equiv.Perm.SameCycle.refl _ _
      | succ m ih =>
        have hpow : ((frPerm p s) ^ (m + 1)) x = frPerm p s (((frPerm p s) ^ m) x) := by
          rw [pow_succ']
          rfl
        rw [hpow, Subtype.coe_mk]
        have hstep := frPerm_sameCycle_p p s (((frPerm p s) ^ m) x)
        exact ih.trans hstep
    have hx := hmain n
    rwa [hn] at hx
  · exact sameCycle_fr_of_sameCycle_p p s x y

end FRProperties

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section QuotCard

variable {α : Type} [Fintype α]

noncomputable def frQuotMap (p : Equiv.Perm α) (s : Set α) :
    Quotient (Equiv.Perm.SameCycle.setoid (frPerm p s)) →
      Quotient (Equiv.Perm.SameCycle.setoid p) :=
  Quotient.lift (fun x : {x : α // x ∈ s} =>
      Quotient.mk (Equiv.Perm.SameCycle.setoid p) x.1)
    (fun x y hxy => Quotient.sound ((sameCycle_fr_iff p s x y).mp hxy))

lemma frQuotMap_injective (p : Equiv.Perm α) (s : Set α) :
    Function.Injective (frQuotMap p s) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
      apply Quotient.sound
      exact (sameCycle_fr_iff p s x y).mpr (Quotient.exact h)

lemma frQuotMap_mk (p : Equiv.Perm α) (s : Set α) (x : {x : α // x ∈ s}) :
    frQuotMap p s (Quotient.mk _ x) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid p) x.1 := rfl

def DisjFrom (p : Equiv.Perm α) (s : Set α)
    (q : Quotient (Equiv.Perm.SameCycle.setoid p)) : Prop :=
  ∀ x : {x : α // x ∈ s}, Quotient.mk (Equiv.Perm.SameCycle.setoid p) x.1 ≠ q

lemma disj_iff_not_range (p : Equiv.Perm α) (s : Set α)
    (q : Quotient (Equiv.Perm.SameCycle.setoid p)) :
    DisjFrom p s q ↔ q ∉ Set.range (frQuotMap p s) := by
  constructor
  · intro h hmem
    obtain ⟨r, hr⟩ := hmem
    induction r using Quotient.inductionOn with
    | h x =>
      apply h x
      rw [frQuotMap_mk] at hr
      exact hr
  · intro h x hxq
    apply h
    refine ⟨Quotient.mk _ x, ?_⟩
    rw [frQuotMap_mk]
    exact hxq

lemma card_fr_add_disj (p : Equiv.Perm α) (s : Set α) :
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (frPerm p s))) +
      Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) // DisjFrom p s q} =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) := by
  classical
  let f := frQuotMap p s
  have hinj := frQuotMap_injective p s
  have h1 : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (frPerm p s))) =
      Fintype.card (Set.range f) := by
    exact Fintype.card_congr (Equiv.ofInjective f hinj)
  have h2 : Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) // DisjFrom p s q} =
      Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) // q ∉ Set.range f} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun q => disj_iff_not_range p s q)
  have h3 : Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) // q ∉ Set.range f} =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) -
        Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) // q ∈ Set.range f} := by
    exact Fintype.card_subtype_compl (fun q : Quotient (Equiv.Perm.SameCycle.setoid p) =>
      q ∈ Set.range f)
  have h4 : Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) // q ∈ Set.range f} =
      Fintype.card (Set.range f) := rfl
  have hle : Fintype.card (Set.range f) ≤
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) :=
    Fintype.card_le_of_injective (fun x : Set.range f => x.1) Subtype.val_injective
  rw [h1, h2, h3, h4]
  omega

end QuotCard

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section PairLost

variable {α : Type} [Fintype α]

def pairT (a b : α) : Set α := {x : α | x ≠ a ∧ x ≠ b}

noncomputable def pairCount (p : Equiv.Perm α) (a b : α) : ℕ :=
  Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (frPerm p (pairT a b))))

noncomputable def pairLost (p : Equiv.Perm α) (a b : α) : ℕ :=
  Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) // DisjFrom p (pairT a b) q}

lemma pairCount_add_lost (p : Equiv.Perm α) (a b : α) :
    pairCount p a b + pairLost p a b =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) :=
  card_fr_add_disj p (pairT a b)

lemma mk_eq_mk_iff (p : Equiv.Perm α) (x y : α) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid p) x =
      Quotient.mk (Equiv.Perm.SameCycle.setoid p) y ↔ p.SameCycle x y :=
  Quotient.eq

lemma disj_mk (p : Equiv.Perm α) (s : Set α) (x : α) :
    DisjFrom p s (Quotient.mk (Equiv.Perm.SameCycle.setoid p) x) ↔
      ∀ y : {y : α // y ∈ s}, ¬ p.SameCycle y.1 x := by
  constructor
  · intro h y hy
    exact h y ((mk_eq_mk_iff p y.1 x).mpr hy)
  · intro h y hy
    have hxy : p.SameCycle y.1 x := (mk_eq_mk_iff p y.1 x).mp hy
    exact h y hxy

lemma card_subtype_two {β : Type*} [Fintype β] {P : β → Prop}
    (u v : β) (huv : u ≠ v) (hu : P u) (hv : P v)
    (h : ∀ x, P x → x = u ∨ x = v) :
    Fintype.card {x : β // P x} = 2 := by
  classical
  let f : Bool → {x : β // P x} := fun b => if b then ⟨u, hu⟩ else ⟨v, hv⟩
  have hsurj : Function.Surjective f := by
    intro x
    rcases h x.1 x.2 with hx | hx
    · refine ⟨true, ?_⟩
      apply Subtype.ext
      simp [f, hx]
    · refine ⟨false, ?_⟩
      apply Subtype.ext
      simp [f, hx]
  have hinj : Function.Injective f := by
    intro b1 b2 hb
    cases b1 <;> cases b2
    · rfl
    · exfalso
      have := congrArg Subtype.val hb
      simp [f] at this
      exact huv this.symm
    · exfalso
      have := congrArg Subtype.val hb
      simp [f] at this
      exact huv this
    · rfl
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  simpa [Fintype.card_bool] using hcard.symm

lemma lost_eq_two_of_fixed (p : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (ha : p a = a) (hb : p b = b) :
    pairLost p a b = 2 := by
  classical
  have hdisj : ∀ x : α, DisjFrom p (pairT a b)
      (Quotient.mk (Equiv.Perm.SameCycle.setoid p) x) ↔ x = a ∨ x = b := by
    intro x
    rw [disj_mk]
    constructor
    · intro h
      by_contra hx
      have hxa : x ≠ a := fun h' => hx (Or.inl h')
      have hxb : x ≠ b := fun h' => hx (Or.inr h')
      exact h ⟨x, ⟨hxa, hxb⟩⟩ (Equiv.Perm.SameCycle.refl _ _)
    · intro hx y hy
      rcases hx with hxa | hxb
      · rw [hxa] at hy
        have hya : y.1 = a := (hy.symm.eq_of_left ha).symm
        exact y.2.1 hya
      · rw [hxb] at hy
        have hyb : y.1 = b := (hy.symm.eq_of_left hb).symm
        exact y.2.2 hyb
  have hne : Quotient.mk (Equiv.Perm.SameCycle.setoid p) a ≠
      Quotient.mk (Equiv.Perm.SameCycle.setoid p) b := by
    intro h
    have hsc : p.SameCycle a b := (mk_eq_mk_iff p a b).mp h
    have hba : a = b := hsc.eq_of_left ha
    exact hab hba
  have hcard := card_subtype_two
    (P := fun q : Quotient (Equiv.Perm.SameCycle.setoid p) => DisjFrom p (pairT a b) q)
    (Quotient.mk _ a) (Quotient.mk _ b) hne
    ((hdisj a).mpr (Or.inl rfl)) ((hdisj b).mpr (Or.inr rfl))
    (fun q hq => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rcases (hdisj x).mp hq with hxa | hxb
      · exact Or.inl (by rw [hxa])
      · exact Or.inr (by rw [hxb]))
  simpa [pairLost] using hcard

lemma lost_eq_one_of_fix_left (p : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (ha : p a = a) (hb : p b ≠ b) :
    pairLost p a b = 1 := by
  classical
  have hdisj : ∀ x : α, DisjFrom p (pairT a b)
      (Quotient.mk (Equiv.Perm.SameCycle.setoid p) x) ↔ x = a := by
    intro x
    rw [disj_mk]
    constructor
    · intro h
      by_contra hxa
      by_cases hxb : x = b
      · have hpbT : p b ∈ pairT a b := by
          refine ⟨?_, hb⟩
          intro hpa
          have hba : b = a := p.injective (hpa.trans ha.symm)
          exact hab hba.symm
        exact h ⟨p b, hpbT⟩ (by
          rw [hxb]
          exact (show p.SameCycle b (p b) from ⟨1, by simp⟩).symm)
      · exact h ⟨x, ⟨hxa, hxb⟩⟩ (Equiv.Perm.SameCycle.refl _ _)
    · intro hx y hy
      rw [hx] at hy
      have hya : y.1 = a := (hy.symm.eq_of_left ha).symm
      exact y.2.1 hya
  have hu : DisjFrom p (pairT a b) (Quotient.mk _ a) := (hdisj a).mpr rfl
  have hcard : Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) //
      DisjFrom p (pairT a b) q} = 1 := by
    let f : Unit → {q : Quotient (Equiv.Perm.SameCycle.setoid p) //
        DisjFrom p (pairT a b) q} := fun _ => ⟨Quotient.mk _ a, hu⟩
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨x, hx⟩ := Quotient.exists_rep q.1
      have hqx : DisjFrom p (pairT a b) (Quotient.mk _ x) := by rw [hx]; exact q.2
      have hxa : x = a := (hdisj x).mp hqx
      refine ⟨(), ?_⟩
      apply Subtype.ext
      simp only [f]
      rw [← hx, hxa]
    have hinj : Function.Injective f := by
      intro u1 u2 _
      cases u1; cases u2; rfl
    have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
    simpa using hc.symm
  simpa [pairLost] using hcard

lemma lost_eq_one_of_fix_right (p : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (ha : p a ≠ a) (hb : p b = b) :
    pairLost p a b = 1 := by
  have h := lost_eq_one_of_fix_left p (a := b) (b := a) hab.symm hb ha
  have hT : pairT b a = pairT a b := by
    ext x; simp [pairT, and_comm]
  simpa [pairLost, hT] using h

lemma lost_eq_one_of_swap (p : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (ha : p a = b) (hb : p b = a) :
    pairLost p a b = 1 := by
  classical
  have horb : ∀ x : α, p.SameCycle x a → x = a ∨ x = b := by
    intro x hx
    have hiter : ∀ n : ℕ, (p ^ n) a = a ∨ (p ^ n) a = b := by
      intro n
      induction n with
      | zero => exact Or.inl (by simp)
      | succ m ih =>
        have hstep : (p ^ (m + 1)) a = p ((p ^ m) a) := by
          rw [pow_succ']
          rfl
        rw [hstep]
        rcases ih with h | h
        · rw [h, ha]; exact Or.inr rfl
        · rw [h, hb]; exact Or.inl rfl
    have hx' : p.SameCycle a x := hx.symm
    obtain ⟨n, hn⟩ := hx'.exists_nat_pow_eq
    have := hiter n
    rw [hn] at this
    exact this
  have hdisj : ∀ x : α, DisjFrom p (pairT a b)
      (Quotient.mk (Equiv.Perm.SameCycle.setoid p) x) ↔ x = a ∨ x = b := by
    intro x
    rw [disj_mk]
    constructor
    · intro h
      by_contra hx
      have hxa : x ≠ a := fun h' => hx (Or.inl h')
      have hxb : x ≠ b := fun h' => hx (Or.inr h')
      exact h ⟨x, ⟨hxa, hxb⟩⟩ (Equiv.Perm.SameCycle.refl _ _)
    · intro hx y hy
      rcases hx with hxa | hxb
      · rw [hxa] at hy
        rcases horb y.1 hy with hya | hyb
        · exact y.2.1 hya
        · exact y.2.2 hyb
      · rw [hxb] at hy
        have hy' : p.SameCycle y.1 a := hy.trans ⟨1, by simp [hb]⟩
        rcases horb y.1 hy' with hya | hyb
        · exact y.2.1 hya
        · exact y.2.2 hyb
  have hb_eq : Quotient.mk (Equiv.Perm.SameCycle.setoid p) b =
      Quotient.mk (Equiv.Perm.SameCycle.setoid p) a := by
    apply (mk_eq_mk_iff p b a).mpr
    exact ⟨1, by simp [hb]⟩
  have hu : DisjFrom p (pairT a b) (Quotient.mk _ a) := (hdisj a).mpr (Or.inl rfl)
  have hcard : Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid p) //
      DisjFrom p (pairT a b) q} = 1 := by
    let f : Unit → {q : Quotient (Equiv.Perm.SameCycle.setoid p) //
        DisjFrom p (pairT a b) q} := fun _ => ⟨Quotient.mk _ a, hu⟩
    have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨x, hx⟩ := Quotient.exists_rep q.1
      have hqx : DisjFrom p (pairT a b) (Quotient.mk _ x) := by rw [hx]; exact q.2
      have hxa := (hdisj x).mp hqx
      refine ⟨(), ?_⟩
      apply Subtype.ext
      simp only [f]
      rw [← hx]
      rcases hxa with hxa' | hxb'
      · rw [hxa']
      · rw [hxb']
        exact hb_eq.symm
    have hinj : Function.Injective f := by
      intro u1 u2 _
      cases u1; cases u2; rfl
    have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
    simpa using hc.symm
  simpa [pairLost] using hcard

lemma lost_eq_zero (p : Equiv.Perm α) {a b : α} (ha : p a ≠ a) (hb : p b ≠ b)
    (hsw : ¬ (p a = b ∧ p b = a)) :
    pairLost p a b = 0 := by
  classical
  have hnot : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid p),
      DisjFrom p (pairT a b) q → False := by
    intro q hq
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    have hqx : DisjFrom p (pairT a b) (Quotient.mk _ x) := by rw [hx]; exact hq
    have hno : ∀ y : {y : α // y ∈ pairT a b}, ¬ p.SameCycle y.1 x :=
      (disj_mk p (pairT a b) x).mp hqx
    by_cases hxa : x = a
    · subst x
      by_cases hpab : p a = b
      · have hpba : p b ≠ a := fun h => hsw ⟨hpab, h⟩
        have hmem : p b ∈ pairT a b := ⟨hpba, hb⟩
        have hsc : p.SameCycle (p b) a := by
          have h : p.SameCycle a (p b) := by
            refine ⟨2, ?_⟩
            simp [pow_two, hpab]
          exact h.symm
        exact hno ⟨p b, hmem⟩ hsc
      · have hmem : p a ∈ pairT a b := ⟨ha, hpab⟩
        have hsc : p.SameCycle (p a) a :=
          (show p.SameCycle a (p a) from ⟨1, by simp⟩).symm
        exact hno ⟨p a, hmem⟩ hsc
    · by_cases hxb : x = b
      · subst x
        by_cases hpba : p b = a
        · have hpab : p a ≠ b := fun h => hsw ⟨h, hpba⟩
          have hmem : p a ∈ pairT a b := ⟨ha, hpab⟩
          have hsc : p.SameCycle (p a) b := by
            have h : p.SameCycle b (p a) := by
              refine ⟨2, ?_⟩
              simp [pow_two, hpba]
            exact h.symm
          exact hno ⟨p a, hmem⟩ hsc
        · have hmem : p b ∈ pairT a b := ⟨hpba, hb⟩
          have hsc : p.SameCycle (p b) b :=
            (show p.SameCycle b (p b) from ⟨1, by simp⟩).symm
          exact hno ⟨p b, hmem⟩ hsc
      · exact hno ⟨x, ⟨hxa, hxb⟩⟩ (Equiv.Perm.SameCycle.refl _ _)
  haveI : IsEmpty {q // DisjFrom p (pairT a b) q} := ⟨fun q => hnot q.1 q.2⟩
  simpa [pairLost] using (Fintype.card_eq_zero
    (α := {q : Quotient (Equiv.Perm.SameCycle.setoid p) // DisjFrom p (pairT a b) q}))

end PairLost

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section Transpose

variable {α : Type} [Fintype α] [DecidableEq α]

lemma sameCycle_mul_swap_of_pow (p : Equiv.Perm α) {a b x : α} :
    ∀ (n : ℕ) (y : α), (∀ i < n, (p ^ i) x ≠ a ∧ (p ^ i) x ≠ b) →
      (p ^ n) x = y → (p * Equiv.swap a b).SameCycle x y := by
  intro n
  induction n with
  | zero =>
    intro y _ hn
    simp at hn
    subst y
    exact Equiv.Perm.SameCycle.refl _ _
  | succ m ih =>
    intro y hx hn
    let z := (p ^ m) x
    have hprev : ∀ i < m, (p ^ i) x ≠ a ∧ (p ^ i) x ≠ b :=
      fun i hi => hx i (Nat.lt_succ_of_lt hi)
    have hqz : (p * Equiv.swap a b).SameCycle x z := ih z hprev rfl
    have hznot : z ≠ a ∧ z ≠ b := hx m (Nat.lt_succ_self m)
    have hstep : (p * Equiv.swap a b) z = p z := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hznot.1 hznot.2]
    have hpz : p z = (p ^ (m + 1)) x := by
      rw [pow_succ']
      rfl
    have hzy : (p * Equiv.swap a b).SameCycle z y := by
      rw [← hn, ← hpz, ← hstep]
      exact (show (p * Equiv.swap a b).SameCycle z ((p * Equiv.swap a b) z) from
        ⟨1, by simp⟩)
    exact hqz.trans hzy

lemma q_sameCycle_of_p_sameCycle_avoid (p : Equiv.Perm α) {a b x y : α}
    (hxa : ¬ p.SameCycle a x) (hxb : ¬ p.SameCycle b x)
    (h : p.SameCycle x y) : (p * Equiv.swap a b).SameCycle x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  apply sameCycle_mul_swap_of_pow p n y
  · intro i _
    constructor
    · intro hia
      apply hxa
      have hpix : p.SameCycle x ((p ^ i) x) := ⟨i, by simp⟩
      rw [hia] at hpix
      exact hpix.symm
    · intro hib
      apply hxb
      have hpix : p.SameCycle x ((p ^ i) x) := ⟨i, by simp⟩
      rw [hib] at hpix
      exact hpix.symm
  · exact hn

lemma p_sameCycle_of_q_sameCycle_avoid (p : Equiv.Perm α) {a b x y : α}
    (hxa : ¬ p.SameCycle a x) (hxb : ¬ p.SameCycle b x)
    (h : (p * Equiv.swap a b).SameCycle x y) : p.SameCycle x y := by
  let q := p * Equiv.swap a b
  have hmain : ∀ n : ℕ, p.SameCycle x ((q ^ n) x) ∧ (q ^ n) x ≠ a ∧ (q ^ n) x ≠ b := by
    intro n
    induction n with
    | zero =>
      have h0 : (q ^ 0) x = x := by simp
      refine ⟨by rw [h0], ?_, ?_⟩
      · intro hx
        apply hxa
        rw [h0] at hx
        rw [← hx]
      · intro hx
        apply hxb
        rw [h0] at hx
        rw [← hx]
    | succ m ih =>
      have hstep : (q ^ (m + 1)) x = q ((q ^ m) x) := by
        rw [pow_succ']
        rfl
      have hnot : (q ^ m) x ≠ a ∧ (q ^ m) x ≠ b := ⟨ih.2.1, ih.2.2⟩
      have hqz : q ((q ^ m) x) = p ((q ^ m) x) := by
        simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
      have hnext : p.SameCycle ((q ^ m) x) ((q ^ (m + 1)) x) := by
        rw [hstep, hqz]
        exact (show p.SameCycle ((q ^ m) x) (p ((q ^ m) x)) from ⟨1, by simp⟩)
      have hpa : p.SameCycle x ((q ^ (m + 1)) x) := ih.1.trans hnext
      refine ⟨hpa, ?_, ?_⟩
      · intro hqa
        apply hxa
        rw [hqa] at hpa
        exact hpa.symm
      · intro hqb
        apply hxb
        rw [hqb] at hpa
        exact hpa.symm
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hp := (hmain n).1
  rw [hn] at hp
  exact hp

lemma q_same_or_p_sameCycle (p : Equiv.Perm α) {a b x : α}
    (hsame : p.SameCycle a b) (hx : p.SameCycle a x) :
    (p * Equiv.swap a b).SameCycle a x ∨ (p * Equiv.swap a b).SameCycle b x := by
  let q := p * Equiv.swap a b
  have hqa : q a = p b := by
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hqb : q b = p a := by
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
  have hmain : ∀ n : ℕ, q.SameCycle a ((p ^ n) a) ∨ q.SameCycle b ((p ^ n) a) := by
    intro n
    induction n with
    | zero =>
      exact Or.inl (by rw [pow_zero]; exact Equiv.Perm.SameCycle.refl _ _)
    | succ m ih =>
      have hp : (p ^ (m + 1)) a = p ((p ^ m) a) := by
        rw [pow_succ']; rfl
      rw [hp]
      set z := (p ^ m) a
      by_cases hza : z = a
      · right
        rw [hza, ← hqb]
        exact (show q.SameCycle b (q b) from ⟨1, by simp⟩)
      · by_cases hzb : z = b
        · left
          rw [hzb, ← hqa]
          exact (show q.SameCycle a (q a) from ⟨1, by simp⟩)
        · have hstep : q z = p z := by
            simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
          have hzq : q.SameCycle z (p z) := by
            rw [← hstep]
            exact (show q.SameCycle z (q z) from ⟨1, by simp⟩)
          rcases ih with h | h
          · exact Or.inl (h.trans hzq)
          · exact Or.inr (h.trans hzq)
  have h := hmain n
  rw [hn] at h
  exact h

end Transpose

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section TransposeSame

variable {α : Type} [Fintype α] [DecidableEq α]

lemma mulSwap_mem_cycle (p : Equiv.Perm α) {a b z : α}
    (hsab : p.SameCycle a b) (h : p.SameCycle a z) :
    p.SameCycle a ((p * Equiv.swap a b) z) := by
  let q := p * Equiv.swap a b
  have hqa : q a = p b := by
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hqb : q b = p a := by
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  by_cases hza : z = a
  · rw [hza, hqa]
    exact hsab.trans (show p.SameCycle b (p b) from ⟨1, by simp⟩)
  · by_cases hzb : z = b
    · rw [hzb, hqb]
      exact (show p.SameCycle a (p a) from ⟨1, by simp⟩)
    · have hqz : q z = p z := by
        simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
      rw [hqz]
      exact h.trans (show p.SameCycle z (p z) from ⟨1, by simp⟩)

lemma mulSwap_iterate_mem_cycle (p : Equiv.Perm α) {a b z : α}
    (hsab : p.SameCycle a b) (h : p.SameCycle a z) :
    ∀ n : ℕ, p.SameCycle a (((p * Equiv.swap a b) ^ n) z) := by
  intro n
  induction n with
  | zero =>
    simpa using h
  | succ m ih =>
    have hp : ((p * Equiv.swap a b) ^ (m + 1)) z =
        (p * Equiv.swap a b) (((p * Equiv.swap a b) ^ m) z) := by
      rw [pow_succ']; rfl
    rw [hp]
    exact mulSwap_mem_cycle p hsab ih

lemma mulSwap_not_sameCycle_ab (p : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (hsame : p.SameCycle a b) :
    ¬ (p * Equiv.swap a b).SameCycle a b := by
  let q := p * Equiv.swap a b
  have hqa : q a = p b := by
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hqb : q b = p a := by
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hex : ∃ k : ℕ, 0 < k ∧ (p ^ k) a = b := by
    obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hn
      simp at hn
      exact hab hn
    exact ⟨n, Nat.pos_of_ne_zero hn0, hn⟩
  let k := Nat.find hex
  have hk1 : 0 < k := (Nat.find_spec hex).1
  have hkval : (p ^ k) a = b := (Nat.find_spec hex).2
  have hkmin : ∀ j : ℕ, 0 < j → j < k → (p ^ j) a ≠ b := by
    intro j hj1 hj2 hjb
    exact Nat.find_min hex hj2 ⟨hj1, hjb⟩
  have hmid : ∀ j : ℕ, 0 < j → j < k → (p ^ j) a ≠ a ∧ (p ^ j) a ≠ b := by
    intro j hj1 hj2
    refine ⟨?_, hkmin j hj1 hj2⟩
    intro hja
    have hpow : (p ^ (k - j)) ((p ^ j) a) = (p ^ k) a := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hj2)]
    rw [hja, hkval] at hpow
    exact hkmin (k - j) (by omega) (by omega) hpow
  let B : α → Prop := fun x => ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ x = (p ^ j) a
  have hbB : B b := ⟨k, hk1, le_rfl, hkval.symm⟩
  have haB : ¬ B a := by
    rintro ⟨j, hj1, hjk, hja⟩
    have hja' : (p ^ j) a = a := hja.symm
    rcases lt_or_eq_of_le hjk with hjlt | heq
    · exact (hmid j hj1 hjlt).1 hja'
    · rw [heq] at hja'
      rw [hkval] at hja'
      exact hab hja'.symm
  have hstep : ∀ x : α, B x → B (q x) := by
    rintro x ⟨j, hj1, hjk, rfl⟩
    rcases lt_or_eq_of_le hjk with hjlt | heq
    · have hmidj := hmid j hj1 hjlt
      have hqx : q ((p ^ j) a) = p ((p ^ j) a) := by
        simp only [q, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hmidj.1 hmidj.2]
      refine ⟨j + 1, by omega, by omega, ?_⟩
      rw [hqx, pow_succ']
      rfl
    · rw [heq, hkval]
      refine ⟨1, by omega, by omega, ?_⟩
      rw [hqb]
      simp
  have hiter : ∀ n : ℕ, B (((q ^ n) b)) := by
    intro n
    induction n with
    | zero => simpa using hbB
    | succ m ih =>
      have hp : (q ^ (m + 1)) b = q ((q ^ m) b) := by
        rw [pow_succ']; rfl
      rw [hp]
      exact hstep _ ih
  intro h
  have hba : q.SameCycle b a := h.symm
  obtain ⟨n, hn⟩ := hba.exists_nat_pow_eq
  have hBa := hiter n
  rw [hn] at hBa
  exact haB hBa

end TransposeSame

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section TransposeSameEq

variable {α : Type} [Fintype α] [DecidableEq α]

lemma orbCount_mul_swap_of_sameCycle (p : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (hsame : p.SameCycle a b) :
    orbCount (p * Equiv.swap a b) = orbCount p + 1 := by
  classical
  let q := p * Equiv.swap a b
  have hxb_of : ∀ {x : α}, ¬ p.SameCycle a x → ¬ p.SameCycle b x :=
    fun h hb => h (hsame.trans hb)
  have hnot_ab : ¬ q.SameCycle a b := fun h => mulSwap_not_sameCycle_ab p hab hsame h
  -- map from Quotient p to Quotient q
  have hmap_wd : ∀ x y : α, p.SameCycle x y →
      (if p.SameCycle a x then Quotient.mk (Equiv.Perm.SameCycle.setoid q) a
        else Quotient.mk (Equiv.Perm.SameCycle.setoid q) x) =
      (if p.SameCycle a y then Quotient.mk (Equiv.Perm.SameCycle.setoid q) a
        else Quotient.mk (Equiv.Perm.SameCycle.setoid q) y) := by
    intro x y hxy
    by_cases hx : p.SameCycle a x
    · have hy : p.SameCycle a y := hx.trans hxy
      rw [if_pos hx, if_pos hy]
    · have hy : ¬ p.SameCycle a y := fun h => hx (h.trans hxy.symm)
      rw [if_neg hx, if_neg hy]
      apply Quotient.sound
      exact q_sameCycle_of_p_sameCycle_avoid p hx (hxb_of hx) hxy
  let mp : Quotient (Equiv.Perm.SameCycle.setoid p) →
      Quotient (Equiv.Perm.SameCycle.setoid q) :=
    Quotient.lift (fun x => if p.SameCycle a x then Quotient.mk _ a else Quotient.mk _ x)
      (fun x y hxy => hmap_wd x y hxy)
  let f : Quotient (Equiv.Perm.SameCycle.setoid p) ⊕ Unit →
      Quotient (Equiv.Perm.SameCycle.setoid q) :=
    Sum.elim mp (fun _ => Quotient.mk (Equiv.Perm.SameCycle.setoid q) b)
  have hmp_out : ∀ x : α, ¬ p.SameCycle a x →
      mp (Quotient.mk (Equiv.Perm.SameCycle.setoid p) x) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid q) x := by
    intro x hx
    simp only [mp, Quotient.lift_mk, if_neg hx]
  have hmp_in : ∀ x : α, p.SameCycle a x →
      mp (Quotient.mk (Equiv.Perm.SameCycle.setoid p) x) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid q) a := by
    intro x hx
    simp only [mp, Quotient.lift_mk, if_pos hx]
  -- q orbit membership stays in p-cycle Q
  have hQ_iter : ∀ (z : α), p.SameCycle a z → ∀ n : ℕ,
      p.SameCycle a (((q ^ n) z)) := by
    intro z hz n
    induction n with
    | zero => simpa using hz
    | succ m ih =>
      have hp : (q ^ (m + 1)) z = q ((q ^ m) z) := by
        rw [pow_succ']; rfl
      rw [hp]
      exact mulSwap_mem_cycle p hsame ih
  have hnot_q_a_out : ∀ x : α, ¬ p.SameCycle a x →
      ¬ q.SameCycle a x ∧ ¬ q.SameCycle b x := by
    intro x hx
    constructor
    · intro hqx
      obtain ⟨n, hn⟩ := hqx.exists_nat_pow_eq
      have hQ := hQ_iter a (Equiv.Perm.SameCycle.refl p a) n
      rw [hn] at hQ
      exact hx hQ
    · intro hqbx
      obtain ⟨n, hn⟩ := hqbx.exists_nat_pow_eq
      have hQ0 : p.SameCycle a b := hsame
      have hQ := hQ_iter b hsame n
      rw [hn] at hQ
      exact hx hQ
  -- surjectivity
  have hsurj : Function.Surjective f := by
    intro qc
    induction qc using Quotient.inductionOn with
    | h x =>
      by_cases hqa : q.SameCycle a x
      · refine ⟨Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid p) a), ?_⟩
        change mp (Quotient.mk _ a) = Quotient.mk _ x
        rw [hmp_in a (Equiv.Perm.SameCycle.refl p a)]
        exact Quotient.sound hqa
      · by_cases hqb : q.SameCycle b x
        · refine ⟨Sum.inr (), ?_⟩
          change Quotient.mk _ b = Quotient.mk _ x
          exact Quotient.sound hqb
        · have hpx : ¬ p.SameCycle a x := by
            intro h
            rcases q_same_or_p_sameCycle p hsame h with h' | h'
            · exact hqa h'
            · exact hqb h'
          refine ⟨Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid p) x), ?_⟩
          change mp (Quotient.mk _ x) = Quotient.mk _ x
          rw [hmp_out x hpx]
  -- injectivity
  have h_inl_ne_inr : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid p),
      f (Sum.inl c) ≠ f (Sum.inr ()) := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      intro hEq
      change mp (Quotient.mk _ x) = Quotient.mk _ b at hEq
      by_cases hx : p.SameCycle a x
      · rw [hmp_in x hx] at hEq
        exact hnot_ab (Quotient.exact hEq)
      · rw [hmp_out x hx] at hEq
        have hqb : q.SameCycle b x := (Quotient.exact hEq).symm
        obtain ⟨n, hn⟩ := hqb.exists_nat_pow_eq
        have hQ := hQ_iter b hsame n
        rw [hn] at hQ
        exact hx hQ
  have hinj : Function.Injective f := by
    intro u1 u2 hEq
    cases u1 with
    | inl c1 =>
      cases u2 with
      | inl c2 =>
        induction c1 using Quotient.inductionOn with
        | h x =>
          induction c2 using Quotient.inductionOn with
          | h y =>
            change mp (Quotient.mk _ x) = mp (Quotient.mk _ y) at hEq
            by_cases hx : p.SameCycle a x <;> by_cases hy : p.SameCycle a y
            · rw [hmp_in x hx, hmp_in y hy] at hEq
              exact congrArg Sum.inl (by
                apply Quotient.sound
                exact (hx.symm.trans hy))
            · rw [hmp_in x hx, hmp_out y hy] at hEq
              have hqay : q.SameCycle a y := Quotient.exact hEq
              obtain ⟨n, hn⟩ := hqay.exists_nat_pow_eq
              have hQ := hQ_iter a (Equiv.Perm.SameCycle.refl p a) n
              rw [hn] at hQ
              exact absurd hQ hy
            · rw [hmp_out x hx, hmp_in y hy] at hEq
              have hqax : q.SameCycle a x := Quotient.exact hEq.symm
              obtain ⟨n, hn⟩ := hqax.exists_nat_pow_eq
              have hQ := hQ_iter a (Equiv.Perm.SameCycle.refl p a) n
              rw [hn] at hQ
              exact absurd hQ hx
            · rw [hmp_out x hx, hmp_out y hy] at hEq
              have hqxy : q.SameCycle x y := Quotient.exact hEq
              have hpxy : p.SameCycle x y :=
                p_sameCycle_of_q_sameCycle_avoid p hx (hxb_of hx) hqxy
              exact congrArg Sum.inl (Quotient.sound hpxy)
      | inr u2 =>
        exact absurd hEq (h_inl_ne_inr c1)
    | inr u1 =>
      cases u2 with
      | inl c2 =>
        exact absurd hEq.symm (h_inl_ne_inr c2)
      | inr u2 =>
        rfl
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f hbij)
  have hsum : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p) ⊕ Unit) =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) + 1 := by
    simp [Fintype.card_sum]
  have hout : orbCount q = orbCount p + 1 := by
    unfold orbCount
    rw [hcard.symm, hsum]
  simpa [q] using hout

end TransposeSameEq

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section TransposeDiffEq

variable {α : Type} [Fintype α] [DecidableEq α]

lemma mulSwap_union_mem (p : Equiv.Perm α) {a b x : α}
    (h : p.SameCycle a x ∨ p.SameCycle b x) :
    p.SameCycle a ((p * Equiv.swap a b) x) ∨ p.SameCycle b ((p * Equiv.swap a b) x) := by
  let q := p * Equiv.swap a b
  have hqa : q a = p b := by
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hqb : q b = p a := by
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rcases h with h | h
  · by_cases hxa : x = a
    · right
      rw [hxa, hqa]
      exact (show p.SameCycle b (p b) from ⟨1, by simp⟩)
    · by_cases hxb : x = b
      · left
        rw [hxb, hqb]
        exact (show p.SameCycle a (p a) from ⟨1, by simp⟩)
      · left
        have hqx : q x = p x := by
          simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [hqx]
        exact h.trans (show p.SameCycle x (p x) from ⟨1, by simp⟩)
  · by_cases hxa : x = a
    · right
      rw [hxa, hqa]
      exact (show p.SameCycle b (p b) from ⟨1, by simp⟩)
    · by_cases hxb : x = b
      · left
        rw [hxb, hqb]
        exact (show p.SameCycle a (p a) from ⟨1, by simp⟩)
      · right
        have hqx : q x = p x := by
          simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [hqx]
        exact h.trans (show p.SameCycle x (p x) from ⟨1, by simp⟩)

lemma mulSwap_iterate_union_mem (p : Equiv.Perm α) {a b x : α}
    (h : p.SameCycle a x ∨ p.SameCycle b x) :
    ∀ n : ℕ, p.SameCycle a (((p * Equiv.swap a b) ^ n) x) ∨
      p.SameCycle b (((p * Equiv.swap a b) ^ n) x) := by
  intro n
  induction n with
  | zero => simpa using h
  | succ m ih =>
    have hp : ((p * Equiv.swap a b) ^ (m + 1)) x =
        (p * Equiv.swap a b) (((p * Equiv.swap a b) ^ m) x) := by
      rw [pow_succ']; rfl
    rw [hp]
    exact mulSwap_union_mem p ih

lemma mulSwap_sameCycle_of_mem_Qa (p : Equiv.Perm α) {a b x : α}
    (hnot : ¬ p.SameCycle a b) (h : p.SameCycle a x) :
    (p * Equiv.swap a b).SameCycle a x := by
  by_cases hxa : x = a
  · rw [hxa]
  have hex : ∃ n : ℕ, 0 < n ∧ (p ^ n) x = a := by
    have h' : p.SameCycle x a := h.symm
    obtain ⟨n, hn⟩ := h'.exists_nat_pow_eq
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hn
      simp at hn
      exact hxa hn
    exact ⟨n, Nat.pos_of_ne_zero hn0, hn⟩
  let n := Nat.find hex
  have hn1 : 0 < n := (Nat.find_spec hex).1
  have hnval : (p ^ n) x = a := (Nat.find_spec hex).2
  have hnmin : ∀ i : ℕ, 0 < i → i < n → (p ^ i) x ≠ a := by
    intro i hi1 hi2 hia
    exact Nat.find_min hex hi2 ⟨hi1, hia⟩
  have hxnot_b : x ≠ b := by
    intro hxb
    apply hnot
    rw [← hxb]
    exact h
  have hcond : ∀ i < n, (p ^ i) x ≠ a ∧ (p ^ i) x ≠ b := by
    intro i hi
    constructor
    · by_cases hi0 : i = 0
      · subst i; simpa using hxa
      · exact hnmin i (Nat.pos_of_ne_zero hi0) hi
    · intro hib
      apply hnot
      have hxi : p.SameCycle a x := h
      have hpi : p.SameCycle x ((p ^ i) x) := ⟨i, by simp⟩
      rw [hib] at hpi
      exact hxi.trans hpi
  have hqx : (p * Equiv.swap a b).SameCycle x a :=
    sameCycle_mul_swap_of_pow p n a hcond hnval
  exact hqx.symm

lemma mulSwap_sameCycle_of_mem_Qb (p : Equiv.Perm α) {a b x : α}
    (hnot : ¬ p.SameCycle a b) (h : p.SameCycle b x) :
    (p * Equiv.swap a b).SameCycle b x := by
  have hnot' : ¬ p.SameCycle b a := fun h' => hnot h'.symm
  have h' := mulSwap_sameCycle_of_mem_Qa p (a := b) (b := a) hnot' h
  have hswap : Equiv.swap b a = Equiv.swap a b := Equiv.swap_comm b a
  -- conjugation? q' = p * swap b a = p * swap a b
  simpa [hswap] using h'

lemma mulSwap_sameCycle_a_of_union (p : Equiv.Perm α) {a b x : α}
    (hnot : ¬ p.SameCycle a b) (h : p.SameCycle a x ∨ p.SameCycle b x) :
    (p * Equiv.swap a b).SameCycle a x := by
  let q := p * Equiv.swap a b
  rcases h with h | h
  · exact mulSwap_sameCycle_of_mem_Qa p hnot h
  · have hbx : q.SameCycle b x := mulSwap_sameCycle_of_mem_Qb p hnot h
    have hbp : q.SameCycle b (p b) :=
      mulSwap_sameCycle_of_mem_Qb p hnot (show p.SameCycle b (p b) from ⟨1, by simp⟩)
    have hqa : q a = p b := by
      simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hqapb : q.SameCycle a (p b) := by
      rw [← hqa]
      exact (show q.SameCycle a (q a) from ⟨1, by simp⟩)
    exact (hqapb.trans hbp.symm).trans hbx

end TransposeDiffEq

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section TransposeDiffLemma

variable {α : Type} [Fintype α] [DecidableEq α]

lemma orbCount_mul_swap_of_not_sameCycle (p : Equiv.Perm α) {a b : α}
    (hnot : ¬ p.SameCycle a b) :
    orbCount (p * Equiv.swap a b) + 1 = orbCount p := by
  classical
  let q := p * Equiv.swap a b
  have hwd : ∀ x y : α, q.SameCycle x y →
      (if p.SameCycle b x then Quotient.mk (Equiv.Perm.SameCycle.setoid p) a
        else Quotient.mk (Equiv.Perm.SameCycle.setoid p) x) =
      (if p.SameCycle b y then Quotient.mk (Equiv.Perm.SameCycle.setoid p) a
        else Quotient.mk (Equiv.Perm.SameCycle.setoid p) y) := by
    intro x y hq
    by_cases hxbx : p.SameCycle b x <;> by_cases hxby : p.SameCycle b y
    · rw [if_pos hxbx, if_pos hxby]
    · obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
      have hu := mulSwap_iterate_union_mem p (a := a) (b := b) (x := x) (Or.inr hxbx) n
      rw [hn] at hu
      have hay : p.SameCycle a y := by
        rcases hu with h | h
        · exact h
        · exact absurd h hxby
      rw [if_pos hxbx, if_neg hxby]
      exact Quotient.sound hay
    · obtain ⟨n, hn⟩ := hq.symm.exists_nat_pow_eq
      have hu := mulSwap_iterate_union_mem p (a := a) (b := b) (x := y) (Or.inr hxby) n
      rw [hn] at hu
      have hax : p.SameCycle a x := by
        rcases hu with h | h
        · exact h
        · exact absurd h hxbx
      rw [if_neg hxbx, if_pos hxby]
      exact Quotient.sound hax.symm
    · rw [if_neg hxbx, if_neg hxby]
      by_cases hxa : p.SameCycle a x
      · obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
        have hu := mulSwap_iterate_union_mem p (a := a) (b := b) (x := x) (Or.inl hxa) n
        rw [hn] at hu
        have hay : p.SameCycle a y := by
          rcases hu with h | h
          · exact h
          · exact absurd h hxby
        have hpxy : p.SameCycle x y := hxa.symm.trans hay
        exact Quotient.sound hpxy
      · have hpxy := p_sameCycle_of_q_sameCycle_avoid p hxa hxbx hq
        exact Quotient.sound hpxy
  let mq : Quotient (Equiv.Perm.SameCycle.setoid q) →
      Quotient (Equiv.Perm.SameCycle.setoid p) :=
    Quotient.lift (fun x => if p.SameCycle b x then Quotient.mk _ a else Quotient.mk _ x)
      (fun x y hxy => hwd x y hxy)
  have hmq_pos : ∀ x : α, p.SameCycle b x →
      mq (Quotient.mk (Equiv.Perm.SameCycle.setoid q) x) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid p) a := by
    intro x hx
    simp only [mq, Quotient.lift_mk, if_pos hx]
  have hmq_neg : ∀ x : α, ¬ p.SameCycle b x →
      mq (Quotient.mk (Equiv.Perm.SameCycle.setoid q) x) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid p) x := by
    intro x hx
    simp only [mq, Quotient.lift_mk, if_neg hx]
  let f : Quotient (Equiv.Perm.SameCycle.setoid q) ⊕ Unit →
      Quotient (Equiv.Perm.SameCycle.setoid p) :=
    Sum.elim mq (fun _ => Quotient.mk (Equiv.Perm.SameCycle.setoid p) b)
  have hsurj : Function.Surjective f := by
    intro pc
    induction pc using Quotient.inductionOn with
    | h x =>
      by_cases hxb : p.SameCycle b x
      · refine ⟨Sum.inr (), ?_⟩
        change Quotient.mk (Equiv.Perm.SameCycle.setoid p) b =
          Quotient.mk (Equiv.Perm.SameCycle.setoid p) x
        exact Quotient.sound hxb
      · refine ⟨Sum.inl (Quotient.mk (Equiv.Perm.SameCycle.setoid q) x), ?_⟩
        change mq (Quotient.mk _ x) = Quotient.mk _ x
        rw [hmq_neg x hxb]
  have h_inl_ne_inr : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid q),
      f (Sum.inl c) ≠ f (Sum.inr ()) := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      intro hEq
      change mq (Quotient.mk _ x) = Quotient.mk _ b at hEq
      by_cases hxb : p.SameCycle b x
      · rw [hmq_pos x hxb] at hEq
        exact hnot (Quotient.exact hEq)
      · rw [hmq_neg x hxb] at hEq
        exact hxb (Quotient.exact hEq).symm
  have hinj : Function.Injective f := by
    intro u1 u2 hEq
    cases u1 with
    | inl c1 =>
      cases u2 with
      | inl c2 =>
        induction c1 using Quotient.inductionOn with
        | h x =>
          induction c2 using Quotient.inductionOn with
          | h y =>
            change mq (Quotient.mk _ x) = mq (Quotient.mk _ y) at hEq
            by_cases hxbx : p.SameCycle b x <;> by_cases hxby : p.SameCycle b y
            · rw [hmq_pos x hxbx, hmq_pos y hxby] at hEq
              have hqx : q.SameCycle a x :=
                mulSwap_sameCycle_a_of_union p hnot (Or.inr hxbx)
              have hqy : q.SameCycle a y :=
                mulSwap_sameCycle_a_of_union p hnot (Or.inr hxby)
              exact congrArg Sum.inl (Quotient.sound (hqx.symm.trans hqy))
            · rw [hmq_pos x hxbx, hmq_neg y hxby] at hEq
              have hay : p.SameCycle a y := Quotient.exact hEq
              have hqx : q.SameCycle a x :=
                mulSwap_sameCycle_a_of_union p hnot (Or.inr hxbx)
              have hqy : q.SameCycle a y :=
                mulSwap_sameCycle_a_of_union p hnot (Or.inl hay)
              exact congrArg Sum.inl (Quotient.sound (hqx.symm.trans hqy))
            · rw [hmq_neg x hxbx, hmq_pos y hxby] at hEq
              have hax : p.SameCycle a x := Quotient.exact hEq.symm
              have hqx : q.SameCycle a x :=
                mulSwap_sameCycle_a_of_union p hnot (Or.inl hax)
              have hqy : q.SameCycle a y :=
                mulSwap_sameCycle_a_of_union p hnot (Or.inr hxby)
              exact congrArg Sum.inl (Quotient.sound (hqx.symm.trans hqy))
            · rw [hmq_neg x hxbx, hmq_neg y hxby] at hEq
              have hpxy : p.SameCycle x y := Quotient.exact hEq
              have hqxy : q.SameCycle x y := by
                by_cases hxa : p.SameCycle a x
                · have hay : p.SameCycle a y := hxa.trans hpxy
                  have hqx : q.SameCycle a x :=
                    mulSwap_sameCycle_a_of_union p hnot (Or.inl hxa)
                  have hqy : q.SameCycle a y :=
                    mulSwap_sameCycle_a_of_union p hnot (Or.inl hay)
                  exact hqx.symm.trans hqy
                · exact q_sameCycle_of_p_sameCycle_avoid p hxa hxbx hpxy
              exact congrArg Sum.inl (Quotient.sound hqxy)
      | inr u2 =>
        exact absurd hEq (h_inl_ne_inr c1)
    | inr u1 =>
      cases u2 with
      | inl c2 =>
        exact absurd hEq.symm (h_inl_ne_inr c2)
      | inr u2 =>
        rfl
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f hbij)
  have hsum : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid q) ⊕ Unit) =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid q)) + 1 := by
    simp [Fintype.card_sum]
  have hout : orbCount q + 1 = orbCount p := by
    unfold orbCount
    rw [← hcard, hsum]
  simpa [q] using hout

end TransposeDiffLemma

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section FrSwitch

variable {α : Type} [Fintype α] [DecidableEq α]

lemma frPerm_apply_eq_of_switch (p φ : Equiv.Perm α) (T : Set α) (σ : α → α)
    (hTσ : ∀ x, x ∈ T → σ x ∈ T)
    (hout : ∀ y, y ∉ T → σ y = y)
    (hcomp : ∀ z, φ z = p (σ z))
    {x : α} (hx : x ∈ T) :
    ((frPerm φ T ⟨x, hx⟩ : {y : α // y ∈ T}) : α) =
      ((frPerm p T ⟨σ x, hTσ x hx⟩ : {y : α // y ∈ T}) : α) := by
  let u := σ x
  have hu : u ∈ T := hTσ x hx
  let k := retTime p T u hu
  have hiter : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (((φ ^ j) x = (p ^ j) u) ∧ (j < k → (p ^ j) u ∉ T)) := by
    intro j hj1
    induction j with
    | zero => omega
    | succ m ih =>
      intro hjk
      cases m with
      | zero =>
        have hsum : 1 ≤ (0 + 1 - 0) := by omega
        have h1 : (φ ^ 1) x = (p ^ 1) u := by
          have hx1 : (φ ^ 1) x = φ x := by simp
          have hy1 : (p ^ 1) u = p u := by simp
          rw [hx1, hy1, hcomp x]
        refine ⟨h1, ?_⟩
        intro hltk
        have hnot : (p ^ 1) u ∉ T := by
          apply retTime_min p T u hu (j := 1) (by omega) hltk
        simpa using hnot
      | succ q =>
        have hq1 : 1 ≤ q + 1 := Nat.succ_pos q
        have hqk : q + 1 ≤ k := by omega
        have hqlt : q + 1 < k := by omega
        obtain ⟨heq, hnot⟩ := ih hq1 hqk
        have hu_not : (p ^ (q + 1)) u ∉ T := hnot hqlt
        have hstep : (φ ^ (q + 1 + 1)) x = φ ((φ ^ (q + 1)) x) := by
          rw [pow_succ']; rfl
        have hpstep : (p ^ (q + 1 + 1)) u = p ((p ^ (q + 1)) u) := by
          rw [pow_succ']; rfl
        rw [hstep, heq, hpstep, hcomp, hout _ hu_not]
        refine ⟨rfl, ?_⟩
        intro hltk
        have hmin := retTime_min p T u hu (j := q + 1 + 1) (by omega) hltk
        rw [hpstep] at hmin
        exact hmin
  have hk1 : 1 ≤ k := retTime_pos p T u hu
  have hkmem : (p ^ k) u ∈ T := retTime_mem p T u hu
  have hphik_mem : (φ ^ k) x ∈ T := by
    rw [(hiter k hk1 le_rfl).1]
    exact hkmem
  let l := retTime φ T x hx
  have hl1 : 1 ≤ l := retTime_pos φ T x hx
  have hkmem' : (φ ^ k) x ∈ T := hphik_mem
  have hexk : ∃ n, 1 ≤ n ∧ (φ ^ n) x ∈ T := ⟨k, hk1, hphik_mem⟩
  have hlk : l ≤ k := by
    by_contra hlt
    have hkl' : k < l := by omega
    exact retTime_min φ T x hx hk1 hkl' hphik_mem
  have hkl : k ≤ l := by
    by_contra hlt
    have hlk' : l < k := by omega
    have hnot := (hiter l hl1 (le_of_lt hlk')).2 hlk'
    have hmem := retTime_mem φ T x hx
    rw [(hiter l hl1 (le_of_lt hlk')).1] at hmem
    exact hnot hmem
  have hkle : k = l := le_antisymm hkl hlk
  have hvalφ : ((frPerm φ T ⟨x, hx⟩ : {y : α // y ∈ T}) : α) = (φ ^ l) x :=
    frPerm_apply_val φ T x hx
  have hvalp : ((frPerm p T ⟨σ x, hTσ x hx⟩ : {y : α // y ∈ T}) : α) = (p ^ k) u :=
    frPerm_apply_val p T (σ x) (hTσ x hx)
  rw [hvalφ, hvalp]
  rw [← hkle]
  exact (hiter k hk1 le_rfl).1

end FrSwitch

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DeleteEdge

variable (R : RotSys) (d : R.D)

def delT : Set R.D := pairT d (R.rev d)

lemma delT_rev_mem {x : R.D} (hx : x ∈ delT R d) : R.rev x ∈ delT R d := by
  rcases hx with ⟨hxd, hxb⟩
  constructor
  · intro h
    apply hxb
    have hh : R.rev (R.rev x) = R.rev d := congrArg R.rev h
    rw [R.rev_inv] at hh
    exact hh
  · intro h
    apply hxd
    have hh : R.rev (R.rev x) = R.rev (R.rev d) := congrArg R.rev h
    rw [R.rev_inv, R.rev_inv] at hh
    exact hh

noncomputable def delRev : Equiv.Perm {x : R.D // x ∈ delT R d} where
  toFun x := ⟨R.rev x.1, delT_rev_mem R d x.2⟩
  invFun x := ⟨R.rev x.1, delT_rev_mem R d x.2⟩
  left_inv x := by apply Subtype.ext; exact R.rev_inv x.1
  right_inv x := by apply Subtype.ext; exact R.rev_inv x.1

lemma delRev_inv (x : {x : R.D // x ∈ delT R d}) :
    delRev R d (delRev R d x) = x := by
  apply Subtype.ext
  exact R.rev_inv x.1

lemma delRev_ne (x : {x : R.D // x ∈ delT R d}) :
    delRev R d x ≠ x := by
  intro h
  have hval := congrArg Subtype.val h
  exact R.rev_ne x.1 hval

noncomputable def deleteEdge : RotSys where
  D := {x : R.D // x ∈ delT R d}
  ft := Subtype.fintype _
  de := inferInstance
  rev := delRev R d
  rev_inv := delRev_inv R d
  rev_ne := delRev_ne R d
  rot := frPerm R.rot (delT R d)

lemma rface_deleteEdge_apply (x : {y : R.D // y ∈ delT R d}) :
    (rface (deleteEdge R d) x).1 =
      ((frPerm (rface R * Equiv.swap d (R.rev d)) (delT R d) x :
        {y : R.D // y ∈ delT R d}) : R.D) := by
  let p := R.rot
  let b := R.rev d
  let T := delT R d
  let σ : R.D → R.D := fun z => R.rev (Equiv.swap d b z)
  let φ : Equiv.Perm R.D := rface R * Equiv.swap d b
  have hTσ : ∀ z, z ∈ T → σ z ∈ T := by
    intro z hz
    have hswap : Equiv.swap d b z = z :=
      Equiv.swap_apply_of_ne_of_ne hz.1 hz.2
    simp only [σ, hswap]
    exact delT_rev_mem R d hz
  have hout : ∀ y, y ∉ T → σ y = y := by
    intro y hy
    by_cases hd : y = d
    · subst y
      simp only [σ, b, Equiv.swap_apply_left]
      exact R.rev_inv d
    · have hyb : y = b := by
        by_contra hb
        exact hy ⟨hd, hb⟩
      subst y
      simp only [σ, Equiv.swap_apply_right, b]
  have hcomp : ∀ z, φ z = p (σ z) := by
    intro z
    simp only [φ, σ, p, b, Equiv.Perm.mul_apply, rface, Equiv.trans_apply]
  have hswitch := frPerm_apply_eq_of_switch p φ T σ hTσ hout hcomp x.2
  have h1 : (rface (deleteEdge R d) x).1 =
      ((frPerm p T ((delRev R d) x) : {y : R.D // y ∈ T}) : R.D) := rfl
  have hsub : (delRev R d) x = ⟨σ x.1, hTσ x.1 x.2⟩ := by
    apply Subtype.ext
    change R.rev x.1 = R.rev (Equiv.swap d b x.1)
    rw [Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
  rw [h1, hsub]
  exact hswitch.symm

lemma rface_deleteEdge :
    rface (deleteEdge R d) =
      frPerm (rface R * Equiv.swap d (R.rev d)) (delT R d) := by
  apply Equiv.Perm.ext
  intro x
  apply Subtype.ext
  exact rface_deleteEdge_apply R d (x := x)

end DeleteEdge

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DeleteComp

variable (R : RotSys) (d : R.D)

def Comp (R : RotSys) (a b : R.D) : Prop := Relation.EqvGen (RRel R) a b

def delD : Type := {x : R.D // x ∈ delT R d}

lemma rel_comp {a b : R.D} (h : RRel R a b) : Comp R a b :=
  Relation.EqvGen.rel a b h

lemma comp_refl (a : R.D) : Comp R a a := Relation.EqvGen.refl a
lemma comp_symm {a b : R.D} : Comp R a b → Comp R b a := Relation.EqvGen.symm a b
lemma comp_trans {a b c : R.D} : Comp R a b → Comp R b c → Comp R a c :=
  Relation.EqvGen.trans a b c

lemma rel_rev (a : R.D) : RRel R a (R.rev a) := Or.inl rfl

lemma rel_rot (a : R.D) : RRel R a (R.rot a) := Or.inr rfl

lemma comp_rot_pow (a : R.D) : ∀ n : ℕ, Comp R a ((R.rot ^ n) a) := by
  intro n
  induction n with
  | zero => simpa using comp_refl R a
  | succ m ih =>
    have hp : (R.rot ^ (m + 1)) a = R.rot ((R.rot ^ m) a) := by
      rw [pow_succ']; rfl
    rw [hp]
    exact comp_trans R ih (rel_comp R (rel_rot R ((R.rot ^ m) a)))

lemma comp_rev (a : R.D) : Comp R a (R.rev a) := rel_comp R (rel_rev R a)
lemma comp_rev_symm (a : R.D) : Comp R (R.rev a) a := comp_symm R (comp_rev R a)

end DeleteComp

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DeleteComp2

variable (R : RotSys) (d : R.D)

lemma frPerm_apply_of_apply_mem {p : Equiv.Perm R.D} {T : Set R.D} {x : R.D}
    (hx : x ∈ T) (hpx : p x ∈ T) :
    ((frPerm p T ⟨x, hx⟩ : {y : R.D // y ∈ T}) : R.D) = p x := by
  let k := retTime p T x hx
  have hk1 : 1 ≤ k := retTime_pos p T x hx
  have hnotlt : ¬ 1 < k := by
    intro hlt
    exact retTime_min p T x hx (j := 1) le_rfl hlt hpx
  have hk : k = 1 := by omega
  rw [frPerm_apply_val]
  rw [show retTime p T x hx = 1 from hk]
  simp

lemma comp_of_comp_del {x y : (deleteEdge R d).D}
    (h : Comp (deleteEdge R d) x y) : Comp R x.1 y.1 := by
  induction h with
  | rel a b hab =>
    rcases hab with hrev | hrot
    · have hv : b.1 = R.rev a.1 := congrArg Subtype.val hrev
      rw [hv]
      exact comp_rev R a.1
    · have hv : b.1 = ((frPerm R.rot (delT R d) a :
          {z : R.D // z ∈ delT R d}) : R.D) := congrArg Subtype.val hrot
      rw [hv]
      change Comp R a.1 ((frPerm R.rot (delT R d) ⟨a.1, a.2⟩ : {z : R.D // z ∈ delT R d}) : R.D)
      rw [frPerm_apply_val]
      exact comp_rot_pow R a.1 (retTime R.rot (delT R d) a.1 a.2)
  | refl a => exact comp_refl R a.1
  | symm a b _ ih => exact comp_symm R ih
  | trans a b c _ _ ihab ihbc => exact comp_trans R ihab ihbc

lemma eqvGen_of_sameCycle_perm {β : Type} [Fintype β] {p : Equiv.Perm β}
    {x y : β} (h : p.SameCycle x y) :
    Relation.EqvGen (fun a b => b = p a) x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hmain : ∀ m : ℕ, Relation.EqvGen (fun a b => b = p a) x ((p ^ m) x) := by
    intro m
    induction m with
    | zero => simpa using Relation.EqvGen.refl x
    | succ q ih =>
      have hp : (p ^ (q + 1)) x = p ((p ^ q) x) := by
        rw [pow_succ']; rfl
      rw [hp]
      exact Relation.EqvGen.trans x ((p ^ q) x) (p ((p ^ q) x)) ih
        (Relation.EqvGen.rel _ _ rfl)
  have := hmain n
  rwa [hn] at this

lemma comp_del_of_p_sameCycle (x y : {z : R.D // z ∈ delT R d})
    (h : R.rot.SameCycle x.1 y.1) : Comp (deleteEdge R d) x y := by
  have hfr : (frPerm R.rot (delT R d)).SameCycle x y :=
    (sameCycle_fr_iff R.rot (delT R d) x y).mpr h
  have h1 : Relation.EqvGen (fun a b => b = (frPerm R.rot (delT R d)) a) x y :=
    eqvGen_of_sameCycle_perm hfr
  exact Relation.EqvGen.mono (fun a b hab => Or.inr hab) x y h1

end DeleteComp2

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DeleteComp3

variable (R : RotSys) (d : R.D)

lemma notK_mem {x : R.D} (h : ¬ Comp R d x) : x ∈ delT R d := by
  constructor
  · intro hxd
    apply h
    rw [hxd]
    exact comp_refl R d
  · intro hxb
    apply h
    rw [hxb]
    exact comp_rev R d

lemma comp_del_step {a b : R.D}
    (ha : a ∈ delT R d) (hb : b ∈ delT R d) (hab : RRel R a b) :
    Comp (deleteEdge R d) ⟨a, ha⟩ ⟨b, hb⟩ := by
  let T := delT R d
  rcases hab with hrev | hrot
  · apply Relation.EqvGen.rel
    left
    apply Subtype.ext
    exact hrev
  · apply Relation.EqvGen.rel
    right
    apply Subtype.ext
    have hfr := frPerm_apply_of_apply_mem R (p := R.rot) (T := T) ha (by
      rw [← hrot]
      exact hb)
    change b = ((frPerm R.rot T ⟨a, ha⟩ : {z : R.D // z ∈ T}) : R.D)
    rw [hfr, hrot]

lemma comp_del_of_comp_outside {x y : (deleteEdge R d).D}
    (hxK : ¬ Comp R d x.1) (hyK : ¬ Comp R d y.1)
    (h : Comp R x.1 y.1) : Comp (deleteEdge R d) x y := by
  let T := delT R d
  let K : R.D → Prop := fun z => Comp R d z
  have hKiff : ∀ {a b : R.D}, Comp R a b → (K a ↔ K b) := by
    intro a b hab
    constructor
    · intro ha; exact comp_trans R ha hab
    · intro hb; exact comp_trans R hb (comp_symm R hab)
  have hmain : ∀ a b : R.D, Comp R a b →
      (¬K a → ∀ ha : a ∈ T, ∀ hb : b ∈ T,
        Comp (deleteEdge R d) ⟨a, ha⟩ ⟨b, hb⟩) := by
    intro a b h
    induction h with
    | rel a b hab =>
      intro hna ha hb
      exact comp_del_step R d ha hb hab
    | refl a =>
      intro _ ha _
      exact Relation.EqvGen.refl (⟨a, ha⟩ : {z : R.D // z ∈ T})
    | symm a b hab ih =>
      intro hnb hb ha
      have hna : ¬K a := fun hKa => hnb ((hKiff hab).mp hKa)
      exact Relation.EqvGen.symm _ _ (ih hna ha hb)
    | trans a b c hab hbc ihab ihbc =>
      intro hna ha hc
      have hnb : ¬K b := fun hKb => hna ((hKiff hab).mpr hKb)
      have hb : b ∈ T := notK_mem R d hnb
      have h1 := ihab hna ha hb
      have h2 := ihbc hnb hb hc
      exact Relation.EqvGen.trans _ _ _ h1 h2
  exact hmain x.1 y.1 h hxK x.2 y.2

end DeleteComp3

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DeleteGood

variable (R : RotSys) (d : R.D)

def GoodD (x : R.D) : Prop :=
  x = d ∨ x = R.rev d ∨
  ∃ (hx : x ∈ delT R d) (v : {z : R.D // z ∈ delT R d}),
    (R.rot.SameCycle d v.1 ∨ R.rot.SameCycle (R.rev d) v.1) ∧
    Comp (deleteEdge R d) ⟨x, hx⟩ v

lemma good_d : GoodD R d d := Or.inl rfl
lemma good_rev_d : GoodD R d (R.rev d) := Or.inr (Or.inl rfl)

lemma good_of_t_mem_same {x : R.D} (hx : x ∈ delT R d)
    {v : {z : R.D // z ∈ delT R d}}
    (hc : R.rot.SameCycle d v.1 ∨ R.rot.SameCycle (R.rev d) v.1)
    (hcomp : Comp (deleteEdge R d) ⟨x, hx⟩ v) :
    GoodD R d x := by
  exact Or.inr (Or.inr ⟨hx, v, hc, hcomp⟩)

lemma good_step_forward {a b : R.D} (ha : GoodD R d a) (hab : RRel R a b) :
    GoodD R d b := by
  let T := delT R d
  rcases ha with hda | hba | hgood
  · -- a = d
    subst a
    rcases hab with hrev | hrot
    · right; left; exact hrev
    · -- b = rot d
      by_cases hbd : b = d
      · left; exact hbd
      · by_cases hbb : b = R.rev d
        · right; left; exact hbb
        · have hb : b ∈ T := ⟨hbd, hbb⟩
          apply good_of_t_mem_same R d hb (Or.inl ?_) (Relation.EqvGen.refl _)
          change R.rot.SameCycle d b
          rw [hrot]
          exact (show R.rot.SameCycle d (R.rot d) from ⟨1, by simp⟩)
  · -- a = rev d
    subst a
    rcases hab with hrev | hrot
    · have hbd : b = d := by rw [hrev, R.rev_inv]
      rw [hbd]
      exact good_d R d
    · by_cases hbd : b = d
      · left; exact hbd
      · by_cases hbb : b = R.rev d
        · right; left; exact hbb
        · have hb : b ∈ T := ⟨hbd, hbb⟩
          apply good_of_t_mem_same R d hb (Or.inr ?_) (Relation.EqvGen.refl _)
          change R.rot.SameCycle (R.rev d) b
          rw [hrot]
          exact (show R.rot.SameCycle (R.rev d) (R.rot (R.rev d)) from ⟨1, by simp⟩)
  · rcases hgood with ⟨hxa, v, hvcond, hcomp⟩
    rcases hab with hrev | hrot
    · -- b = rev a, in T
      have hb : b ∈ T := by rw [hrev]; exact delT_rev_mem R d hxa
      have hcomp_ab : Comp (deleteEdge R d) ⟨a, hxa⟩ ⟨b, hb⟩ := by
        apply Relation.EqvGen.rel
        left
        apply Subtype.ext
        exact hrev
      exact good_of_t_mem_same R d hb hvcond
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcomp_ab) hcomp)
    · by_cases hbd : b = d
      · left; exact hbd
      · by_cases hbb : b = R.rev d
        · right; left; exact hbb
        · have hb : b ∈ T := ⟨hbd, hbb⟩
          have hp_same : R.rot.SameCycle a b := by
            rw [hrot]
            exact (show R.rot.SameCycle a (R.rot a) from ⟨1, by simp⟩)
          have hcomp_ab : Comp (deleteEdge R d) ⟨a, hxa⟩ ⟨b, hb⟩ :=
            comp_del_of_p_sameCycle R d ⟨a, hxa⟩ ⟨b, hb⟩ hp_same
          exact good_of_t_mem_same R d hb hvcond
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcomp_ab) hcomp)

lemma good_step_backward {a b : R.D} (hb : GoodD R d b) (hab : RRel R a b) :
    GoodD R d a := by
  let T := delT R d
  rcases hb with hdb | hbbd | hgood
  · subst b
    rcases hab with hrev | hrot
    · have ha : a = R.rev d := by
        have h := congrArg R.rev hrev
        rw [R.rev_inv] at h
        exact h.symm
      rw [ha]
      exact good_rev_d R d
    · by_cases had : a = d
      · left; exact had
      · by_cases habd : a = R.rev d
        · right; left; exact habd
        · have ha : a ∈ T := ⟨had, habd⟩
          apply good_of_t_mem_same R d ha (Or.inl ?_) (Relation.EqvGen.refl _)
          change R.rot.SameCycle d a
          exact (show R.rot.SameCycle a d from ⟨1, by simpa using hrot.symm⟩).symm
  · subst b
    rcases hab with hrev | hrot
    · have ha : a = d := by
        have h := congrArg R.rev hrev
        rw [R.rev_inv, R.rev_inv] at h
        exact h.symm
      rw [ha]
      exact good_d R d
    · by_cases had : a = d
      · left; exact had
      · by_cases habd : a = R.rev d
        · right; left; exact habd
        · have ha : a ∈ T := ⟨had, habd⟩
          apply good_of_t_mem_same R d ha (Or.inr ?_) (Relation.EqvGen.refl _)
          change R.rot.SameCycle (R.rev d) a
          exact (show R.rot.SameCycle a (R.rev d) from ⟨1, by simpa using hrot.symm⟩).symm
  · rcases hgood with ⟨hxb, v, hvcond, hcomp⟩
    rcases hab with hrev | hrot
    · have haeq : a = R.rev b := by
        have h := congrArg R.rev hrev
        rw [R.rev_inv] at h
        exact h.symm
      have ha : a ∈ T := by
        rw [haeq]
        exact delT_rev_mem R d hxb
      have hab_comp : Comp (deleteEdge R d) ⟨a, ha⟩ ⟨b, hxb⟩ := by
        apply Relation.EqvGen.symm _ _
        apply Relation.EqvGen.rel
        left
        apply Subtype.ext
        exact haeq
      apply good_of_t_mem_same R d ha hvcond (Relation.EqvGen.trans _ _ _ hab_comp hcomp)
    · by_cases had : a = d
      · left; exact had
      · by_cases habd : a = R.rev d
        · right; left; exact habd
        · have ha : a ∈ T := ⟨had, habd⟩
          have hp_same : R.rot.SameCycle a b := by
            rw [hrot]
            exact (show R.rot.SameCycle a (R.rot a) from ⟨1, by simp⟩)
          have hab_comp : Comp (deleteEdge R d) ⟨a, ha⟩ ⟨b, hxb⟩ :=
            comp_del_of_p_sameCycle R d ⟨a, ha⟩ ⟨b, hxb⟩ hp_same
          apply good_of_t_mem_same R d ha hvcond (Relation.EqvGen.trans _ _ _ hab_comp hcomp)

end DeleteGood

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DeleteGood2

variable (R : RotSys) (d : R.D)

lemma good_iff_of_comp {a b : R.D} (h : Comp R a b) :
    GoodD R d a ↔ GoodD R d b := by
  induction h with
  | rel a b hab =>
    constructor
    · intro hg; exact good_step_forward R d hg hab
    · intro hg; exact good_step_backward R d hg hab
  | refl a => exact Iff.rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ihab ihbc => exact ihab.trans ihbc

lemma good_of_comp_d {x : R.D} (h : Comp R d x) : GoodD R d x := by
  have hiff := good_iff_of_comp R d h
  exact hiff.mp (good_d R d)

lemma good_t_elim {x : R.D} (hx : x ∈ delT R d) (hg : GoodD R d x) :
    ∃ v : {z : R.D // z ∈ delT R d},
      (R.rot.SameCycle d v.1 ∨ R.rot.SameCycle (R.rev d) v.1) ∧
      Comp (deleteEdge R d) ⟨x, hx⟩ v := by
  rcases hg with hxd | hxb | ⟨hx', v, hc, hcomp⟩
  · exact absurd hxd hx.1
  · exact absurd hxb hx.2
  · refine ⟨v, hc, ?_⟩
    simpa using hcomp

lemma comp_del_of_Vd {v w : {z : R.D // z ∈ delT R d}}
    (hv : R.rot.SameCycle d v.1) (hw : R.rot.SameCycle d w.1) :
    Comp (deleteEdge R d) v w := by
  have h : R.rot.SameCycle v.1 w.1 := hv.symm.trans hw
  exact comp_del_of_p_sameCycle R d v w h

lemma comp_del_of_Vb {v w : {z : R.D // z ∈ delT R d}}
    (hv : R.rot.SameCycle (R.rev d) v.1)
    (hw : R.rot.SameCycle (R.rev d) w.1) :
    Comp (deleteEdge R d) v w := by
  have h : R.rot.SameCycle v.1 w.1 := hv.symm.trans hw
  exact comp_del_of_p_sameCycle R d v w h

end DeleteGood2

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section FacePath

variable (R : RotSys) (d : R.D)

lemma Vd_Vb_connected_of_not_face {v w : {z : R.D // z ∈ delT R d}}
    (hv : R.rot.SameCycle d v.1)
    (hw : R.rot.SameCycle (R.rev d) w.1)
    (hnot : ¬ (rface R).SameCycle d (R.rev d)) :
    Comp (deleteEdge R d) v w := by
  let f := rface R
  let b := R.rev d
  let T := delT R d
  have hex : ∃ m : ℕ, 0 < m ∧ (f ^ m) d = d := by
    refine ⟨orderOf f, orderOf_pos f, ?_⟩
    rw [pow_orderOf_eq_one]
    rfl
  let m := Nat.find hex
  have hm1 : 0 < m := (Nat.find_spec hex).1
  have hmval : (f ^ m) d = d := (Nat.find_spec hex).2
  have hmmin : ∀ i : ℕ, 0 < i → i < m → (f ^ i) d ≠ d := by
    intro i hi1 hi2 hid
    exact Nat.find_min hex hi2 ⟨hi1, hid⟩
  let y : ℕ → R.D := fun i => (f ^ i) d
  have hy_succ : ∀ i : ℕ, y (i + 1) = f (y i) := by
    intro i
    simp only [y, pow_succ']
    rfl
  have hy_f : ∀ i : ℕ, f (y i) = R.rot (R.rev (y i)) := by
    intro i
    simp only [y, f, rface, b, Equiv.trans_apply]
  have hy_mem : ∀ i : ℕ, 0 < i → i < m → y i ∈ T := by
    intro i hi1 hi2
    constructor
    · intro hid
      exact hmmin i hi1 hi2 hid
    · intro hib
      apply hnot
      refine ⟨(i : ℤ), ?_⟩
      rw [zpow_natCast]
      exact hib
  -- handle m = 1
  by_cases hm_eq : m = 1
  · have hfd : f d = d := by
      have := hmval
      rw [hm_eq, pow_one] at this
      exact this
    have hpb : R.rot b = d := by
      have hfd' := hy_f 0
      have hy0 : y 0 = d := by simp [y]
      rw [hy0] at hfd'
      rw [hfd'] at hfd
      exact hfd
    have hsame_db : R.rot.SameCycle d b := by
      have h1 : R.rot.SameCycle b d := by
        exact ⟨1, by simp [← hpb]⟩
      exact h1.symm
    have hvw : R.rot.SameCycle v.1 w.1 := hv.symm.trans (hsame_db.trans hw)
    exact comp_del_of_p_sameCycle R d v w hvw
  have hm2 : 2 ≤ m := by omega
  -- main chain
  have base : Comp (deleteEdge R d) ⟨y 1, hy_mem 1 (by omega) (by omega)⟩
      ⟨R.rev (y 1), delT_rev_mem R d (hy_mem 1 (by omega) (by omega))⟩ := by
    apply Relation.EqvGen.rel
    left
    apply Subtype.ext
    rfl
  have hstep : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi_le : i + 1 ≤ m - 1),
      Comp (deleteEdge R d) ⟨y 1, hy_mem 1 (by omega) (by omega)⟩
        ⟨R.rev (y i), delT_rev_mem R d (hy_mem i (by omega) (by omega))⟩ →
      Comp (deleteEdge R d) ⟨y 1, hy_mem 1 (by omega) (by omega)⟩
        ⟨R.rev (y (i + 1)), delT_rev_mem R d (hy_mem (i + 1) (by omega) (by omega))⟩ := by
    intro i hi1 hi_le hprev
    have hyi_mem : y i ∈ T := hy_mem i (by omega) (by omega)
    have hyip1_mem : y (i + 1) ∈ T := hy_mem (i + 1) (by omega) (by omega)
    have hryi_mem : R.rev (y i) ∈ T := delT_rev_mem R d hyi_mem
    have hp_eq : y (i + 1) = R.rot (R.rev (y i)) := by
      rw [hy_succ, hy_f]
    have hp_same : R.rot.SameCycle (R.rev (y i)) (y (i + 1)) := by
      refine ⟨1, ?_⟩
      simp [hp_eq]
    have hcomp1 : Comp (deleteEdge R d) ⟨R.rev (y i), hryi_mem⟩
        ⟨y (i + 1), hyip1_mem⟩ :=
      comp_del_of_p_sameCycle R d ⟨R.rev (y i), hryi_mem⟩ ⟨y (i + 1), hyip1_mem⟩ hp_same
    have hcomp2 : Comp (deleteEdge R d) ⟨y (i + 1), hyip1_mem⟩
        ⟨R.rev (y (i + 1)), delT_rev_mem R d hyip1_mem⟩ := by
      apply Relation.EqvGen.rel
      left
      apply Subtype.ext
      rfl
    exact Relation.EqvGen.trans _ _ _ hprev
      (Relation.EqvGen.trans _ _ _ hcomp1 hcomp2)
  have hchain : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi_le : i ≤ m - 1),
      Comp (deleteEdge R d) ⟨y 1, hy_mem 1 (by omega) (by omega)⟩
        ⟨R.rev (y i), delT_rev_mem R d (hy_mem i (by omega) (by omega))⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi1 hi_le
      rcases eq_or_lt_of_le hi1 with h1i | h1i
      · have hi1' : i = 1 := h1i.symm
        subst i
        exact base
      · have hprev := ih (i - 1) (by omega) (by omega) (by omega)
        have hstepi := hstep (i - 1) (by omega) (by omega) hprev
        have hieq : i - 1 + 1 = i := by omega
        simpa [hieq] using hstepi
  have hy1_mem : y 1 ∈ T := hy_mem 1 (by omega) (by omega)
  have hym1_mem : y (m - 1) ∈ T := hy_mem (m - 1) (by omega) (by omega)
  have hrym1_mem : R.rev (y (m - 1)) ∈ T := delT_rev_mem R d hym1_mem
  have hchain_end := hchain (m - 1) (by omega) le_rfl
  -- y 1 is in Vb
  have hy1_Vb : R.rot.SameCycle b (y 1) := by
    have hy1_eq : y 1 = R.rot b := by
      have h1 := hy_f 0
      have hy0 : y 0 = d := by simp [y]
      rw [hy0] at h1
      change f d = R.rot b
      exact h1
    rw [hy1_eq]
    exact (show R.rot.SameCycle b (R.rot b) from ⟨1, by simp⟩)
  -- rev (y (m-1)) is in Vd
  have hrym1_Vd : R.rot.SameCycle d (R.rev (y (m - 1))) := by
    have hfm : R.rot (R.rev (y (m - 1))) = d := by
      have hs := hy_succ (m - 1)
      have hm_eq' : (m - 1) + 1 = m := by omega
      rw [hm_eq'] at hs
      have hfm' : f (y (m - 1)) = d := by
        rw [← hs]
        exact hmval
      rw [← hy_f (m - 1)]
      exact hfm'
    have hstepd : R.rot.SameCycle (R.rev (y (m - 1))) d := by
      refine ⟨1, ?_⟩
      simp [hfm]
    exact hstepd.symm
  have h_vrd : Comp (deleteEdge R d) v ⟨R.rev (y (m - 1)), hrym1_mem⟩ :=
    comp_del_of_Vd R d hv hrym1_Vd
  have h_wy1 : Comp (deleteEdge R d) w ⟨y 1, hy1_mem⟩ :=
    comp_del_of_Vb R d hw hy1_Vb
  have h_y1w : Comp (deleteEdge R d) ⟨y 1, hy1_mem⟩ w :=
    Relation.EqvGen.symm _ _ h_wy1
  exact Relation.EqvGen.trans _ _ _ h_vrd
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hchain_end) h_y1w)

end FacePath

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DelQuot

variable (R : RotSys) (d : R.D)

noncomputable def delToQuot :
    Quotient (compSetoid (deleteEdge R d)) → Quotient (compSetoid R) :=
  Quotient.lift (fun x : (deleteEdge R d).D =>
      Quotient.mk (compSetoid R) x.1)
    (fun x y hxy => Quotient.sound (comp_of_comp_del R d hxy))

lemma delToQuot_mk (x : (deleteEdge R d).D) :
    delToQuot R d (Quotient.mk (compSetoid (deleteEdge R d)) x) =
      Quotient.mk (compSetoid R) x.1 := rfl

lemma delToQuot_fiber_singleton {q1 q2 : Quotient (compSetoid (deleteEdge R d))}
    (h : delToQuot R d q1 = delToQuot R d q2)
    (h1 : delToQuot R d q1 ≠ Quotient.mk (compSetoid R) d) :
    q1 = q2 := by
  induction q1 using Quotient.inductionOn with
  | h x =>
    induction q2 using Quotient.inductionOn with
    | h y =>
      have hcomp : Comp R x.1 y.1 := Quotient.exact h
      have hxK : ¬ Comp R d x.1 := by
        intro hxd
        apply h1
        rw [delToQuot_mk]
        exact Quotient.sound (comp_symm R hxd)
      have hyK : ¬ Comp R d y.1 := by
        intro hyd
        apply h1
        rw [delToQuot_mk]
        have hxy : Comp R x.1 y.1 := hcomp
        have hxd : Comp R d x.1 := comp_trans R hyd (comp_symm R hxy)
        exact Quotient.sound (comp_symm R hxd)
      apply Quotient.sound
      exact comp_del_of_comp_outside R d hxK hyK hcomp

lemma good_fiber_witness {q : Quotient (compSetoid (deleteEdge R d))}
    (hq : delToQuot R d q = Quotient.mk (compSetoid R) d) :
    ∃ (x : {z : R.D // z ∈ delT R d}) (v : {z : R.D // z ∈ delT R d}),
      q = Quotient.mk (compSetoid (deleteEdge R d)) x ∧
      (R.rot.SameCycle d v.1 ∨ R.rot.SameCycle (R.rev d) v.1) ∧
      Comp (deleteEdge R d) x v := by
  induction q using Quotient.inductionOn with
  | h x =>
    have hcomp : Comp R x.1 d := Quotient.exact hq
    have hkx : Comp R d x.1 := comp_symm R hcomp
    have hg := good_of_comp_d R d hkx
    obtain ⟨v, hc, hcompv⟩ := good_t_elim R d x.2 hg
    exact ⟨x, v, rfl, hc, hcompv⟩

def HasVd : Prop := ∃ v : {z : R.D // z ∈ delT R d}, R.rot.SameCycle d v.1

noncomputable def injC :
    Quotient (compSetoid (deleteEdge R d)) →
      Quotient (compSetoid R) ⊕ Unit :=
  fun q =>
    let c := delToQuot R d q
    if hc : c = Quotient.mk (compSetoid R) d then
      if hvd : HasVd R d then
        if q = Quotient.mk (compSetoid (deleteEdge R d)) (Classical.choose hvd)
          then Sum.inl c else Sum.inr ()
      else Sum.inr ()
    else Sum.inl c

lemma injC_not_fiber (q : Quotient (compSetoid (deleteEdge R d)))
    (h : delToQuot R d q ≠ Quotient.mk (compSetoid R) d) :
    injC R d q = Sum.inl (delToQuot R d q) := by
  simp [injC, h]

end DelQuot

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DelInj

variable (R : RotSys) (d : R.D)

lemma fiber_eq_target_or_Vb (q : Quotient (compSetoid (deleteEdge R d)))
    (hq : delToQuot R d q = Quotient.mk (compSetoid R) d)
    (w : {z : R.D // z ∈ delT R d}) (hw : R.rot.SameCycle d w.1) :
    q = Quotient.mk (compSetoid (deleteEdge R d)) w ∨
      ∃ v : {z : R.D // z ∈ delT R d},
        R.rot.SameCycle (R.rev d) v.1 ∧
        q = Quotient.mk (compSetoid (deleteEdge R d)) v := by
  obtain ⟨x, v, hqx, hc, hcomp⟩ := good_fiber_witness R d hq
  have hqv : q = Quotient.mk (compSetoid (deleteEdge R d)) v :=
    hqx.trans (Quotient.sound hcomp)
  rcases hc with hvd | hvb
  · left
    have hp_same : R.rot.SameCycle v.1 w.1 := hvd.symm.trans hw
    have hvw : Comp (deleteEdge R d) v w :=
      comp_del_of_p_sameCycle R d v w hp_same
    rw [hqv]
    exact Quotient.sound hvw
  · right
    exact ⟨v, hvb, hqv⟩

lemma injC_fiber_choose {q : Quotient (compSetoid (deleteEdge R d))}
    (hvd : HasVd R d)
    (hq : delToQuot R d q = Quotient.mk (compSetoid R) d)
    (hqw : q = Quotient.mk (compSetoid (deleteEdge R d)) (Classical.choose hvd)) :
    injC R d q = Sum.inl (Quotient.mk (compSetoid R) d) := by
  have hq' := hq
  rw [hqw] at hq'
  unfold injC
  rw [hqw]
  simp [hq', hvd]

lemma injC_fiber_not_choose {q : Quotient (compSetoid (deleteEdge R d))}
    (hvd : HasVd R d)
    (hq : delToQuot R d q = Quotient.mk (compSetoid R) d)
    (hqw : q ≠ Quotient.mk (compSetoid (deleteEdge R d)) (Classical.choose hvd)) :
    injC R d q = Sum.inr () := by
  simp [injC, hq, hvd, hqw]

lemma injC_fiber_noVd {q : Quotient (compSetoid (deleteEdge R d))}
    (hvd : ¬ HasVd R d)
    (hq : delToQuot R d q = Quotient.mk (compSetoid R) d) :
    injC R d q = Sum.inr () := by
  simp [injC, hq, hvd]

lemma injC_injective : Function.Injective (injC R d) := by
  intro q1 q2 hEq
  by_cases hd1 : delToQuot R d q1 = Quotient.mk (compSetoid R) d
  · by_cases hd2 : delToQuot R d q2 = Quotient.mk (compSetoid R) d
    · by_cases hvd : HasVd R d
      · let w := Classical.choose hvd
        have hw : R.rot.SameCycle d w.1 := Classical.choose_spec hvd
        let wq := Quotient.mk (compSetoid (deleteEdge R d)) w
        by_cases h1w : q1 = wq
        · have hv1 : injC R d q1 = Sum.inl (Quotient.mk (compSetoid R) d) :=
            injC_fiber_choose R d hvd hd1 h1w
          by_cases h2w : q2 = wq
          · rw [h1w]; exact h2w.symm
          · have hv2 : injC R d q2 = Sum.inr () :=
              injC_fiber_not_choose R d hvd hd2 h2w
            rw [hv1, hv2] at hEq
            exact absurd hEq (by simp)
        · have hv1 : injC R d q1 = Sum.inr () :=
            injC_fiber_not_choose R d hvd hd1 h1w
          by_cases h2w : q2 = wq
          · have hv2 : injC R d q2 = Sum.inl (Quotient.mk (compSetoid R) d) :=
              injC_fiber_choose R d hvd hd2 h2w
            rw [hv1, hv2] at hEq
            exact absurd hEq (by simp)
          · rcases (fiber_eq_target_or_Vb R d q1 hd1 w hw) with hq1w | ⟨v1, hv1b, hqv1⟩
            · exact absurd hq1w h1w
            rcases (fiber_eq_target_or_Vb R d q2 hd2 w hw) with hq2w | ⟨v2, hv2b, hqv2⟩
            · exact absurd hq2w h2w
            have hcomp : Comp (deleteEdge R d) v1 v2 := comp_del_of_Vb R d hv1b hv2b
            rw [hqv1, hqv2]
            exact Quotient.sound hcomp
      · obtain ⟨x1, v1, hq1x, hc1, hcomp1⟩ := good_fiber_witness R d hd1
        have hqv1 : q1 = Quotient.mk (compSetoid (deleteEdge R d)) v1 :=
          hq1x.trans (Quotient.sound hcomp1)
        have hv1b : R.rot.SameCycle (R.rev d) v1.1 := by
          rcases hc1 with hleft | hright
          · exact absurd ⟨v1, hleft⟩ hvd
          · exact hright
        obtain ⟨x2, v2, hq2x, hc2, hcomp2⟩ := good_fiber_witness R d hd2
        have hqv2 : q2 = Quotient.mk (compSetoid (deleteEdge R d)) v2 :=
          hq2x.trans (Quotient.sound hcomp2)
        have hv2b : R.rot.SameCycle (R.rev d) v2.1 := by
          rcases hc2 with hleft | hright
          · exact absurd ⟨v2, hleft⟩ hvd
          · exact hright
        have hcomp : Comp (deleteEdge R d) v1 v2 := comp_del_of_Vb R d hv1b hv2b
        rw [hqv1, hqv2]
        exact Quotient.sound hcomp
    · have hval2 := injC_not_fiber R d q2 hd2
      rw [hval2] at hEq
      have hval1 : injC R d q1 = Sum.inl (Quotient.mk (compSetoid R) d) ∨
          injC R d q1 = Sum.inr () := by
        by_cases hvd : HasVd R d
        · by_cases hqw : q1 = Quotient.mk (compSetoid (deleteEdge R d))
              (Classical.choose hvd)
          · left; exact injC_fiber_choose R d hvd hd1 hqw
          · right; exact injC_fiber_not_choose R d hvd hd1 hqw
        · right; exact injC_fiber_noVd R d hvd hd1
      rcases hval1 with h1 | h1
      · rw [h1] at hEq
        have hc := Sum.inl.inj hEq
        exact absurd hc.symm hd2
      · rw [h1] at hEq
        exact absurd hEq (by simp)
  · by_cases hd2 : delToQuot R d q2 = Quotient.mk (compSetoid R) d
    · have hval1 := injC_not_fiber R d q1 hd1
      rw [hval1] at hEq
      have hval2 : injC R d q2 = Sum.inl (Quotient.mk (compSetoid R) d) ∨
          injC R d q2 = Sum.inr () := by
        by_cases hvd : HasVd R d
        · by_cases hqw : q2 = Quotient.mk (compSetoid (deleteEdge R d))
              (Classical.choose hvd)
          · left; exact injC_fiber_choose R d hvd hd2 hqw
          · right; exact injC_fiber_not_choose R d hvd hd2 hqw
        · right; exact injC_fiber_noVd R d hvd hd2
      rcases hval2 with h2 | h2
      · rw [h2] at hEq
        have hc := Sum.inl.inj hEq
        exact absurd hc hd1
      · rw [h2] at hEq
        exact absurd hEq (by simp)
    · have hval1 := injC_not_fiber R d q1 hd1
      have hval2 := injC_not_fiber R d q2 hd2
      rw [hval1, hval2] at hEq
      have hc : delToQuot R d q1 = delToQuot R d q2 := Sum.inl.inj hEq
      exact delToQuot_fiber_singleton R d hc hd1

end DelInj

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section DelCCount

variable (R : RotSys) (d : R.D)

lemma comp_of_self_p_sameCycle {x y : R.D} (h : R.rot.SameCycle x y) :
    Comp R x y := by
  have h1 : Relation.EqvGen (fun a b => b = R.rot a) x y :=
    eqvGen_of_sameCycle_perm h
  exact Relation.EqvGen.mono (fun a b hab => Or.inr hab) x y h1

lemma Ccount_delete_le_succ :
    Ccount (deleteEdge R d) ≤ Ccount R + 1 := by
  have hle := Fintype.card_le_of_injective (injC R d) (injC_injective R d)
  have hcard : Fintype.card (Quotient (compSetoid R) ⊕ Unit) = Ccount R + 1 := by
    simp [Ccount, Fintype.card_sum]
  rw [hcard] at hle
  simpa [Ccount] using hle

lemma Ccount_delete_succ_data
    (heq : Ccount (deleteEdge R d) = Ccount R + 1) :
    (∃ w : {z : R.D // z ∈ delT R d}, R.rot.SameCycle d w.1) ∧
    (∃ v : {z : R.D // z ∈ delT R d}, R.rot.SameCycle (R.rev d) v.1) ∧
    (∀ (w v : {z : R.D // z ∈ delT R d}),
      R.rot.SameCycle d w.1 → R.rot.SameCycle (R.rev d) v.1 →
      ¬ Comp (deleteEdge R d) w v) := by
  have hcardEq : Fintype.card (Quotient (compSetoid (deleteEdge R d))) =
      Fintype.card (Quotient (compSetoid R) ⊕ Unit) := by
    have hcard : Fintype.card (Quotient (compSetoid R) ⊕ Unit) = Ccount R + 1 := by
      simp [Ccount, Fintype.card_sum]
    rw [hcard]
    simpa [Ccount] using heq
  have hinj := injC_injective R d
  have hsurj : Function.Surjective (injC R d) := by
    by_contra hns
    have hlt := Fintype.card_lt_of_injective_not_surjective (injC R d) hinj hns
    omega
  obtain ⟨qa, hqa⟩ := hsurj (Sum.inl (Quotient.mk (compSetoid R) d))
  obtain ⟨qb, hqb⟩ := hsurj (Sum.inr ())
  -- qa must lie in fiber d, and maps via choose
  have hdqa : delToQuot R d qa = Quotient.mk (compSetoid R) d := by
    by_contra h
    rw [injC_not_fiber R d qa h] at hqa
    have := Sum.inl.inj hqa
    exact h this
  have hvd : HasVd R d := by
    by_contra hv
    have := injC_fiber_noVd R d hv hdqa
    rw [this] at hqa
    exact absurd hqa (by simp)
  let w := Classical.choose hvd
  have hw : R.rot.SameCycle d w.1 := Classical.choose_spec hvd
  have hqaw : qa = Quotient.mk (compSetoid (deleteEdge R d)) w := by
    by_contra hne
    have := injC_fiber_not_choose R d hvd hdqa hne
    rw [this] at hqa
    exact absurd hqa (by simp)
  -- qb in fiber d, not qa
  have hdqb : delToQuot R d qb = Quotient.mk (compSetoid R) d := by
    by_contra h
    rw [injC_not_fiber R d qb h] at hqb
    exact absurd hqb (by simp)
  have hqb_ne : qb ≠ Quotient.mk (compSetoid (deleteEdge R d)) w := by
    intro h
    have hdmkw : delToQuot R d (Quotient.mk (compSetoid (deleteEdge R d)) w) =
        Quotient.mk (compSetoid R) d := by
      change Quotient.mk (compSetoid R) w.1 = Quotient.mk (compSetoid R) d
      exact Quotient.sound (comp_symm R (comp_of_self_p_sameCycle R hw))
    have hcw : injC R d (Quotient.mk (compSetoid (deleteEdge R d)) w) =
        Sum.inl (Quotient.mk (compSetoid R) d) := by
      apply injC_fiber_choose R d hvd hdmkw
      rfl
    rw [h] at hqb
    rw [hcw] at hqb
    exact absurd hqb (by simp)
  obtain ⟨x, v, hqbx, hc, hcomp⟩ := good_fiber_witness R d hdqb
  have hqbv : qb = Quotient.mk (compSetoid (deleteEdge R d)) v :=
    hqbx.trans (Quotient.sound hcomp)
  have hv : R.rot.SameCycle (R.rev d) v.1 := by
    rcases hc with hleft | hright
    · exfalso
      have hp_same : R.rot.SameCycle v.1 w.1 := hleft.symm.trans hw
      have hvw : Comp (deleteEdge R d) v w :=
        comp_del_of_p_sameCycle R d v w hp_same
      exact hqb_ne (hqbv.trans (Quotient.sound hvw))
    · exact hright
  refine ⟨⟨w, hw⟩, ⟨v, hv⟩, ?_⟩
  intro w' v' hw' hv' hconn
  have hww' : Comp (deleteEdge R d) w w' := comp_del_of_Vd R d hw hw'
  have hvv' : Comp (deleteEdge R d) v v' := comp_del_of_Vb R d hv hv'
  have h1 : Comp (deleteEdge R d) w v' :=
    Relation.EqvGen.trans _ _ _ hww' hconn
  have h2 : Comp (deleteEdge R d) v' v :=
    Relation.EqvGen.symm _ _ hvv'
  have hwv : Comp (deleteEdge R d) w v :=
    Relation.EqvGen.trans _ _ _ h1 h2
  have hqweq : Quotient.mk (compSetoid (deleteEdge R d)) w =
      Quotient.mk (compSetoid (deleteEdge R d)) v := Quotient.sound hwv
  exact hqb_ne (hqbv.trans hqweq.symm)

end DelCCount

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section PairLostMore

variable {α : Type} [Fintype α]

lemma pairLost_eq_two_iff (p : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    pairLost p a b = 2 ↔ p a = a ∧ p b = b := by
  constructor
  · intro h
    by_cases ha : p a = a <;> by_cases hb : p b = b
    · exact ⟨ha, hb⟩
    · have := lost_eq_one_of_fix_left p hab ha hb; omega
    · have := lost_eq_one_of_fix_right p hab ha hb; omega
    · by_cases hsw : p a = b ∧ p b = a
      · have := lost_eq_one_of_swap p hab hsw.1 hsw.2; omega
      · have := lost_eq_zero p ha hb hsw; omega
  · rintro ⟨ha, hb⟩
    exact lost_eq_two_of_fixed p hab ha hb

lemma pairLost_eq_zero_iff (p : Equiv.Perm α) {a b : α} (hab : a ≠ b) :
    pairLost p a b = 0 ↔
      p a ≠ a ∧ p b ≠ b ∧ ¬ (p a = b ∧ p b = a) := by
  constructor
  · intro h
    by_cases ha : p a = a <;> by_cases hb : p b = b
    · have := lost_eq_two_of_fixed p hab ha hb; omega
    · have := lost_eq_one_of_fix_left p hab ha hb; omega
    · have := lost_eq_one_of_fix_right p hab ha hb; omega
    · by_cases hsw : p a = b ∧ p b = a
      · have := lost_eq_one_of_swap p hab hsw.1 hsw.2; omega
      · exact ⟨ha, hb, hsw⟩
  · rintro ⟨ha, hb, hsw⟩
    exact lost_eq_zero p ha hb hsw

lemma sameCycle_of_apply_eq {p : Equiv.Perm α} {x y : α} (h : p y = x) :
    p.SameCycle x y := by
  refine ⟨-1, ?_⟩
  rw [zpow_neg_one]
  exact (Equiv.symm_apply_eq p).mpr h.symm

end PairLostMore

section DeletePairClosed

variable (R : RotSys) (d : R.D)

lemma pair_closed_Ccount_succ
    (hclosed : (R.rot d = d ∨ R.rot d = R.rev d) ∧
      (R.rot (R.rev d) = d ∨ R.rot (R.rev d) = R.rev d)) :
    Ccount (deleteEdge R d) + 1 = Ccount R := by
  let b := R.rev d
  let T := delT R d
  have hKpair : ∀ x : R.D, Comp R d x → x = d ∨ x = b := by
    intro x hx
    have hgood := good_of_comp_d R d hx
    have hpres : ∀ z : R.D, (z = d ∨ z = b) → (R.rot z = d ∨ R.rot z = b) := by
      intro z hz
      rcases hz with rfl | rfl
      · exact hclosed.1
      · exact hclosed.2
    have hiter : ∀ (z : R.D), (z = d ∨ z = b) → ∀ n : ℕ, ((R.rot ^ n) z = d ∨ (R.rot ^ n) z = b) := by
      intro z hz n
      induction n with
      | zero => simpa using hz
      | succ m ih =>
        have hp : (R.rot ^ (m + 1)) z = R.rot ((R.rot ^ m) z) := by
          rw [pow_succ']; rfl
        rw [hp]
        exact hpres _ ih
    rcases hgood with hxd | hxb | ⟨hxT, v, hc, hcomp⟩
    · exact Or.inl hxd
    · exact Or.inr hxb
    · exfalso
      rcases hc with hvd | hvb
      · obtain ⟨n, hn⟩ := hvd.exists_nat_pow_eq
        have hp := hiter d (Or.inl rfl) n
        rw [hn] at hp
        rcases hp with h | h
        · exact v.2.1 h
        · exact v.2.2 h
      · obtain ⟨n, hn⟩ := hvb.exists_nat_pow_eq
        have hp := hiter b (Or.inr rfl) n
        rw [hn] at hp
        rcases hp with h | h
        · exact v.2.1 h
        · exact v.2.2 h
  let f : Quotient (compSetoid (deleteEdge R d)) ⊕ Unit → Quotient (compSetoid R) :=
    Sum.elim (delToQuot R d)
      (fun _ => Quotient.mk (compSetoid R) d)
  have hsurj : Function.Surjective f := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      by_cases hxd : x = d
      · refine ⟨Sum.inr (), ?_⟩
        change Quotient.mk (compSetoid R) d = Quotient.mk (compSetoid R) x
        rw [hxd]
      · by_cases hxb : x = b
        · refine ⟨Sum.inr (), ?_⟩
          change Quotient.mk (compSetoid R) d = Quotient.mk (compSetoid R) x
          rw [hxb]
          exact Quotient.sound (comp_rev R d)
        · have hxT : x ∈ T := ⟨hxd, hxb⟩
          refine ⟨Sum.inl (Quotient.mk (compSetoid (deleteEdge R d)) ⟨x, hxT⟩), ?_⟩
          change delToQuot R d (Quotient.mk (compSetoid (deleteEdge R d)) ⟨x, hxT⟩) =
            Quotient.mk (compSetoid R) x
          rfl
  have hinj : Function.Injective f := by
    intro u1 u2 hEq
    cases u1 with
    | inl q1 =>
      cases u2 with
      | inl q2 =>
        induction q1 using Quotient.inductionOn with
        | h x =>
          induction q2 using Quotient.inductionOn with
          | h y =>
            change delToQuot R d (Quotient.mk (compSetoid (deleteEdge R d)) x) =
              delToQuot R d (Quotient.mk (compSetoid (deleteEdge R d)) y) at hEq
            rw [delToQuot_mk, delToQuot_mk] at hEq
            have hcomp : Comp R x.1 y.1 := Quotient.exact hEq
            have hxK : ¬ Comp R d x.1 := by
              intro hdx
              rcases hKpair x.1 hdx with h | h
              · exact x.2.1 h
              · exact x.2.2 h
            have hyK : ¬ Comp R d y.1 := by
              intro hdy
              rcases hKpair y.1 hdy with h | h
              · exact y.2.1 h
              · exact y.2.2 h
            apply congrArg Sum.inl
            apply Quotient.sound
            exact comp_del_of_comp_outside R d hxK hyK hcomp
      | inr u2 =>
        induction q1 using Quotient.inductionOn with
        | h x =>
          change delToQuot R d (Quotient.mk (compSetoid (deleteEdge R d)) x) =
            Quotient.mk (compSetoid R) d at hEq
          rw [delToQuot_mk] at hEq
          have hcomp : Comp R x.1 d := Quotient.exact hEq
          rcases hKpair x.1 (comp_symm R hcomp) with h | h
          · exact absurd h x.2.1
          · exact absurd h x.2.2
    | inr u1 =>
      cases u2 with
      | inl q2 =>
        induction q2 using Quotient.inductionOn with
        | h y =>
          change Quotient.mk (compSetoid R) d =
            delToQuot R d (Quotient.mk (compSetoid (deleteEdge R d)) y) at hEq
          rw [delToQuot_mk] at hEq
          have hcomp : Comp R d y.1 := Quotient.exact hEq
          rcases hKpair y.1 hcomp with h | h
          · exact absurd h y.2.1
          · exact absurd h y.2.2
      | inr u2 => rfl
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f hbij)
  have hsum : Fintype.card (Quotient (compSetoid (deleteEdge R d)) ⊕ Unit) =
      Fintype.card (Quotient (compSetoid (deleteEdge R d))) + 1 := by
    simp [Fintype.card_sum]
  have hout : Ccount (deleteEdge R d) + 1 = Ccount R := by
    unfold Ccount
    rw [← hcard, hsum]
  exact hout

end DeletePairClosed

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section TwoGDelete

variable (R : RotSys) (d : R.D)

lemma rface_apply_rev (z : R.D) : rface R z = R.rot (R.rev z) := rfl

lemma pairLost_eq_of_agree (p q : Equiv.Perm R.D) {a b : R.D} (hab : a ≠ b)
    (hda : q a = p a) (hdb : q b = p b) :
    pairLost q a b = pairLost p a b := by
  by_cases ha : p a = a
  · have hqa : q a = a := by rw [hda, ha]
    by_cases hb : p b = b
    · have hqb : q b = b := by rw [hdb, hb]
      rw [pairLost_eq_two_iff q hab |>.mpr ⟨hqa, hqb⟩,
        pairLost_eq_two_iff p hab |>.mpr ⟨ha, hb⟩]
    · have hqb : q b ≠ b := by rw [hdb]; exact hb
      rw [lost_eq_one_of_fix_left q hab hqa hqb,
        lost_eq_one_of_fix_left p hab ha hb]
  · have hqa : q a ≠ a := by rw [hda]; exact ha
    by_cases hb : p b = b
    · have hqb : q b = b := by rw [hdb, hb]
      rw [lost_eq_one_of_fix_right q hab hqa hqb,
        lost_eq_one_of_fix_right p hab ha hb]
    · have hqb : q b ≠ b := by rw [hdb]; exact hb
      by_cases hsw : p a = b ∧ p b = a
      · have hqsw : q a = b ∧ q b = a := by
          constructor
          · rw [hda]; exact hsw.1
          · rw [hdb]; exact hsw.2
        rw [lost_eq_one_of_swap q hab hqsw.1 hqsw.2,
          lost_eq_one_of_swap p hab hsw.1 hsw.2]
      · have hqsw : ¬ (q a = b ∧ q b = a) := by
          intro h; apply hsw
          constructor
          · rw [← hda]; exact h.1
          · rw [← hdb]; exact h.2
        rw [lost_eq_zero q hqa hqb hqsw, lost_eq_zero p ha hb hsw]

lemma pairLost_le_two (p : Equiv.Perm R.D) {a b : R.D} (hab : a ≠ b) :
    pairLost p a b ≤ 2 := by
  by_cases ha : p a = a <;> by_cases hb : p b = b
  · rw [lost_eq_two_of_fixed p hab ha hb]
  · rw [lost_eq_one_of_fix_left p hab ha hb]; omega
  · rw [lost_eq_one_of_fix_right p hab ha hb]; omega
  · by_cases hsw : p a = b ∧ p b = a
    · rw [lost_eq_one_of_swap p hab hsw.1 hsw.2]; omega
    · rw [lost_eq_zero p ha hb hsw]; omega

lemma face_same_of_pairLost_two (hL : pairLost R.rot d (R.rev d) = 2) :
    (rface R).SameCycle d (R.rev d) := by
  have hab : d ≠ R.rev d := (R.rev_ne d).symm
  have hfix := (pairLost_eq_two_iff R.rot hab).mp hL
  have hgb : (rface R) (R.rev d) = d := by
    change R.rot (R.rev (R.rev d)) = d
    rw [R.rev_inv]
    exact hfix.1
  exact sameCycle_of_apply_eq hgb

lemma pair_closed_of_pairLost_two (hL : pairLost R.rot d (R.rev d) = 2) :
    (R.rot d = d ∨ R.rot d = R.rev d) ∧
    (R.rot (R.rev d) = d ∨ R.rot (R.rev d) = R.rev d) := by
  have hab : d ≠ R.rev d := (R.rev_ne d).symm
  have hfix := (pairLost_eq_two_iff R.rot hab).mp hL
  exact ⟨Or.inl hfix.1, Or.inr hfix.2⟩

lemma swap_of_pairLost_one_not_face
    (hL : pairLost R.rot d (R.rev d) = 1)
    (hnot : ¬ (rface R).SameCycle d (R.rev d)) :
    R.rot d = R.rev d ∧ R.rot (R.rev d) = d := by
  have hab : d ≠ R.rev d := (R.rev_ne d).symm
  by_cases hd : R.rot d = d
  · have hgb : (rface R) (R.rev d) = d := by
      change R.rot (R.rev (R.rev d)) = d
      rw [R.rev_inv]
      exact hd
    exact absurd (sameCycle_of_apply_eq hgb) hnot
  · by_cases hb : R.rot (R.rev d) = R.rev d
    · have hgd : (rface R) d = R.rev d := by
        change R.rot (R.rev d) = R.rev d
        exact hb
      exact absurd (sameCycle_of_apply_eq hgd).symm hnot
    · by_cases hsw : R.rot d = R.rev d ∧ R.rot (R.rev d) = d
      · exact hsw
      · have h0 := lost_eq_zero R.rot hd hb hsw
        omega

end TwoGDelete

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section TwoGDelete2

variable (R : RotSys) (d : R.D)

lemma Vcount_deleteEdge :
    Vcount (deleteEdge R d) = pairCount R.rot d (R.rev d) := rfl

lemma Fcount_deleteEdge :
    Fcount (deleteEdge R d) =
      pairCount (rface R * Equiv.swap d (R.rev d)) d (R.rev d) := by
  rw [Fcount, rface_deleteEdge]
  rfl

lemma swap_mul_face_apply_d :
    (rface R * Equiv.swap d (R.rev d)) d = R.rot d := by
  simp only [Equiv.Perm.mul_apply, rface, Equiv.trans_apply, Equiv.swap_apply_left]
  rw [R.rev_inv]

lemma swap_mul_face_apply_b :
    (rface R * Equiv.swap d (R.rev d)) (R.rev d) = R.rot (R.rev d) := by
  simp only [Equiv.Perm.mul_apply, rface, Equiv.trans_apply, Equiv.swap_apply_right]

lemma pairLost_swap_face_eq :
    pairLost (rface R * Equiv.swap d (R.rev d)) d (R.rev d) =
      pairLost R.rot d (R.rev d) :=
  pairLost_eq_of_agree R R.rot (rface R * Equiv.swap d (R.rev d))
    (R.rev_ne d).symm (swap_mul_face_apply_d R d) (swap_mul_face_apply_b R d)

lemma card_deleteEdge_add_two :
    Fintype.card (deleteEdge R d).D + 2 = Fintype.card R.D := by
  classical
  let T := delT R d
  have hcompl : Fintype.card {x : R.D // x ∉ T} = 2 := by
    have hdT : d ∉ T := fun hd => hd.1 rfl
    have hbT : R.rev d ∉ T := by
      intro hb
      exact hb.2 rfl
    let f : Bool → {x : R.D // x ∉ T} := fun b =>
      if b then ⟨d, hdT⟩ else ⟨R.rev d, hbT⟩
    have hsurj : Function.Surjective f := by
      intro x
      have hx := x.2
      have hx' : x.1 = d ∨ x.1 = R.rev d := by
        by_contra h
        apply hx
        constructor
        · intro hxd; exact h (Or.inl hxd)
        · intro hxb; exact h (Or.inr hxb)
      rcases hx' with hxd | hxb
      · refine ⟨true, ?_⟩
        apply Subtype.ext
        simp [f, hxd]
      · refine ⟨false, ?_⟩
        apply Subtype.ext
        simp [f, hxb]
    have hinj : Function.Injective f := by
      intro b1 b2 hb
      cases b1 <;> cases b2
      · rfl
      · exfalso
        have hval := congrArg Subtype.val hb
        simp [f] at hval
        exact (R.rev_ne d) hval
      · exfalso
        have hval := congrArg Subtype.val hb
        simp [f] at hval
        exact (R.rev_ne d) hval.symm
      · rfl
    have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
    have hc2 : Fintype.card (Bool) = Fintype.card {x : R.D // x ∉ T} := hc
    simpa [Fintype.card_bool] using hc2.symm
  have hfoo := Fintype.card_subtype_compl (fun x : R.D => x ∈ T)
  have hcardT : Fintype.card {x : R.D // x ∈ T} = Fintype.card (deleteEdge R d).D := rfl
  omega

lemma card_div_deleteEdge :
    ((Fintype.card (deleteEdge R d).D / 2 : ℕ) : ℤ) + 1 =
      ((Fintype.card R.D / 2 : ℕ) : ℤ) := by
  have h := card_deleteEdge_add_two R d
  omega

lemma twiceG_delete_le : twiceG (deleteEdge R d) ≤ twiceG R := by
  classical
  let b := R.rev d
  let L := pairLost R.rot d b
  have hab : d ≠ b := (R.rev_ne d).symm
  have hVrel : (Vcount (deleteEdge R d) : ℤ) + (L : ℤ) = (Vcount R : ℤ) := by
    have hp := pairCount_add_lost R.rot d b
    have hVd := Vcount_deleteEdge R d
    unfold Vcount orbCount at hVd ⊢
    rw [hVd]
    change (pairCount R.rot d b : ℤ) + (pairLost R.rot d b : ℤ) =
      (Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid R.rot)) : ℤ)
    exact_mod_cast hp
  let φ := rface R * Equiv.swap d b
  have hFd := Fcount_deleteEdge R d
  have hLf := pairLost_swap_face_eq R d
  have hpairφ := pairCount_add_lost φ d b
  have hFrel_same (hs : (rface R).SameCycle d b) :
      (Fcount (deleteEdge R d) : ℤ) + (L : ℤ) = (Fcount R : ℤ) + 1 := by
    have htrans := orbCount_mul_swap_of_sameCycle (rface R) hab hs
    have hLf' : pairLost φ d b = L := by
      simpa [φ, b, L] using hLf
    have hpair : pairCount φ d b + L = orbCount φ := by
      rw [← hLf']
      simpa [orbCount] using hpairφ
    have hR : orbCount (rface R) = Fcount R := rfl
    have hn : pairCount φ d b + L = Fcount R + 1 := by
      rw [hpair, htrans, hR]
    have hF' : Fcount (deleteEdge R d) = pairCount φ d b := hFd
    rw [hF']
    exact_mod_cast hn
  have hFrel_not (hnot : ¬ (rface R).SameCycle d b) :
      (Fcount (deleteEdge R d) : ℤ) + (L : ℤ) + 1 = (Fcount R : ℤ) := by
    have htrans := orbCount_mul_swap_of_not_sameCycle (rface R) hnot
    have hLf' : pairLost φ d b = L := by
      simpa [φ, b, L] using hLf
    have hpair : pairCount φ d b + L = orbCount φ := by
      rw [← hLf']
      simpa [orbCount] using hpairφ
    have hR : orbCount (rface R) = Fcount R := rfl
    have hn : pairCount φ d b + L + 1 = Fcount R := by
      have ht : orbCount φ + 1 = orbCount (rface R) := htrans
      omega
    have hF' : Fcount (deleteEdge R d) = pairCount φ d b := hFd
    rw [hF']
    exact_mod_cast hn
  have hCbound := Ccount_delete_le_succ R d
  have hCboundz : (Ccount (deleteEdge R d) : ℤ) ≤ (Ccount R : ℤ) + 1 := by
    exact_mod_cast hCbound
  have hLle := pairLost_le_two R R.rot hab
  have hsucc_data := Ccount_delete_succ_data R d
  by_cases hs : (rface R).SameCycle d b
  · have hFs := hFrel_same hs
    by_cases hL2 : L = 2
    · have hcl := pair_closed_of_pairLost_two R d (by simpa [b, L] using hL2)
      have hCeq := pair_closed_Ccount_succ R d hcl
      have hCz : (Ccount (deleteEdge R d) : ℤ) + 1 = (Ccount R : ℤ) := by
        exact_mod_cast hCeq
      have hLz : (L : ℤ) = 2 := by exact_mod_cast hL2
      have hEk := card_div_deleteEdge R d
      unfold twiceG
      omega
    · by_cases hL1 : L = 1
      · -- C' <= C: equality would force L=0
        have hCle : Ccount (deleteEdge R d) ≤ Ccount R := by
          by_contra hgt
          have heqC : Ccount (deleteEdge R d) = Ccount R + 1 := by omega
          obtain ⟨⟨w, hw⟩, ⟨v, hv⟩, hdis⟩ := hsucc_data heqC
          have hL0 : L = 0 := by
            apply (pairLost_eq_zero_iff R.rot hab).mpr
            refine ⟨?_, ?_, ?_⟩
            · intro hfix
              have hwd : w.1 = d := (hw.eq_of_left hfix).symm
              exact w.2.1 hwd
            · intro hfix
              have hvb : v.1 = b := (hv.eq_of_left hfix).symm
              exact v.2.2 hvb
            · intro hsw
              have hdb : R.rot.SameCycle d b := by
                refine ⟨1, ?_⟩
                simp [hsw.1]
              have hwv_same : R.rot.SameCycle w.1 v.1 :=
                hw.symm.trans (hdb.trans hv)
              have hwv : Comp (deleteEdge R d) w v :=
                comp_del_of_p_sameCycle R d w v hwv_same
              exact hdis w v hw hv hwv
          omega
        have hCz : (Ccount (deleteEdge R d) : ℤ) ≤ (Ccount R : ℤ) := by
          exact_mod_cast hCle
        have hLz : (L : ℤ) = 1 := by exact_mod_cast hL1
        have hEk := card_div_deleteEdge R d
        unfold twiceG
        omega
      · have hL0 : L = 0 := by omega
        have hCz : (Ccount (deleteEdge R d) : ℤ) ≤ (Ccount R : ℤ) + 1 := hCboundz
        have hLz : (L : ℤ) = 0 := by exact_mod_cast hL0
        have hEk := card_div_deleteEdge R d
        unfold twiceG
        omega
  · have hFn := hFrel_not hs
    by_cases hL2 : L = 2
    · have hface := face_same_of_pairLost_two R d (by simpa [b, L] using hL2)
      exact absurd hface hs
    · by_cases hL1 : L = 1
      · have hswap := swap_of_pairLost_one_not_face R d
          (by simpa [b, L] using hL1) (by simpa [b] using hs)
        have hcl : (R.rot d = d ∨ R.rot d = R.rev d) ∧
            (R.rot (R.rev d) = d ∨ R.rot (R.rev d) = R.rev d) :=
          ⟨Or.inr hswap.1, Or.inl hswap.2⟩
        have hCeq := pair_closed_Ccount_succ R d hcl
        have hCz : (Ccount (deleteEdge R d) : ℤ) + 1 = (Ccount R : ℤ) := by
          exact_mod_cast hCeq
        have hLz : (L : ℤ) = 1 := by exact_mod_cast hL1
        have hEk := card_div_deleteEdge R d
        unfold twiceG
        omega
      · have hL0 : L = 0 := by omega
        have hCle : Ccount (deleteEdge R d) ≤ Ccount R := by
          by_contra hgt
          have heqC : Ccount (deleteEdge R d) = Ccount R + 1 := by omega
          obtain ⟨⟨w, hw⟩, ⟨v, hv⟩, hdis⟩ := hsucc_data heqC
          have hconn := Vd_Vb_connected_of_not_face R d (v := w) (w := v) hw hv
            (by simpa [b] using hs)
          exact absurd hconn (hdis w v hw hv)
        have hCz : (Ccount (deleteEdge R d) : ℤ) ≤ (Ccount R : ℤ) := by
          exact_mod_cast hCle
        have hLz : (L : ℤ) = 0 := by exact_mod_cast hL0
        have hEk := card_div_deleteEdge R d
        unfold twiceG
        omega

end TwoGDelete2

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical
open OMA.S_arxiv_2504_08327

section GraphBridge

variable {V : Type} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj] (rot : Equiv.Perm H.Dart)

noncomputable def rotSysOfGraph : RotSys where
  D := H.Dart
  ft := inferInstance
  de := inferInstance
  rev := reverseDarts H
  rev_inv := by
    intro d
    apply SimpleGraph.Dart.ext
    simp [reverseDarts, SimpleGraph.Dart.symm]
  rev_ne := by
    intro d h
    exact SimpleGraph.Dart.symm_ne d h
  rot := rot

lemma rot_pow_fst (hp : HasPlanarRotation H rot) (n : ℕ) (d : H.Dart) :
    ((rot ^ n) d).fst = d.fst := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hpow : (rot ^ (m + 1)) d = rot ((rot ^ m) d) := by
      rw [pow_succ']; rfl
    rw [hpow, hp.1]
    exact ih

lemma sameCycle_fst_eq (hp : HasPlanarRotation H rot) {d e : H.Dart}
    (h : rot.SameCycle d e) : e.fst = d.fst := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  exact rot_pow_fst H rot hp n d

lemma comp_of_rot_sameCycle (p : Equiv.Perm H.Dart) {d e : H.Dart}
    (h : p.SameCycle d e) : Comp (rotSysOfGraph H p) d e := by
  have h1 : Relation.EqvGen (fun a b => b = p a) d e :=
    eqvGen_of_sameCycle_perm h
  exact Relation.EqvGen.mono (fun a b hab => Or.inr hab) d e h1

lemma comp_of_same_fst (hp : HasPlanarRotation H rot) (d e : H.Dart)
    (h : d.fst = e.fst) : Comp (rotSysOfGraph H rot) d e := by
  apply comp_of_rot_sameCycle (H := H) (p := rot)
  exact hp.2.1 d e h

lemma neighbor_nonempty_of_dart (d : H.Dart) : H.neighborSet d.fst ≠ ∅ := by
  intro h
  have hmem : d.snd ∈ H.neighborSet d.fst := d.adj
  rw [h] at hmem
  exact hmem

lemma Vcount_rotSysOfGraph (hp : HasPlanarRotation H rot) :
    Vcount (rotSysOfGraph H rot) = Fintype.card {v : V // H.neighborSet v ≠ ∅} := by
  classical
  let f : Quotient (Equiv.Perm.SameCycle.setoid rot) →
      {v : V // H.neighborSet v ≠ ∅} :=
    Quotient.lift (fun d : H.Dart => ⟨d.fst, neighbor_nonempty_of_dart H d⟩)
      (fun d e hde => by
        apply Subtype.ext
        exact (sameCycle_fst_eq H rot hp hde).symm)
  have hf_inj : Function.Injective f := by
    intro a b h
    induction a using Quotient.inductionOn with
    | h d =>
      induction b using Quotient.inductionOn with
      | h e =>
        apply Quotient.sound
        apply hp.2.1 d e
        exact congrArg Subtype.val h
  have hf_surj : Function.Surjective f := by
    intro v
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr v.2
    let d : H.Dart := ⟨(v.1, w), hw⟩
    refine ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid rot) d, ?_⟩
    apply Subtype.ext
    rfl
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  unfold Vcount orbCount
  change Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid rot)) =
    Fintype.card {v : V // H.neighborSet v ≠ ∅}
  exact hcard

end GraphBridge

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical
open OMA.S_arxiv_2504_08327

section GraphBridgeC

variable {V : Type} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj] (rot : Equiv.Perm H.Dart)

noncomputable def dartAt (v : V) (hv : H.neighborSet v ≠ ∅) : H.Dart :=
  let hne := Set.nonempty_iff_ne_empty.mpr hv
  ⟨(v, Classical.choose hne), Classical.choose_spec hne⟩

lemma dartAt_fst (v : V) (hv : H.neighborSet v ≠ ∅) :
    (dartAt H v hv).fst = v := rfl

lemma comp_of_adj_darts (hp : HasPlanarRotation H rot) (d e : H.Dart)
    (hadj : H.Adj d.fst e.fst) : Comp (rotSysOfGraph H rot) d e := by
  let mid : H.Dart := ⟨(d.fst, e.fst), hadj⟩
  have h1 : Comp (rotSysOfGraph H rot) d mid :=
    comp_of_same_fst H rot hp d mid rfl
  have h2 : Comp (rotSysOfGraph H rot) mid ((rotSysOfGraph H rot).rev mid) :=
    comp_rev (rotSysOfGraph H rot) mid
  have h3 : Comp (rotSysOfGraph H rot) ((rotSysOfGraph H rot).rev mid) e := by
    apply comp_of_same_fst H rot hp
    rfl
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)

lemma comp_of_reachable_darts (hp : HasPlanarRotation H rot) (d e : H.Dart)
    (h : H.Reachable d.fst e.fst) : Comp (rotSysOfGraph H rot) d e := by
  have hrt : Relation.ReflTransGen H.Adj d.fst e.fst :=
    (SimpleGraph.reachable_iff_reflTransGen (G := H) d.fst e.fst).mp h
  have hmain : ∀ (a b : V), Relation.ReflTransGen H.Adj a b →
      ∀ d e : H.Dart, d.fst = a → e.fst = b →
        Comp (rotSysOfGraph H rot) d e := by
    intro a b hab
    induction hab with
    | refl =>
      intro d e hd he
      apply comp_of_same_fst H rot hp d e
      rw [hd, he]
    | @tail b c huw hwv ih =>
      intro d e hd he
      let mid : H.Dart := ⟨(b, c), hwv⟩
      have h1 : Comp (rotSysOfGraph H rot) d mid := ih d mid hd rfl
      have h2 : Comp (rotSysOfGraph H rot) mid e := by
        apply comp_of_adj_darts H rot hp mid e
        rw [he]
        exact hwv
      exact Relation.EqvGen.trans _ _ _ h1 h2
  exact hmain d.fst e.fst hrt d e rfl rfl

lemma eq_of_reachable_of_isolated {v w : V}
    (hv : H.neighborSet v = ∅) (h : H.Reachable v w) : w = v := by
  have hrt : Relation.ReflTransGen H.Adj v w :=
    (SimpleGraph.reachable_iff_reflTransGen (G := H) v w).mp h
  induction hrt with
  | refl => rfl
  | @tail b c huw hwv ih =>
    have hbv : b = v := ih ((SimpleGraph.reachable_iff_reflTransGen (G := H) v b).mpr huw)
    subst b
    exfalso
    have hmem : c ∈ H.neighborSet v := (SimpleGraph.mem_neighborSet H v c).mpr hwv
    rw [hv] at hmem
    exact hmem

noncomputable def compToSumV (v : V) :
    Quotient (compSetoid (rotSysOfGraph H rot)) ⊕
      {v : V // H.neighborSet v = ∅} :=
  if hv : H.neighborSet v = ∅ then Sum.inr ⟨v, hv⟩
  else Sum.inl (Quotient.mk (compSetoid (rotSysOfGraph H rot)) (dartAt H v hv))

lemma compToSumV_reachable (hp : HasPlanarRotation H rot) {u v : V}
    (h : H.Reachable u v) :
    compToSumV H rot u = compToSumV H rot v := by
  by_cases hu : H.neighborSet u = ∅
  · have hvu : v = u := eq_of_reachable_of_isolated H hu h
    subst v
    simp [compToSumV, hu]
  · have hv : ¬ H.neighborSet v = ∅ := by
      intro hve
      have huv : u = v := eq_of_reachable_of_isolated H hve h.symm
      subst u
      exact hu hve
    simp only [compToSumV, hu, hv, dif_neg, dif_pos]
    apply congrArg Sum.inl
    apply Quotient.sound
    have hreach : H.Reachable (dartAt H u hu).fst (dartAt H v hv).fst := by
      change H.Reachable u v
      exact h
    exact comp_of_reachable_darts H rot hp (dartAt H u hu) (dartAt H v hv) hreach

noncomputable def compToSum (hp : HasPlanarRotation H rot) :
    H.ConnectedComponent →
      Quotient (compSetoid (rotSysOfGraph H rot)) ⊕
        {v : V // H.neighborSet v = ∅} :=
  SimpleGraph.ConnectedComponent.lift (compToSumV H rot)
    (fun v w p _ => compToSumV_reachable H rot hp p.reachable)

lemma compToSum_mk (v : V) :
    compToSum H rot hp (H.connectedComponentMk v) = compToSumV H rot v := rfl

noncomputable def dartCompToGraph (d : H.Dart) : H.ConnectedComponent :=
  H.connectedComponentMk d.fst

lemma dartCompToGraph_eq_of_comp (hp : HasPlanarRotation H rot) {d e : H.Dart}
    (h : Comp (rotSysOfGraph H rot) d e) :
    dartCompToGraph H d = dartCompToGraph H e := by
  induction h with
  | rel a b hab =>
    rcases hab with hrev | hrot
    · have hb : b.fst = a.snd := congrArg (fun d : H.Dart => d.fst) hrev
      change H.connectedComponentMk a.fst = H.connectedComponentMk b.fst
      rw [hb]
      exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable a.adj)
    · have hb : b.fst = a.fst := by
        rw [hrot]
        exact hp.1 a
      change H.connectedComponentMk a.fst = H.connectedComponentMk b.fst
      rw [hb]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ihab ihbc => exact ihab.trans ihbc

noncomputable def sumToComp (hp : HasPlanarRotation H rot) :
    Quotient (compSetoid (rotSysOfGraph H rot)) ⊕
      {v : V // H.neighborSet v = ∅} → H.ConnectedComponent :=
  Sum.elim
    (Quotient.lift (dartCompToGraph H)
      (fun d e hde => dartCompToGraph_eq_of_comp H rot hp hde))
    (fun w => H.connectedComponentMk w.1)

lemma compToSum_sumToComp (hp : HasPlanarRotation H rot)
    (s : Quotient (compSetoid (rotSysOfGraph H rot)) ⊕
      {v : V // H.neighborSet v = ∅}) :
    compToSum H rot hp (sumToComp H rot hp s) = s := by
  rcases s with q | w
  · induction q using Quotient.inductionOn with
    | h d =>
      change compToSum H rot hp (H.connectedComponentMk d.fst) =
        Sum.inl (Quotient.mk (compSetoid (rotSysOfGraph H rot)) d)
      rw [compToSum_mk]
      have hnon : H.neighborSet d.fst ≠ ∅ := neighbor_nonempty_of_dart H d
      simp only [compToSumV]
      rw [dif_neg hnon]
      apply congrArg Sum.inl
      apply Quotient.sound
      apply comp_of_same_fst H rot hp (dartAt H d.fst hnon) d
      exact dartAt_fst H d.fst hnon
  · rcases w with ⟨v, hv⟩
    change compToSum H rot hp (H.connectedComponentMk v) = Sum.inr ⟨v, hv⟩
    rw [compToSum_mk]
    simp [compToSumV, hv]

lemma sumToComp_compToSum (hp : HasPlanarRotation H rot)
    (C : H.ConnectedComponent) :
    sumToComp H rot hp (compToSum H rot hp C) = C := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    rw [compToSum_mk]
    by_cases hv : H.neighborSet v = ∅
    · simp [compToSumV, hv, sumToComp]
    · simp only [compToSumV]
      rw [dif_neg hv]
      change H.connectedComponentMk (dartAt H v hv).fst = H.connectedComponentMk v
      rw [dartAt_fst]

end GraphBridgeC

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical
open OMA.S_arxiv_2504_08327

section GraphBridgeFinal

variable {V : Type} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj] (rot : Equiv.Perm H.Dart)

lemma card_connectedComponent_eq (hp : HasPlanarRotation H rot) :
    Nat.card H.ConnectedComponent =
      Ccount (rotSysOfGraph H rot) +
        Fintype.card {v : V // H.neighborSet v = ∅} := by
  classical
  haveI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let iso := {v : V // H.neighborSet v = ∅}
  let e : H.ConnectedComponent ≃
      Quotient (compSetoid (rotSysOfGraph H rot)) ⊕ iso :=
    { toFun := compToSum H rot hp
      invFun := sumToComp H rot hp
      left_inv := sumToComp_compToSum H rot hp
      right_inv := compToSum_sumToComp H rot hp }
  have hcard := Fintype.card_congr e
  have hsum : Fintype.card
        (Quotient (compSetoid (rotSysOfGraph H rot)) ⊕ iso) =
      Ccount (rotSysOfGraph H rot) + Fintype.card iso := by
    simp [Ccount, Fintype.card_sum]
  rw [hsum] at hcard
  rw [Nat.card_eq_fintype_card]
  exact hcard

lemma card_V_split :
    Fintype.card {v : V // H.neighborSet v ≠ ∅} +
      Fintype.card {v : V // H.neighborSet v = ∅} = Fintype.card V := by
  classical
  have h := Fintype.card_subtype_compl (fun v : V => H.neighborSet v = ∅)
  have hle : Fintype.card {v : V // H.neighborSet v = ∅} ≤ Fintype.card V :=
    Fintype.card_le_of_injective (fun x : {v : V // H.neighborSet v = ∅} => x.1)
      Subtype.val_injective
  have hsame : Fintype.card {v : V // H.neighborSet v ≠ ∅} =
      Fintype.card {v : V // ¬ H.neighborSet v = ∅} := rfl
  omega

lemma card_dart_eq_two_card_edges :
    Fintype.card H.Dart = 2 * Fintype.card H.edgeSet := by
  have h := SimpleGraph.dart_card_eq_twice_card_edges H
  have he := SimpleGraph.edgeFinset_card (G := H)
  rw [he] at h
  exact h

lemma twiceG_rotSysOfGraph (hp : HasPlanarRotation H rot) :
    twiceG (rotSysOfGraph H rot) = 0 := by
  classical
  let R := rotSysOfGraph H rot
  let iso := {v : V // H.neighborSet v = ∅}
  haveI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hform := hp.2.2
  simp only [Nat.card_eq_fintype_card] at hform
  have hF_card : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid ((reverseDarts H).trans rot))) =
      Fcount R := rfl
  rw [hF_card] at hform
  have hV_eq := Vcount_rotSysOfGraph H rot hp
  have hVsplit := card_V_split H
  have hCeq := card_connectedComponent_eq H rot hp
  have hCeqF : Fintype.card H.ConnectedComponent =
      Ccount R + Fintype.card iso := by
    have hcc := hCeq
    rw [Nat.card_eq_fintype_card] at hcc
    exact hcc
  have hDart := card_dart_eq_two_card_edges H
  have hE : ((Fintype.card H.Dart / 2 : ℕ) : ℤ) = (Fintype.card H.edgeSet : ℤ) := by
    have hdiv : Fintype.card H.Dart / 2 = Fintype.card H.edgeSet := by
      rw [hDart]
      exact Nat.mul_div_right (Fintype.card H.edgeSet) (Nat.succ_pos 1)
    exact_mod_cast hdiv
  dsimp only [R, iso] at *
  have hformZ : (Fintype.card V : ℤ) +
      (Fcount (rotSysOfGraph H rot) : ℤ) +
      (Fintype.card {v : V // H.neighborSet v = ∅} : ℤ) =
      (Fintype.card H.edgeSet : ℤ) + 2 * (Fintype.card H.ConnectedComponent : ℤ) := by
    exact_mod_cast hform
  have hVZ : (Vcount (rotSysOfGraph H rot) : ℤ) +
      (Fintype.card {v : V // H.neighborSet v = ∅} : ℤ) = (Fintype.card V : ℤ) := by
    have h1 : (Fintype.card {v : V // H.neighborSet v ≠ ∅} : ℤ) +
        (Fintype.card {v : V // H.neighborSet v = ∅} : ℤ) = (Fintype.card V : ℤ) := by
      exact_mod_cast hVsplit
    rw [← hV_eq] at h1
    exact h1
  have hCZ : (Fintype.card H.ConnectedComponent : ℤ) =
      (Ccount (rotSysOfGraph H rot) : ℤ) +
        (Fintype.card {v : V // H.neighborSet v = ∅} : ℤ) := by
    exact_mod_cast hCeqF
  unfold twiceG
  change ((Fintype.card H.Dart / 2 : ℕ) : ℤ) +
    2 * (Ccount (rotSysOfGraph H rot) : ℤ) -
    (Vcount (rotSysOfGraph H rot) : ℤ) -
    (Fcount (rotSysOfGraph H rot) : ℤ) = 0
  rw [hE]
  omega

end GraphBridgeFinal

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section RestrictComp

variable {α : Type} [Fintype α] [DecidableEq α]

lemma firstHit_frPerm_aux (p : Equiv.Perm α) {T1 T2 : Set α} (hsub : T2 ⊆ T1) :
    ∀ (n : ℕ) (z : {x : α // x ∈ T1}) (hn1 : 1 ≤ n)
      (hmem : (p ^ n) z.1 ∈ T2)
      (hmin : ∀ i : ℕ, 1 ≤ i → i < n → (p ^ i) z.1 ∉ T2),
      ∃ j : ℕ, 1 ≤ j ∧
        ((frPerm p T1) ^ j) z = (⟨(p ^ n) z.1, hsub hmem⟩ : {x : α // x ∈ T1}) ∧
        (∀ i : ℕ, 1 ≤ i → i < j → (((frPerm p T1) ^ i) z).1 ∉ T2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hn1 hmem hmin
    let q := frPerm p T1
    have hzT1 : z.1 ∈ T1 := z.2
    let k := retTime p T1 z.1 hzT1
    have hk1 : 1 ≤ k := retTime_pos p T1 z.1 hzT1
    have hkT1 : (p ^ k) z.1 ∈ T1 := retTime_mem p T1 z.1 hzT1
    have hkle : k ≤ n := by
      by_contra hle
      have hlt : n < k := by omega
      exact retTime_min p T1 z.1 hzT1 hn1 hlt (hsub hmem)
    have hqz : q z = (⟨(p ^ k) z.1, hkT1⟩ : {x : α // x ∈ T1}) := by
      apply Subtype.ext
      exact frPerm_apply_val p T1 z.1 hzT1
    by_cases hkeq : k = n
    · refine ⟨1, le_rfl, ?_, ?_⟩
      · have hqval : (q ^ 1) z = q z := by simp
        rw [hqval, hqz]
        apply Subtype.ext
        change (p ^ k) z.1 = (p ^ n) z.1
        rw [hkeq]
      · intro i hi1 hi2
        omega
    · have hklt : k < n := by omega
      have hpk_notT2 : (p ^ k) z.1 ∉ T2 := by
        intro hmemk
        exact hmin k hk1 hklt hmemk
      let z1 : {x : α // x ∈ T1} := ⟨(p ^ k) z.1, hkT1⟩
      have hz1_eq : q z = z1 := by
        apply Subtype.ext; exact frPerm_apply_val p T1 z.1 hzT1
      have hz1_notT2 : z1.1 ∉ T2 := hpk_notT2
      have hrem_mem : (p ^ (n - k)) z1.1 ∈ T2 := by
        have hpow : (p ^ (n - k)) z1.1 = (p ^ n) z.1 := by
          dsimp [z1]
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkle]
        rw [hpow]; exact hmem
      have hrem_min : ∀ i : ℕ, 1 ≤ i → i < n - k → (p ^ i) z1.1 ∉ T2 := by
        intro i hi1 hi2
        dsimp [z1]
        have hpow : (p ^ i) ((p ^ k) z.1) = (p ^ (i + k)) z.1 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add]
        rw [hpow]
        apply hmin (i + k) (by omega) (by omega)
      have hpos : 1 ≤ n - k := by omega
      have hltn : n - k < n := by omega
      obtain ⟨j', hj'1, hj'eq, hj'min⟩ :=
        ih (n - k) hltn z1 hpos hrem_mem hrem_min
      refine ⟨j' + 1, by omega, ?_, ?_⟩
      · have hqpow : (q ^ (j' + 1)) z = (q ^ j') (q z) := by
          rw [pow_succ]
          rfl
        rw [hqpow, hz1_eq, hj'eq]
        apply Subtype.ext
        dsimp [z1]
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkle]
      · intro i hi1 hi2
        rcases eq_or_lt_of_le hi1 with hi1eq | hi1lt
        · have hi_eq : i = 1 := hi1eq.symm
          subst i
          have hqval : (q ^ 1) z = q z := by simp
          rw [hqval, hz1_eq]
          exact hz1_notT2
        · have hi1' : 1 ≤ i - 1 := by omega
          have hi2' : i - 1 < j' := by omega
          have hpow : (q ^ i) z = (q ^ (i - 1)) (q z) := by
            have hieq : i = (i - 1) + 1 := by omega
            rw [hieq, pow_succ]
            rfl
          rw [hpow, hz1_eq]
          exact hj'min (i - 1) hi1' hi2'

lemma frPerm_comp_restrict_apply (p : Equiv.Perm α) {T1 T2 : Set α} (hsub : T2 ⊆ T1)
    (x : {x : α // x ∈ T2}) :
    let q := frPerm p T1
    let U : Set {x : α // x ∈ T1} := {y | y.1 ∈ T2}
    let x1 : {y : {x : α // x ∈ T1} // y.1 ∈ T2} :=
      ⟨⟨x.1, hsub x.2⟩, x.2⟩
    let y := frPerm p T2 x
    (((frPerm q U x1 : {y : {x : α // x ∈ T1} // y.1 ∈ T2}) :
        {z : α // z ∈ T1}).1) = y.1 := by
  intro q U x1 y
  let n := retTime p T2 x.1 x.2
  have hn1 : 1 ≤ n := retTime_pos p T2 x.1 x.2
  have hmem : (p ^ n) x.1 ∈ T2 := retTime_mem p T2 x.1 x.2
  have hmin : ∀ i : ℕ, 1 ≤ i → i < n → (p ^ i) x.1 ∉ T2 :=
    fun i hi1 hi2 => retTime_min p T2 x.1 x.2 hi1 hi2
  have hz : (⟨x.1, hsub x.2⟩ : {z : α // z ∈ T1}) = x1.1 := rfl
  obtain ⟨j, hj1, hj_eq, hj_min⟩ :=
    firstHit_frPerm_aux p hsub n ⟨x.1, hsub x.2⟩ hn1 hmem hmin
  have hyval : y.1 = (p ^ n) x.1 := by
    exact frPerm_apply_val p T2 x.1 x.2
  -- x1 as element of U
  have hx1_eq : (⟨⟨x.1, hsub x.2⟩, x.2⟩ : {y : {z : α // z ∈ T1} // y.1 ∈ T2}) = x1 := rfl
  -- We know q^j x1.1 = p^n x1.1 ∈ T2; and minimal j
  have hqj_val : ((q ^ j) x1.1).1 = (p ^ n) x.1 := by
    have := congrArg Subtype.val (hj_eq)
    -- hj_eq : q^j ⟨x.1,hsub⟩ = ...
    -- x1.1 equals ⟨x.1,hsub⟩
    dsimp [x1]
    simpa [hz] using this
  have hqj_mem : ((q ^ j) x1.1).1 ∈ T2 := by
    rw [hqj_val]; exact hmem
  -- show retTime q U x1 = j
  let l := retTime q U x1.1 x1.2
  have hl1 : 1 ≤ l := retTime_pos q U x1.1 x1.2
  have hmeml : ((q ^ l) x1.1).1 ∈ T2 := retTime_mem q U x1.1 x1.2
  have hjl : l ≤ j := by
    by_contra hlt
    have hlt' : j < l := by omega
    exact retTime_min q U x1.1 x1.2 hj1 hlt' hqj_mem
  have hlj : j ≤ l := by
    by_contra hlt
    have hlt' : l < j := by omega
    have hnot : (((q ^ l) (⟨x.1, hsub x.2⟩ : {z : α // z ∈ T1})).1) ∉ T2 :=
      hj_min l hl1 hlt'
    exact hnot (by simpa [x1] using hmeml)
  have hlj_eq : l = j := le_antisymm hjl hlj
  have hfrval : (((frPerm q U x1 : _) : {z : α // z ∈ T1}).1) =
      (((q ^ l) x1.1 : {z : α // z ∈ T1}).1) := by
    have h1 := frPerm_apply_val q U x1.1 x1.2
    have := congrArg Subtype.val h1
    simpa using this
  rw [hfrval, hlj_eq, hqj_val, hyval]

end RestrictComp

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section RotIsoSec

structure RotIso (R S : RotSys) where
  toEquiv : R.D ≃ S.D
  map_rev : ∀ d : R.D, toEquiv (R.rev d) = S.rev (toEquiv d)
  map_rot : ∀ d : R.D, toEquiv (R.rot d) = S.rot (toEquiv d)

lemma pow_map {α β : Type} (e : α ≃ β) (p : Equiv.Perm α) (q : Equiv.Perm β)
    (h : ∀ x, e (p x) = q (e x)) : ∀ (n : ℕ) (x : α), e ((p ^ n) x) = (q ^ n) (e x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    have hp : (p ^ (m + 1)) x = p ((p ^ m) x) := by rw [pow_succ']; rfl
    have hq : (q ^ (m + 1)) (e x) = q ((q ^ m) (e x)) := by rw [pow_succ']; rfl
    rw [hp, h, ih, hq]

lemma sameCycle_map_iff {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : Equiv.Perm α) (q : Equiv.Perm β)
    (h : ∀ x, e (p x) = q (e x)) (x y : α) :
    p.SameCycle x y ↔ q.SameCycle (e x) (e y) := by
  constructor
  · intro hsc
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    have := pow_map e p q h n x
    rw [hn] at this
    exact this.symm
  · intro hsc
    let hs : ∀ z, e.symm (q z) = p (e.symm z) := by
      intro z
      apply e.injective
      rw [e.apply_symm_apply, h (e.symm z), e.apply_symm_apply]
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast]
    have hm := pow_map e.symm q p hs n (e x)
    rw [hn] at hm
    simpa [Equiv.symm_apply_apply] using hm.symm

noncomputable def permQuotEquiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : Equiv.Perm α) (q : Equiv.Perm β)
    (h : ∀ x, e (p x) = q (e x)) :
    Quotient (Equiv.Perm.SameCycle.setoid p) ≃
      Quotient (Equiv.Perm.SameCycle.setoid q) where
  toFun := Quotient.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid q) (e x))
    (fun x y hxy => Quotient.sound ((sameCycle_map_iff e p q h x y).mp hxy))
  invFun := Quotient.lift
    (fun y => Quotient.mk (Equiv.Perm.SameCycle.setoid p) (e.symm y))
    (fun x y hxy => by
      apply Quotient.sound
      have hs : ∀ z, e.symm (q z) = p (e.symm z) := by
        intro z
        apply e.injective
        rw [e.apply_symm_apply, h (e.symm z), e.apply_symm_apply]
      exact (sameCycle_map_iff e.symm q p hs x y).mp hxy)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h a => simp
  right_inv x := by
    induction x using Quotient.inductionOn with
    | h a => simp

lemma sameComp_map_iff {α β : Type} (e : α ≃ β) (r : α → α → Prop) (s : β → β → Prop)
    (h : ∀ a b, r a b → s (e a) (e b))
    (hs : ∀ a b, s a b → r (e.symm a) (e.symm b))
    (x y : α) :
    Relation.EqvGen r x y ↔ Relation.EqvGen s (e x) (e y) := by
  constructor
  · intro hxy
    induction hxy with
    | rel a b hab => exact Relation.EqvGen.rel (e a) (e b) (h a b hab)
    | refl a => exact Relation.EqvGen.refl (e a)
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ihab ihbc => exact Relation.EqvGen.trans _ _ _ ihab ihbc
  · intro hxy
    have hback : ∀ a b, Relation.EqvGen s a b →
        Relation.EqvGen r (e.symm a) (e.symm b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact Relation.EqvGen.rel (e.symm a) (e.symm b) (hs a b hab)
      | refl a => exact Relation.EqvGen.refl (e.symm a)
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ihab ihbc => exact Relation.EqvGen.trans _ _ _ ihab ihbc
    have := hback (e x) (e y) hxy
    simpa using this

noncomputable def compQuotEquiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (r : α → α → Prop) (s : β → β → Prop)
    (h : ∀ a b, r a b → s (e a) (e b))
    (hs : ∀ a b, s a b → r (e.symm a) (e.symm b)) :
    Quotient ⟨Relation.EqvGen r, Relation.EqvGen.is_equivalence _⟩ ≃
      Quotient ⟨Relation.EqvGen s, Relation.EqvGen.is_equivalence _⟩ where
  toFun := Quotient.lift (fun a => Quotient.mk _ (e a))
    (fun a b hab => Quotient.sound ((sameComp_map_iff e r s h hs a b).mp hab))
  invFun := Quotient.lift (fun b => Quotient.mk _ (e.symm b))
    (fun a b hab => Quotient.sound (by
      have hb : ∀ x y, Relation.EqvGen s x y →
          Relation.EqvGen r (e.symm x) (e.symm y) := by
        intro x y hxy
        induction hxy with
        | rel u v huv => exact Relation.EqvGen.rel (e.symm u) (e.symm v) (hs u v huv)
        | refl u => exact Relation.EqvGen.refl (e.symm u)
        | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans u v w _ _ iuv ivw => exact Relation.EqvGen.trans _ _ _ iuv ivw
      exact hb a b hab))
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h a => simp
  right_inv x := by
    induction x using Quotient.inductionOn with
    | h a => simp

lemma twiceG_eq_of_iso {R S : RotSys} (iso : RotIso R S) :
    twiceG R = twiceG S := by
  classical
  let e := iso.toEquiv
  have hV : Vcount R = Vcount S := by
    unfold Vcount orbCount
    have heq := Fintype.card_congr
      (permQuotEquiv e R.rot S.rot iso.map_rot)
    exact heq
  have hF : Fcount R = Fcount S := by
    have hface : ∀ d : R.D, e ((rface R) d) = (rface S) (e d) := by
      intro d
      simp only [rface, Equiv.trans_apply]
      have h1 := iso.map_rot (R.rev d)
      have h2 := iso.map_rev d
      change e (R.rot (R.rev d)) = S.rot (S.rev (e d))
      rw [show e (R.rot (R.rev d)) = S.rot (e (R.rev d)) from h1,
        show e (R.rev d) = S.rev (e d) from h2]
    unfold Fcount orbCount
    exact Fintype.card_congr (permQuotEquiv e (rface R) (rface S) hface)
  have hC : Ccount R = Ccount S := by
    unfold Ccount
    have hrel : ∀ a b : R.D, RRel R a b → RRel S (e a) (e b) := by
      intro a b hab
      rcases hab with hrev | hrot
      · left; rw [← iso.map_rev]; exact congrArg e hrev
      · right; rw [← iso.map_rot]; exact congrArg e hrot
    have hrelback : ∀ a b : S.D, RRel S a b →
        RRel R (e.symm a) (e.symm b) := by
      intro a b hab
      rcases hab with hrev | hrot
      · left
        have hmap : e (R.rev (e.symm a)) = S.rev a := by
          simpa [e] using iso.map_rev (e.symm a)
        rw [← hrev] at hmap
        have := congrArg e.symm hmap
        simpa using this.symm
      · right
        have hmap : e (R.rot (e.symm a)) = S.rot a := by
          simpa [e] using iso.map_rot (e.symm a)
        rw [← hrot] at hmap
        have := congrArg e.symm hmap
        simpa using this.symm
    have heq := Fintype.card_congr (compQuotEquiv e (RRel R) (RRel S) hrel hrelback)
    exact heq
  have hD : Fintype.card R.D = Fintype.card S.D := Fintype.card_congr e
  unfold twiceG
  rw [hV, hF, hC, hD]

end RotIsoSec

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section ResSec

variable {α : Type} [Fintype α] [DecidableEq α]

lemma frPerm_apply_eq_of_set_iff (p : Equiv.Perm α) {U U' : Set α}
    (hU : ∀ z, z ∈ U ↔ z ∈ U')
    (x : {z : α // z ∈ U}) (x' : {z : α // z ∈ U'}) (hx : x.1 = x'.1) :
    ((frPerm p U x : {z : α // z ∈ U}) : α) =
      ((frPerm p U' x' : {z : α // z ∈ U'}) : α) := by
  let k := retTime p U x.1 x.2
  let k' := retTime p U' x'.1 x'.2
  have hk1 : 1 ≤ k := retTime_pos p U x.1 x.2
  have hk'1 : 1 ≤ k' := retTime_pos p U' x'.1 x'.2
  have hkmem : (p ^ k) x.1 ∈ U := retTime_mem p U x.1 x.2
  have hkmem' : (p ^ k) x'.1 ∈ U' := by
    have : (p ^ k) x.1 ∈ U' := (hU _).mp hkmem
    rwa [hx] at this
  have hk'kem : (p ^ k') x.1 ∈ U := by
    have h' : (p ^ k') x'.1 ∈ U' := retTime_mem p U' x'.1 x'.2
    have h'' : (p ^ k') x.1 ∈ U' := by rwa [hx]
    exact (hU _).mpr h''
  have hkk' : k ≤ k' := by
    by_contra hlt
    have hlt' : k' < k := by omega
    exact retTime_min p U x.1 x.2 hk'1 hlt' hk'kem
  have hk'k : k' ≤ k := by
    by_contra hlt
    have hlt' : k < k' := by omega
    apply retTime_min p U' x'.1 x'.2 hk1 hlt'
    have : (p ^ k) x.1 ∈ U' := (hU _).mp hkmem
    rwa [hx] at this
  have hkeq : k = k' := le_antisymm hkk' hk'k
  have hkeq' : retTime p U x.1 x.2 = retTime p U' x'.1 x'.2 := by
    simpa [k, k'] using hkeq
  rw [frPerm_apply_val p U x.1 x.2, frPerm_apply_val p U' x'.1 x'.2]
  rw [hkeq', hx]

end ResSec

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section ResDef

variable (R : RotSys) (T : Set R.D)

noncomputable def Res (hT : ∀ x : R.D, x ∈ T → R.rev x ∈ T) : RotSys where
  D := {x : R.D // x ∈ T}
  ft := Subtype.fintype _
  de := inferInstance
  rev := {
    toFun := fun x => ⟨R.rev x.1, hT x.1 x.2⟩
    invFun := fun x => ⟨R.rev x.1, hT x.1 x.2⟩
    left_inv := by intro x; apply Subtype.ext; exact R.rev_inv x.1
    right_inv := by intro x; apply Subtype.ext; exact R.rev_inv x.1 }
  rev_inv := by
    intro x
    apply Subtype.ext
    exact R.rev_inv x.1
  rev_ne := by
    intro x h
    have hv : R.rev x.1 = x.1 := congrArg Subtype.val h
    exact R.rev_ne x.1 hv
  rot := frPerm R.rot T

lemma Res_rot (hT : ∀ x : R.D, x ∈ T → R.rev x ∈ T) :
    (Res R T hT).rot = frPerm R.rot T := rfl

noncomputable def res_univ_iso (hT : ∀ x : R.D, x ∈ Set.univ → R.rev x ∈ Set.univ) :
    RotIso (Res R Set.univ hT) R := by
  classical
  let e : {x : R.D // x ∈ (Set.univ : Set R.D)} ≃ R.D :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; rfl }
  refine ⟨e, ?_, ?_⟩
  · intro d
    rfl
  · intro d
    have hmem : R.rot d.1 ∈ (Set.univ : Set R.D) := trivial
    have h1 := frPerm_apply_of_apply_mem (R := R) (p := R.rot) (T := Set.univ)
      d.2 hmem
    change ((frPerm R.rot Set.univ (⟨d.1, d.2⟩ : {x : R.D // x ∈ Set.univ}) :
      {x : R.D // x ∈ Set.univ}) : R.D) = R.rot d.1
    exact h1

end ResDef

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section ResDelete

variable (R : RotSys) (T : Set R.D) (d : R.D)

def extT : Set R.D := {x : R.D | x = d ∨ x = R.rev d ∨ x ∈ T}

lemma extT_rev_closed (hT : ∀ x : R.D, x ∈ T → R.rev x ∈ T) :
    ∀ x : R.D, x ∈ extT R T d → R.rev x ∈ extT R T d := by
  intro x hx
  rcases hx with hxd | hxb | hxT
  · rw [hxd]
    exact Or.inr (Or.inl rfl)
  · rw [hxb]
    exact Or.inl (R.rev_inv d)
  · exact Or.inr (Or.inr (hT x hxT))

noncomputable def res_delete_iso (hT : ∀ x : R.D, x ∈ T → R.rev x ∈ T)
    (hd : d ∉ T) :
    let hT1 := extT_rev_closed R T d hT
    RotIso (Res R T hT)
      (deleteEdge (Res R (extT R T d) hT1) ⟨d, Or.inl rfl⟩) := by
  classical
  let T1 := extT R T d
  have hT1 := extT_rev_closed R T d hT
  let R1 := Res R T1 hT1
  let d1 : R1.D := ⟨d, Or.inl rfl⟩
  let Rd := deleteEdge R1 d1
  let eFun : (Res R T hT).D → Rd.D := fun x =>
    let y : R1.D := ⟨x.1, Or.inr (Or.inr x.2)⟩
    ⟨y, by
      rcases x with ⟨xval, hxT⟩
      constructor
      · intro h
        have hv : xval = d := congrArg Subtype.val h
        exact hd (by rw [hv] at hxT; exact hxT)
      · intro h
        have hv : xval = R.rev d := congrArg Subtype.val h
        have hrev : R.rev xval ∈ T := hT xval hxT
        exact hd (by rw [hv, R.rev_inv] at hrev; exact hrev)⟩
  let eInv : Rd.D → (Res R T hT).D := fun z =>
    let w : R1.D := z.1
    ⟨w.1, by
      have hcases : w.1 = d ∨ w.1 = R.rev d ∨ w.1 ∈ T := w.2
      rcases hcases with h | h | h
      · exfalso
        exact z.2.1 (Subtype.ext h)
      · exfalso
        apply z.2.2
        apply Subtype.ext
        exact h
      · exact h⟩
  let e : (Res R T hT).D ≃ Rd.D :=
    { toFun := eFun
      invFun := eInv
      left_inv := by
        intro x
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        rfl }
  refine ⟨e, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    -- goal values in R.D
    let x2 : {z : {w : R.D // w ∈ T1} // z.1 ∈ T} :=
      ⟨⟨x.1, Or.inr (Or.inr x.2)⟩, x.2⟩
    have hUiff : ∀ z : R1.D, z ∈ delT R1 d1 ↔ z.1 ∈ T := by
      intro z
      constructor
      · intro hz
        rcases hz with ⟨hz1, hz2⟩
        rcases z.2 with h | h | h
        · exfalso; apply hz1; apply Subtype.ext; exact h
        · exfalso; apply hz2; apply Subtype.ext; exact h
        · exact h
      · intro hzT
        constructor
        · intro h
          have hv : z.1 = d := congrArg Subtype.val h
          exact hd (by rw [← hv]; exact hzT)
        · intro h
          have hv : z.1 = R.rev d := congrArg Subtype.val h
          have hrev : R.rev z.1 ∈ T := hT z.1 hzT
          rw [hv, R.rev_inv] at hrev
          exact hd hrev
    have hsets := frPerm_apply_eq_of_set_iff (frPerm R.rot T1) hUiff
      (eFun x) x2 (by rfl)
    have hcomp := frPerm_comp_restrict_apply R.rot
      (T1 := T1) (T2 := T) (fun z hz => Or.inr (Or.inr hz)) x
    have h1 := congrArg Subtype.val hsets
    have h2 : (((frPerm (frPerm R.rot T1)
          {y : {z : R.D // z ∈ T1} | y.1 ∈ T} x2).1).1) =
        (frPerm R.rot T x).1 := by
      have hx2eq : (⟨⟨x.1, Or.inr (Or.inr x.2)⟩, x.2⟩ :
          {y : {z : R.D // z ∈ T1} // y.1 ∈ T}) = x2 := by
        apply Subtype.ext; apply Subtype.ext; rfl
      rw [hx2eq] at hcomp
      exact hcomp
    change ((frPerm R.rot T x : {z : R.D // z ∈ T}) : R.D) =
      (((frPerm (frPerm R.rot T1) (delT R1 d1) (eFun x)).1).1)
    exact (h1.trans h2).symm

end ResDelete

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section ResInd

variable (R : RotSys) (T : Set R.D)

lemma extT_card_add_two (hT : ∀ x : R.D, x ∈ T → R.rev x ∈ T) (d : R.D) (hd : d ∉ T) :
    Fintype.card {x : R.D // x ∉ extT R T d} + 2 =
      Fintype.card {x : R.D // x ∉ T} := by
  classical
  let T1 := extT R T d
  let f : {x : R.D // x ∈ T1} → {x : R.D // x ∈ T} ⊕ Bool := fun x =>
    if hx : x.1 ∈ T then Sum.inl ⟨x.1, hx⟩
    else if h : x.1 = d then Sum.inr true else Sum.inr false
  let g : {x : R.D // x ∈ T} ⊕ Bool → {x : R.D // x ∈ T1} := fun s =>
    match s with
    | Sum.inl y => ⟨y.1, Or.inr (Or.inr y.2)⟩
    | Sum.inr b => if b then ⟨d, Or.inl rfl⟩ else ⟨R.rev d, Or.inr (Or.inl rfl)⟩
  have hgd : R.rev d ∉ T := by
    intro hrev
    have h := hT (R.rev d) hrev
    rw [R.rev_inv] at h
    exact hd h
  have hleft : ∀ s, f (g s) = s := by
    intro s
    rcases s with y | b
    · dsimp [g, f]
      rw [dif_pos y.2]
    · cases b
      · change f (⟨R.rev d, Or.inr (Or.inl rfl)⟩ : {x : R.D // x ∈ T1}) = Sum.inr false
        dsimp [f]
        rw [dif_neg hgd]
        rw [if_neg (R.rev_ne d)]
      · change f (⟨d, Or.inl rfl⟩ : {x : R.D // x ∈ T1}) = Sum.inr true
        dsimp [f]
        rw [dif_neg hd]
        rw [if_pos rfl]
  have hright : ∀ x, g (f x) = x := by
    intro x
    by_cases hx : x.1 ∈ T
    · have hfx : f x = Sum.inl ⟨x.1, hx⟩ := by dsimp [f]; rw [dif_pos hx]
      rw [hfx]
    · by_cases h : x.1 = d
      · have hfx : f x = Sum.inr true := by
          dsimp [f]; rw [dif_neg hx, if_pos h]
        rw [hfx]
        dsimp [g]
        apply Subtype.ext
        exact h.symm
      · have hxd : x.1 = R.rev d := by
          rcases x.2 with h1 | h1 | h1
          · exact absurd h1 h
          · exact h1
          · exact absurd h1 hx
        have hfx : f x = Sum.inr false := by
          dsimp [f]; rw [dif_neg hx, if_neg h]
        rw [hfx]
        dsimp [g]
        apply Subtype.ext
        exact hxd.symm
  let e : {x : R.D // x ∈ T1} ≃ {x : R.D // x ∈ T} ⊕ Bool :=
    { toFun := f, invFun := g, left_inv := hright, right_inv := hleft }
  have hcard := Fintype.card_congr e
  have hsum : Fintype.card ({x : R.D // x ∈ T} ⊕ Bool) =
      Fintype.card {x : R.D // x ∈ T} + 2 := by
    simp [Fintype.card_sum, Fintype.card_bool]
  have hT1card : Fintype.card {x : R.D // x ∈ T1} =
      Fintype.card {x : R.D // x ∈ T} + 2 := by
    rw [hcard]; exact hsum
  have hcompT := Fintype.card_subtype_compl (fun x : R.D => x ∈ T)
  have hcompT1 := Fintype.card_subtype_compl (fun x : R.D => x ∈ T1)
  have hleT : Fintype.card {x : R.D // x ∈ T} ≤ Fintype.card R.D :=
    Fintype.card_le_of_injective (fun x : {x : R.D // x ∈ T} => x.1) Subtype.val_injective
  have hleT1 : Fintype.card {x : R.D // x ∈ T1} ≤ Fintype.card R.D :=
    Fintype.card_le_of_injective (fun x : {x : R.D // x ∈ T1} => x.1) Subtype.val_injective
  have hgoal : Fintype.card {x : R.D // x ∉ T1} + 2 = Fintype.card {x : R.D // x ∉ T} := by
    omega
  simpa [T1] using hgoal

noncomputable def res_zero_iso (hT : ∀ x : R.D, x ∈ T → R.rev x ∈ T)
    (hempty : ∀ x : R.D, x ∈ T) : RotIso (Res R T hT) R := by
  classical
  let e : (Res R T hT).D ≃ R.D :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hempty x⟩
      left_inv := by intro x; apply Subtype.ext; rfl
      right_inv := by intro x; rfl }
  refine ⟨e, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    have hpx : R.rot x.1 ∈ T := hempty _
    have h1 := frPerm_apply_of_apply_mem (R := R) (p := R.rot) (T := T) x.2 hpx
    change ((frPerm R.rot T x : {z : R.D // z ∈ T}) : R.D) = R.rot x.1
    have hxeq : (⟨x.1, x.2⟩ : {z : R.D // z ∈ T}) = x := Subtype.ext rfl
    simpa [hxeq] using h1

lemma twiceG_Res_le (R : RotSys) (T : Set R.D)
    (hT : ∀ x : R.D, x ∈ T → R.rev x ∈ T) :
    twiceG (Res R T hT) ≤ twiceG R := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ (R : RotSys) (T : Set R.D)
      (hT : ∀ x : R.D, x ∈ T → R.rev x ∈ T),
      Fintype.card {x : R.D // x ∉ T} = N → twiceG (Res R T hT) ≤ twiceG R by
    exact hmain _ R T hT rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro R T hT hcardN
    by_cases hN0 : N = 0
    · have hempty : ∀ x : R.D, x ∈ T := by
        intro x
        by_contra hx
        have hpos : 0 < Fintype.card {y : R.D // y ∉ T} :=
          Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
        omega
      have iso := res_zero_iso R T hT hempty
      exact le_of_eq (twiceG_eq_of_iso iso)
    · have hpos : 0 < Fintype.card {y : R.D // y ∉ T} := by omega
      obtain ⟨⟨d, hd⟩⟩ := Fintype.card_pos_iff.mp hpos
      let T1 := extT R T d
      have hT1 := extT_rev_closed R T d hT
      let R1 := Res R T1 hT1
      let d1 : R1.D := ⟨d, Or.inl rfl⟩
      have hcard1 : Fintype.card {x : R.D // x ∉ T1} + 2 =
          Fintype.card {x : R.D // x ∉ T} := extT_card_add_two R T hT d hd
      have hlt : Fintype.card {x : R.D // x ∉ T1} < N := by omega
      have ih1 := ih (Fintype.card {x : R.D // x ∉ T1}) hlt R T1 hT1 rfl
      have hiso := res_delete_iso R T d hT hd
      have h1 : twiceG (Res R T hT) = twiceG (deleteEdge R1 d1) := by
        simpa [R1, d1, T1] using twiceG_eq_of_iso hiso
      have h2 : twiceG (deleteEdge R1 d1) ≤ twiceG R1 :=
        twiceG_delete_le R1 d1
      have h3 : twiceG R1 ≤ twiceG R := ih1
      exact le_trans (le_of_eq h1) (le_trans h2 h3)

end ResInd

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section WedgeDef

abbrev WD (p q : ℕ) : Type := (Fin 8) ⊕ (Fin p × Bool) ⊕ (Fin q × Bool)

abbrev wS (p q : ℕ) (i : Fin 8) : WD p q := Sum.inl i
abbrev wP (p q : ℕ) (i : Fin p) (b : Bool) : WD p q := Sum.inr (Sum.inl (i, b))
abbrev wQ (p q : ℕ) (j : Fin q) (b : Bool) : WD p q := Sum.inr (Sum.inr (j, b))

noncomputable def wRotFun (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : WD p q → WD p q
  | Sum.inl i =>
    if hi0 : i.val = 0 then Sum.inl 1
    else if hi1 : i.val = 1 then Sum.inl 2
    else if hi2 : i.val = 2 then Sum.inl 3
    else if hi3 : i.val = 3 then Sum.inl 0
    else if hi4 : i.val = 4 then wP p q ⟨0, hp⟩ false
    else if hi5 : i.val = 5 then wQ p q ⟨0, hq⟩ false
    else if hi6 : i.val = 6 then wP p q ⟨p - 1, by omega⟩ true
    else wQ p q ⟨q - 1, by omega⟩ true
  | Sum.inr (Sum.inl (i, b)) =>
    if b then
      if hlast : i.val + 1 = p then Sum.inl 6
      else wP p q ⟨i.val + 1, by omega⟩ false
    else
      if h0 : i.val = 0 then Sum.inl 4
      else wP p q ⟨i.val - 1, by omega⟩ true
  | Sum.inr (Sum.inr (j, b)) =>
    if b then
      if hlast : j.val + 1 = q then Sum.inl 7
      else wQ p q ⟨j.val + 1, by omega⟩ false
    else
      if h0 : j.val = 0 then Sum.inl 5
      else wQ p q ⟨j.val - 1, by omega⟩ true

noncomputable def wRotInvFun (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : WD p q → WD p q
  | Sum.inl i =>
    if hi0 : i.val = 0 then Sum.inl 3
    else if hi1 : i.val = 1 then Sum.inl 0
    else if hi2 : i.val = 2 then Sum.inl 1
    else if hi3 : i.val = 3 then Sum.inl 2
    else wRotFun p q hp hq (Sum.inl i)
  | x => wRotFun p q hp hq x

lemma wRotFun_apply_P_false (p q hp hq) (i : Fin p) :
    wRotFun p q hp hq (wP p q i false) =
      (if h0 : i.val = 0 then wS p q 4 else wP p q ⟨i.val - 1, by omega⟩ true) := by
  simp [wRotFun, wP, wS]
lemma wRotFun_apply_P_true (p q hp hq) (i : Fin p) :
    wRotFun p q hp hq (wP p q i true) =
      (if hlast : i.val + 1 = p then wS p q 6 else wP p q ⟨i.val + 1, by omega⟩ false) := by
  simp [wRotFun, wP, wS]
lemma wRotFun_apply_Q_false (p q hp hq) (j : Fin q) :
    wRotFun p q hp hq (wQ p q j false) =
      (if h0 : j.val = 0 then wS p q 5 else wQ p q ⟨j.val - 1, by omega⟩ true) := by
  simp [wRotFun, wQ, wS]
lemma wRotFun_apply_Q_true (p q hp hq) (j : Fin q) :
    wRotFun p q hp hq (wQ p q j true) =
      (if hlast : j.val + 1 = q then wS p q 7 else wQ p q ⟨j.val + 1, by omega⟩ false) := by
  simp [wRotFun, wQ, wS]

end WedgeDef

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section WedgePerm

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma wRotFun_S0 : wRotFun p q hp hq (wS p q 0) = wS p q 1 := by simp [wRotFun, wS] <;> rfl
lemma wRotFun_S1 : wRotFun p q hp hq (wS p q 1) = wS p q 2 := by simp [wRotFun, wS] <;> rfl
lemma wRotFun_S2 : wRotFun p q hp hq (wS p q 2) = wS p q 3 := by simp [wRotFun, wS] <;> rfl
lemma wRotFun_S3 : wRotFun p q hp hq (wS p q 3) = wS p q 0 := by simp [wRotFun, wS] <;> rfl
lemma wRotFun_S4 : wRotFun p q hp hq (wS p q 4) = wP p q ⟨0, hp⟩ false := by
  simp [wRotFun, wS, wP] <;> rfl
lemma wRotFun_S5 : wRotFun p q hp hq (wS p q 5) = wQ p q ⟨0, hq⟩ false := by
  simp [wRotFun, wS, wQ] <;> rfl
lemma wRotFun_S6 : wRotFun p q hp hq (wS p q 6) =
    wP p q ⟨p - 1, by omega⟩ true := by
  simp [wRotFun, wS, wP] <;> rfl
lemma wRotFun_S7 : wRotFun p q hp hq (wS p q 7) =
    wQ p q ⟨q - 1, by omega⟩ true := by
  simp [wRotFun, wS, wQ] <;> rfl

lemma wRotFun_P_false_invol (i : Fin p) :
    wRotFun p q hp hq (wRotFun p q hp hq (wP p q i false)) = wP p q i false := by
  rw [wRotFun_apply_P_false]
  by_cases h0 : i.val = 0
  · rw [dif_pos h0]
    have hieq : (⟨0, hp⟩ : Fin p) = i := Fin.ext (by simp [h0])
    rw [wRotFun_S4, hieq]
  · rw [dif_neg h0, wRotFun_apply_P_true]
    by_cases hlast : (⟨i.val - 1, by omega⟩ : Fin p).val + 1 = p
    · simp at hlast; omega
    · rw [dif_neg hlast]
      congr 1
      apply Fin.ext
      simp
      omega

lemma wRotFun_P_true_invol (i : Fin p) :
    wRotFun p q hp hq (wRotFun p q hp hq (wP p q i true)) = wP p q i true := by
  rw [wRotFun_apply_P_true]
  by_cases hlast : i.val + 1 = p
  · rw [dif_pos hlast]
    have hfin : (⟨p - 1, by omega⟩ : Fin p) = i := by
      apply Fin.ext; simp; omega
    rw [wRotFun_S6, hfin]
  · rw [dif_neg hlast, wRotFun_apply_P_false]
    by_cases h0 : (⟨i.val + 1, by omega⟩ : Fin p).val = 0
    · simp at h0
    · rw [dif_neg h0]
      congr 1

lemma wRotFun_Q_false_invol (j : Fin q) :
    wRotFun p q hp hq (wRotFun p q hp hq (wQ p q j false)) = wQ p q j false := by
  rw [wRotFun_apply_Q_false]
  by_cases h0 : j.val = 0
  · rw [dif_pos h0]
    have hjeq : (⟨0, hq⟩ : Fin q) = j := Fin.ext (by simp [h0])
    rw [wRotFun_S5, hjeq]
  · rw [dif_neg h0, wRotFun_apply_Q_true]
    by_cases hlast : (⟨j.val - 1, by omega⟩ : Fin q).val + 1 = q
    · simp at hlast; omega
    · rw [dif_neg hlast]
      congr 1
      apply Fin.ext
      simp
      omega

lemma wRotFun_Q_true_invol (j : Fin q) :
    wRotFun p q hp hq (wRotFun p q hp hq (wQ p q j true)) = wQ p q j true := by
  rw [wRotFun_apply_Q_true]
  by_cases hlast : j.val + 1 = q
  · rw [dif_pos hlast]
    have hfin : (⟨q - 1, by omega⟩ : Fin q) = j := by
      apply Fin.ext; simp; omega
    rw [wRotFun_S7, hfin]
  · rw [dif_neg hlast, wRotFun_apply_Q_false]
    by_cases h0 : (⟨j.val + 1, by omega⟩ : Fin q).val = 0
    · simp at h0
    · rw [dif_neg h0]
      congr 1

end WedgePerm

end OMA.Proof2504

namespace OMA.Proof2504

open scoped Classical

section WedgeInv

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma wRotInvFun_S0 : wRotInvFun p q hp hq (wS p q 0) = wS p q 3 := by
  simp [wRotInvFun, wS]
lemma wRotInvFun_S1 : wRotInvFun p q hp hq (wS p q 1) = wS p q 0 := by
  simp [wRotInvFun, wS]
lemma wRotInvFun_S2 : wRotInvFun p q hp hq (wS p q 2) = wS p q 1 := by
  simp [wRotInvFun, wS]
lemma wRotInvFun_S3 : wRotInvFun p q hp hq (wS p q 3) = wS p q 2 := by
  simp [wRotInvFun, wS]
lemma wRotInvFun_S4 : wRotInvFun p q hp hq (wS p q 4) = wP p q ⟨0, hp⟩ false := by
  simp [wRotInvFun, wRotFun_S4]
lemma wRotInvFun_S5 : wRotInvFun p q hp hq (wS p q 5) = wQ p q ⟨0, hq⟩ false := by
  simp [wRotInvFun, wRotFun_S5]
lemma wRotInvFun_S6 : wRotInvFun p q hp hq (wS p q 6) =
    wP p q ⟨p - 1, by omega⟩ true := by
  simp [wRotInvFun, wRotFun_S6]
lemma wRotInvFun_S7 : wRotInvFun p q hp hq (wS p q 7) =
    wQ p q ⟨q - 1, by omega⟩ true := by
  simp [wRotInvFun, wRotFun_S7]

lemma wRotInvFun_P (i : Fin p) (b : Bool) :
    wRotInvFun p q hp hq (wP p q i b) = wRotFun p q hp hq (wP p q i b) := rfl
lemma wRotInvFun_Q (j : Fin q) (b : Bool) :
    wRotInvFun p q hp hq (wQ p q j b) = wRotFun p q hp hq (wQ p q j b) := rfl

lemma wRotFun_P_zero_false :
    wRotFun p q hp hq (wP p q ⟨0, hp⟩ false) = wS p q 4 := by
  rw [wRotFun_apply_P_false]
  rw [dif_pos rfl]
lemma wRotFun_Q_zero_false :
    wRotFun p q hp hq (wQ p q ⟨0, hq⟩ false) = wS p q 5 := by
  rw [wRotFun_apply_Q_false]
  rw [dif_pos rfl]
lemma wRotFun_P_last_true :
    wRotFun p q hp hq (wP p q ⟨p - 1, by omega⟩ true) = wS p q 6 := by
  rw [wRotFun_apply_P_true]
  rw [dif_pos (by simp; omega)]
lemma wRotFun_Q_last_true :
    wRotFun p q hp hq (wQ p q ⟨q - 1, by omega⟩ true) = wS p q 7 := by
  rw [wRotFun_apply_Q_true]
  rw [dif_pos (by simp; omega)]

lemma wRotInvFun_P_false_step (i : Fin p) :
    wRotInvFun p q hp hq (wRotFun p q hp hq (wP p q i false)) = wP p q i false := by
  rw [wRotFun_apply_P_false]
  by_cases h0 : i.val = 0
  · rw [dif_pos h0]
    have hieq : (⟨0, hp⟩ : Fin p) = i := Fin.ext (by simp [h0])
    rw [wRotInvFun_S4, hieq]
  · rw [dif_neg h0]
    change wRotInvFun p q hp hq
      (wP p q ⟨i.val - 1, by omega⟩ true) = wP p q i false
    rw [wRotInvFun_P]
    rw [wRotFun_apply_P_true]
    have hlast : ¬ (⟨i.val - 1, by omega⟩ : Fin p).val + 1 = p := by
      simp; omega
    rw [dif_neg hlast]
    congr 1
    apply Fin.ext
    simp
    omega

lemma wRotInvFun_P_true_step (i : Fin p) :
    wRotInvFun p q hp hq (wRotFun p q hp hq (wP p q i true)) = wP p q i true := by
  rw [wRotFun_apply_P_true]
  by_cases hlast : i.val + 1 = p
  · rw [dif_pos hlast]
    have hfin : (⟨p - 1, by omega⟩ : Fin p) = i := by
      apply Fin.ext; simp; omega
    rw [wRotInvFun_S6, hfin]
  · rw [dif_neg hlast]
    change wRotInvFun p q hp hq
      (wP p q ⟨i.val + 1, by omega⟩ false) = wP p q i true
    rw [wRotInvFun_P]
    rw [wRotFun_apply_P_false]
    have h0 : ¬ (⟨i.val + 1, by omega⟩ : Fin p).val = 0 := by
      simp
    rw [dif_neg h0]
    congr 1

lemma wRotInvFun_Q_false_step (j : Fin q) :
    wRotInvFun p q hp hq (wRotFun p q hp hq (wQ p q j false)) = wQ p q j false := by
  rw [wRotFun_apply_Q_false]
  by_cases h0 : j.val = 0
  · rw [dif_pos h0]
    have hjeq : (⟨0, hq⟩ : Fin q) = j := Fin.ext (by simp [h0])
    rw [wRotInvFun_S5, hjeq]
  · rw [dif_neg h0]
    change wRotInvFun p q hp hq
      (wQ p q ⟨j.val - 1, by omega⟩ true) = wQ p q j false
    rw [wRotInvFun_Q]
    rw [wRotFun_apply_Q_true]
    have hlast : ¬ (⟨j.val - 1, by omega⟩ : Fin q).val + 1 = q := by
      simp; omega
    rw [dif_neg hlast]
    congr 1
    apply Fin.ext
    simp
    omega

lemma wRotInvFun_Q_true_step (j : Fin q) :
    wRotInvFun p q hp hq (wRotFun p q hp hq (wQ p q j true)) = wQ p q j true := by
  rw [wRotFun_apply_Q_true]
  by_cases hlast : j.val + 1 = q
  · rw [dif_pos hlast]
    have hfin : (⟨q - 1, by omega⟩ : Fin q) = j := by
      apply Fin.ext; simp; omega
    rw [wRotInvFun_S7, hfin]
  · rw [dif_neg hlast]
    change wRotInvFun p q hp hq
      (wQ p q ⟨j.val + 1, by omega⟩ false) = wQ p q j true
    rw [wRotInvFun_Q]
    rw [wRotFun_apply_Q_false]
    have h0 : ¬ (⟨j.val + 1, by omega⟩ : Fin q).val = 0 := by
      simp
    rw [dif_neg h0]
    congr 1

lemma wRotInvFun_wRotFun (x : WD p q) :
    wRotInvFun p q hp hq (wRotFun p q hp hq x) = x := by
  rcases x with i | s
  · fin_cases i
    · exact wRotInvFun_S1 hp hq
    · exact wRotInvFun_S2 hp hq
    · exact wRotInvFun_S3 hp hq
    · exact wRotInvFun_S0 hp hq
    · change wRotInvFun p q hp hq (wP p q ⟨0, hp⟩ false) = wS p q 4
      rw [wRotInvFun_P, wRotFun_P_zero_false]
    · change wRotInvFun p q hp hq (wQ p q ⟨0, hq⟩ false) = wS p q 5
      rw [wRotInvFun_Q, wRotFun_Q_zero_false]
    · change wRotInvFun p q hp hq (wP p q ⟨p - 1, by omega⟩ true) = wS p q 6
      rw [wRotInvFun_P, wRotFun_P_last_true]
    · change wRotInvFun p q hp hq (wQ p q ⟨q - 1, by omega⟩ true) = wS p q 7
      rw [wRotInvFun_Q, wRotFun_Q_last_true]
  · rcases s with ⟨i, b⟩ | ⟨j, b⟩
    · cases b
      · exact wRotInvFun_P_false_step hp hq i
      · exact wRotInvFun_P_true_step hp hq i
    · cases b
      · exact wRotInvFun_Q_false_step hp hq j
      · exact wRotInvFun_Q_true_step hp hq j

lemma wRotFun_wRotInvFun (x : WD p q) :
    wRotFun p q hp hq (wRotInvFun p q hp hq x) = x := by
  rcases x with i | s
  · fin_cases i
    · change wRotFun p q hp hq (wRotInvFun p q hp hq (wS p q 0)) = wS p q 0
      rw [wRotInvFun_S0, wRotFun_S3]
    · change wRotFun p q hp hq (wRotInvFun p q hp hq (wS p q 1)) = wS p q 1
      rw [wRotInvFun_S1, wRotFun_S0]
    · change wRotFun p q hp hq (wRotInvFun p q hp hq (wS p q 2)) = wS p q 2
      rw [wRotInvFun_S2, wRotFun_S1]
    · change wRotFun p q hp hq (wRotInvFun p q hp hq (wS p q 3)) = wS p q 3
      rw [wRotInvFun_S3, wRotFun_S2]
    · change wRotFun p q hp hq (wRotInvFun p q hp hq (wS p q 4)) = wS p q 4
      rw [wRotInvFun_S4]; exact wRotFun_P_zero_false hp hq
    · change wRotFun p q hp hq (wRotInvFun p q hp hq (wS p q 5)) = wS p q 5
      rw [wRotInvFun_S5]; exact wRotFun_Q_zero_false hp hq
    · change wRotFun p q hp hq (wRotInvFun p q hp hq (wS p q 6)) = wS p q 6
      rw [wRotInvFun_S6]; exact wRotFun_P_last_true hp hq
    · change wRotFun p q hp hq (wRotInvFun p q hp hq (wS p q 7)) = wS p q 7
      rw [wRotInvFun_S7]; exact wRotFun_Q_last_true hp hq
  · rcases s with ⟨i, b⟩ | ⟨j, b⟩
    · change wRotFun p q hp hq
        (wRotInvFun p q hp hq (wP p q i b)) = wP p q i b
      rw [wRotInvFun_P]
      cases b
      · exact wRotFun_P_false_invol hp hq i
      · exact wRotFun_P_true_invol hp hq i
    · change wRotFun p q hp hq
        (wRotInvFun p q hp hq (wQ p q j b)) = wQ p q j b
      rw [wRotInvFun_Q]
      cases b
      · exact wRotFun_Q_false_invol hp hq j
      · exact wRotFun_Q_true_invol hp hq j

end WedgeInv


open scoped Classical

section WedgeSys

noncomputable def wRevFun (p q : ℕ) : WD p q → WD p q
  | Sum.inl i =>
      Sum.inl (if h : i.val < 4 then (⟨i.val + 4, by omega⟩ : Fin 8)
               else (⟨i.val - 4, by omega⟩ : Fin 8))
  | Sum.inr (Sum.inl (i, b)) => wP p q i (!b)
  | Sum.inr (Sum.inr (j, b)) => wQ p q j (!b)

lemma wRevFun_inl (p q : ℕ) (i : Fin 8) :
    wRevFun p q (wS p q i) =
      wS p q (if h : i.val < 4 then (⟨i.val + 4, by omega⟩ : Fin 8)
              else (⟨i.val - 4, by omega⟩ : Fin 8)) := rfl

lemma wRevFun_P (p q : ℕ) (i : Fin p) (b : Bool) :
    wRevFun p q (wP p q i b) = wP p q i (!b) := rfl

lemma wRevFun_Q (p q : ℕ) (j : Fin q) (b : Bool) :
    wRevFun p q (wQ p q j b) = wQ p q j (!b) := rfl

lemma wRevFun_invol (p q : ℕ) (x : WD p q) :
    wRevFun p q (wRevFun p q x) = x := by
  rcases x with i | s
  · change wRevFun p q (wS p q (if h : i.val < 4 then (⟨i.val + 4, by omega⟩ : Fin 8)
              else (⟨i.val - 4, by omega⟩ : Fin 8))) = wS p q i
    rw [wRevFun_inl]
    by_cases h : i.val < 4
    · simp only [dif_pos h]
      have h2 : ¬ ((⟨i.val + 4, by omega⟩ : Fin 8).val < 4) := by simp
      simp only [dif_neg h2]
      congr 1
    · simp only [dif_neg h]
      have h2 : (⟨i.val - 4, by omega⟩ : Fin 8).val < 4 := by simp; omega
      simp only [dif_pos h2]
      congr 1
      apply Fin.ext
      simp
      omega
  · rcases s with ⟨i, b⟩ | ⟨j, b⟩
    · change wRevFun p q (wP p q i (!b)) = wP p q i b
      rw [wRevFun_P]
      cases b <;> rfl
    · change wRevFun p q (wQ p q j (!b)) = wQ p q j b
      rw [wRevFun_Q]
      cases b <;> rfl

lemma wRevFun_ne (p q : ℕ) (x : WD p q) :
    wRevFun p q x ≠ x := by
  rcases x with i | s
  · intro h
    rw [wRevFun_inl] at h
    have hfin : (if h : i.val < 4 then (⟨i.val + 4, by omega⟩ : Fin 8)
              else (⟨i.val - 4, by omega⟩ : Fin 8)) = i := Sum.inl.inj h
    by_cases hlt : i.val < 4
    · rw [dif_pos hlt] at hfin
      have hv : i.val + 4 = i.val := congrArg Fin.val hfin
      omega
    · rw [dif_neg hlt] at hfin
      have hv : i.val - 4 = i.val := congrArg Fin.val hfin
      omega
  · rcases s with ⟨i, b⟩ | ⟨j, b⟩
    · intro h
      rw [wRevFun_P] at h
      have : (!b) = b := by simpa [wP] using h
      cases b <;> simp at this
    · intro h
      rw [wRevFun_Q] at h
      have : (!b) = b := by simpa [wQ] using h
      cases b <;> simp at this

end WedgeSys


noncomputable def wRevEquiv (p q : ℕ) : Equiv.Perm (WD p q) :=
  Equiv.mk (wRevFun p q) (wRevFun p q) (wRevFun_invol p q) (wRevFun_invol p q)

noncomputable def wRotEquiv (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : Equiv.Perm (WD p q) :=
  Equiv.mk (wRotFun p q hp hq) (wRotInvFun p q hp hq)
    (wRotInvFun_wRotFun hp hq) (wRotFun_wRotInvFun hp hq)

noncomputable def WedgeSys (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : RotSys where
  D := WD p q
  ft := inferInstance
  de := inferInstance
  rev := wRevEquiv p q
  rev_inv := wRevFun_invol p q
  rev_ne := wRevFun_ne p q
  rot := wRotEquiv p q hp hq

lemma rev_wedge_apply (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (x : WD p q) :
    (WedgeSys p q hp hq).rev x = wRevFun p q x := rfl

lemma rot_wedge_apply (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (x : WD p q) :
    (WedgeSys p q hp hq).rot x = wRotFun p q hp hq x := rfl

lemma rface_wedge (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (x : WD p q) :
    rface (WedgeSys p q hp hq) x = wRotFun p q hp hq (wRevFun p q x) := rfl


section OrbLabel

variable {α : Type} [Fintype α]

lemma mk_eq_mk_iff' (p : Equiv.Perm α) (x y : α) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid p) x =
      Quotient.mk (Equiv.Perm.SameCycle.setoid p) y ↔ p.SameCycle x y :=
  Quotient.eq

lemma perm_label_const {β : Type*} (p : Equiv.Perm α) (f : α → β)
    (hinv : ∀ x, f (p x) = f x) {x y : α} (hxy : p.SameCycle x y) :
    f x = f y := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  have hpow : ∀ k : ℕ, f ((p ^ k) x) = f x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (p ^ (k + 1)) x = p ((p ^ k) x) := by
        rw [pow_succ']
        rfl
      rw [h1, hinv, ih]
  calc f x = f ((p ^ n) x) := (hpow n).symm
    _ = f y := by rw [hn]

lemma orbCount_eq_card_of_label {β : Type} [Fintype β]
    (p : Equiv.Perm α) (f : α → β) (r : β → α)
    (hinv : ∀ x, f (p x) = f x)
    (hr : ∀ y, f (r y) = y)
    (hsame : ∀ x, p.SameCycle x (r (f x))) :
    orbCount p = Fintype.card β := by
  let e : Quotient (Equiv.Perm.SameCycle.setoid p) ≃ β :=
    { toFun := Quotient.lift f (fun a b hab => perm_label_const p f hinv hab)
      invFun := fun y => Quotient.mk (Equiv.Perm.SameCycle.setoid p) (r y)
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | h x =>
          change Quotient.mk (Equiv.Perm.SameCycle.setoid p) (r (f x)) =
            Quotient.mk (Equiv.Perm.SameCycle.setoid p) x
          rw [mk_eq_mk_iff']
          exact (hsame x).symm
      right_inv := by
        intro y
        exact hr y }
  exact Fintype.card_congr e

lemma orbCount_eq_one_of_label (p : Equiv.Perm α) (a : α)
    (h : ∀ x, p.SameCycle x a) : orbCount p = 1 := by
  classical
  unfold orbCount
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid p) a, ?_⟩
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [mk_eq_mk_iff']
    exact h x

end OrbLabel


section WedgeCount

abbrev VIdx (p q : ℕ) : Type := Fin 1 ⊕ Fin (p + 1) ⊕ Fin (q + 1)

noncomputable def vRep (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : VIdx p q → WD p q
  | Sum.inl _ => wS p q 0
  | Sum.inr (Sum.inl k) =>
      if hk : k.val = 0 then wS p q 4
      else wP p q ⟨k.val - 1, by omega⟩ true
  | Sum.inr (Sum.inr k) =>
      if hk : k.val = 0 then wS p q 5
      else wQ p q ⟨k.val - 1, by omega⟩ true

noncomputable def vLabel (p q : ℕ) : WD p q → VIdx p q
  | Sum.inl i =>
      if hi : i.val < 4 then Sum.inl ⟨0, by omega⟩
      else if hi4 : i.val = 4 then Sum.inr (Sum.inl ⟨0, by omega⟩)
      else if hi5 : i.val = 5 then Sum.inr (Sum.inr ⟨0, by omega⟩)
      else if hi6 : i.val = 6 then Sum.inr (Sum.inl ⟨p, by omega⟩)
      else Sum.inr (Sum.inr ⟨q, by omega⟩)
  | Sum.inr (Sum.inl (i, b)) =>
      if b then Sum.inr (Sum.inl ⟨i.val + 1, by omega⟩)
      else Sum.inr (Sum.inl ⟨i.val, by omega⟩)
  | Sum.inr (Sum.inr (j, b)) =>
      if b then Sum.inr (Sum.inr ⟨j.val + 1, by omega⟩)
      else Sum.inr (Sum.inr ⟨j.val, by omega⟩)

end WedgeCount


section WedgeCount

lemma vLabel_rot (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (x : WD p q) :
    vLabel p q (wRotFun p q hp hq x) = vLabel p q x := by
  rcases x with i | s
  · fin_cases i
    all_goals simp [vLabel, wRotFun, wP, wQ] <;> omega
  · rcases s with ⟨i, b⟩ | ⟨j, b⟩
    · cases b
      · rw [wRotFun_apply_P_false p q hp hq i]
        by_cases h0 : i.val = 0
        · simp [vLabel, h0]
        · rw [dif_neg h0]
          simp [vLabel, h0] <;> omega
      · rw [wRotFun_apply_P_true p q hp hq i]
        by_cases hlast : i.val + 1 = p
        · rw [dif_pos hlast]
          simp [vLabel, hlast] <;> omega
        · rw [dif_neg hlast]
          simp [vLabel, hlast] <;> omega
    · cases b
      · rw [wRotFun_apply_Q_false p q hp hq j]
        by_cases h0 : j.val = 0
        · simp [vLabel, h0]
        · rw [dif_neg h0]
          simp [vLabel, h0] <;> omega
      · rw [wRotFun_apply_Q_true p q hp hq j]
        by_cases hlast : j.val + 1 = q
        · rw [dif_pos hlast]
          simp [vLabel, hlast] <;> omega
        · rw [dif_neg hlast]
          simp [vLabel, hlast] <;> omega

end WedgeCount


section WedgeCount

lemma vLabel_vRep (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (k : VIdx p q) :
    vLabel p q (vRep p q hp hq k) = k := by
  rcases k with k | k
  · fin_cases k
    simp [vRep, vLabel]
  · rcases k with k | k
    · by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by simp [hk])
        rw [hk0]
        simp [vRep, vLabel]
      · simp [vRep, vLabel, hk]
        apply Fin.ext
        simp
        omega
    · by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by simp [hk])
        rw [hk0]
        simp [vRep, vLabel]
      · simp [vRep, vLabel, hk]
        apply Fin.ext
        simp
        omega

end WedgeCount


section WedgeCount

lemma sc_of_rot {α : Type} (p : Equiv.Perm α) {a b : α} (h : p a = b) :
    p.SameCycle a b := ⟨1, by simp [h]⟩

lemma vLabel_same (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (x : WD p q) :
    (wRotEquiv p q hp hq).SameCycle x (vRep p q hp hq (vLabel p q x)) := by
  rcases x with i | s
  · fin_cases i
    · simp [vLabel, vRep]
      exact Equiv.Perm.SameCycle.refl _ _
    · simp [vLabel, vRep]
      exact (sc_of_rot (wRotEquiv p q hp hq)
        (by change wRotFun p q hp hq (wS p q 0) = wS p q 1; exact wRotFun_S0 hp hq)).symm
    · simp [vLabel, vRep]
      have hsc10 : (wRotEquiv p q hp hq).SameCycle (wS p q 1) (wS p q 0) :=
        (sc_of_rot (wRotEquiv p q hp hq)
          (by change wRotFun p q hp hq (wS p q 0) = wS p q 1; exact wRotFun_S0 hp hq)).symm
      have hsc21 : (wRotEquiv p q hp hq).SameCycle (wS p q 2) (wS p q 1) :=
        (sc_of_rot (wRotEquiv p q hp hq)
          (by change wRotFun p q hp hq (wS p q 1) = wS p q 2; exact wRotFun_S1 hp hq)).symm
      exact hsc21.trans hsc10
    · simp [vLabel, vRep]
      have hsc10 : (wRotEquiv p q hp hq).SameCycle (wS p q 1) (wS p q 0) :=
        (sc_of_rot (wRotEquiv p q hp hq)
          (by change wRotFun p q hp hq (wS p q 0) = wS p q 1; exact wRotFun_S0 hp hq)).symm
      have hsc21 : (wRotEquiv p q hp hq).SameCycle (wS p q 2) (wS p q 1) :=
        (sc_of_rot (wRotEquiv p q hp hq)
          (by change wRotFun p q hp hq (wS p q 1) = wS p q 2; exact wRotFun_S1 hp hq)).symm
      have hsc32 : (wRotEquiv p q hp hq).SameCycle (wS p q 3) (wS p q 2) :=
        (sc_of_rot (wRotEquiv p q hp hq)
          (by change wRotFun p q hp hq (wS p q 2) = wS p q 3; exact wRotFun_S2 hp hq)).symm
      exact hsc32.trans (hsc21.trans hsc10)
    · simp [vLabel, vRep]
      exact Equiv.Perm.SameCycle.refl _ _
    · simp [vLabel, vRep]
      exact Equiv.Perm.SameCycle.refl _ _
    · change (wRotEquiv p q hp hq).SameCycle (wS p q 6)
          (vRep p q hp hq (vLabel p q (wS p q 6)))
      have hlab : vLabel p q (wS p q 6) =
          Sum.inr (Sum.inl ⟨p, by omega⟩) := by simp [vLabel]
      rw [hlab]
      have hrep : vRep p q hp hq (Sum.inr (Sum.inl ⟨p, by omega⟩)) =
          wP p q ⟨p - 1, by omega⟩ true := by
        have hk : (⟨p, by omega⟩ : Fin (p + 1)).val ≠ 0 := by simp; omega
        simp [vRep, hk]
      rw [hrep]
      exact sc_of_rot (wRotEquiv p q hp hq) (wRotFun_S6 hp hq)
    · change (wRotEquiv p q hp hq).SameCycle (wS p q 7)
          (vRep p q hp hq (vLabel p q (wS p q 7)))
      have hlab : vLabel p q (wS p q 7) =
          Sum.inr (Sum.inr ⟨q, by omega⟩) := by simp [vLabel]
      rw [hlab]
      have hrep : vRep p q hp hq (Sum.inr (Sum.inr ⟨q, by omega⟩)) =
          wQ p q ⟨q - 1, by omega⟩ true := by
        have hk : (⟨q, by omega⟩ : Fin (q + 1)).val ≠ 0 := by simp; omega
        simp [vRep, hk]
      rw [hrep]
      exact sc_of_rot (wRotEquiv p q hp hq) (wRotFun_S7 hp hq)
  · rcases s with ⟨i, b⟩ | ⟨j, b⟩
    · cases b
      · by_cases h0 : i.val = 0
        · have hlab : vLabel p q (wP p q i false) =
              Sum.inr (Sum.inl ⟨0, by omega⟩) := by simp [vLabel, h0]
          rw [hlab]
          have hrep : vRep p q hp hq (Sum.inr (Sum.inl ⟨0, by omega⟩)) =
              wS p q 4 := by simp [vRep]
          rw [hrep]
          exact sc_of_rot (wRotEquiv p q hp hq) (by
            change wRotFun p q hp hq (wP p q i false) = wS p q 4
            rw [wRotFun_apply_P_false]; exact dif_pos h0)
        · have hlab : vLabel p q (wP p q i false) =
              Sum.inr (Sum.inl ⟨i.val, by omega⟩) := by simp [vLabel]
          rw [hlab]
          have hrep : vRep p q hp hq (Sum.inr (Sum.inl ⟨i.val, by omega⟩)) =
              wP p q ⟨i.val - 1, by omega⟩ true := by
            have hk : (⟨i.val, by omega⟩ : Fin (p + 1)).val ≠ 0 := by simp; exact h0
            simp [vRep, hk]
          rw [hrep]
          exact sc_of_rot (wRotEquiv p q hp hq) (by
            change wRotFun p q hp hq (wP p q i false) =
              wP p q ⟨i.val - 1, by omega⟩ true
            rw [wRotFun_apply_P_false]; exact dif_neg h0)
      · have hlab : vLabel p q (wP p q i true) =
            Sum.inr (Sum.inl ⟨i.val + 1, by omega⟩) := by simp [vLabel]
        rw [hlab]
        have hrep : vRep p q hp hq (Sum.inr (Sum.inl ⟨i.val + 1, by omega⟩)) =
            wP p q i true := by
          have hk : (⟨i.val + 1, by omega⟩ : Fin (p + 1)).val ≠ 0 := by simp
          simp [vRep, hk]
        rw [hrep]
    · cases b
      · by_cases h0 : j.val = 0
        · have hlab : vLabel p q (wQ p q j false) =
              Sum.inr (Sum.inr ⟨0, by omega⟩) := by simp [vLabel, h0]
          rw [hlab]
          have hrep : vRep p q hp hq (Sum.inr (Sum.inr ⟨0, by omega⟩)) =
              wS p q 5 := by simp [vRep]
          rw [hrep]
          exact sc_of_rot (wRotEquiv p q hp hq) (by
            change wRotFun p q hp hq (wQ p q j false) = wS p q 5
            rw [wRotFun_apply_Q_false]; exact dif_pos h0)
        · have hlab : vLabel p q (wQ p q j false) =
              Sum.inr (Sum.inr ⟨j.val, by omega⟩) := by simp [vLabel]
          rw [hlab]
          have hrep : vRep p q hp hq (Sum.inr (Sum.inr ⟨j.val, by omega⟩)) =
              wQ p q ⟨j.val - 1, by omega⟩ true := by
            have hk : (⟨j.val, by omega⟩ : Fin (q + 1)).val ≠ 0 := by simp; exact h0
            simp [vRep, hk]
          rw [hrep]
          exact sc_of_rot (wRotEquiv p q hp hq) (by
            change wRotFun p q hp hq (wQ p q j false) =
              wQ p q ⟨j.val - 1, by omega⟩ true
            rw [wRotFun_apply_Q_false]; exact dif_neg h0)
      · have hlab : vLabel p q (wQ p q j true) =
            Sum.inr (Sum.inr ⟨j.val + 1, by omega⟩) := by simp [vLabel]
        rw [hlab]
        have hrep : vRep p q hp hq (Sum.inr (Sum.inr ⟨j.val + 1, by omega⟩)) =
            wQ p q j true := by
          have hk : (⟨j.val + 1, by omega⟩ : Fin (q + 1)).val ≠ 0 := by simp
          simp [vRep, hk]
        rw [hrep]

end WedgeCount


section WedgeFaces

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma rface_wedge_S0 :
    rface (WedgeSys p q hp hq) (wS p q 0) = wP p q ⟨0, hp⟩ false := by
  rw [rface_wedge]
  have hv : wRevFun p q (wS p q 0) = wS p q 4 := by simp [wRevFun, wS]
  rw [hv]
  exact wRotFun_S4 hp hq

lemma rface_wedge_S1 :
    rface (WedgeSys p q hp hq) (wS p q 1) = wQ p q ⟨0, hq⟩ false := by
  rw [rface_wedge]
  have hv : wRevFun p q (wS p q 1) = wS p q 5 := by simp [wRevFun, wS]
  rw [hv]
  exact wRotFun_S5 hp hq

lemma rface_wedge_S2 :
    rface (WedgeSys p q hp hq) (wS p q 2) = wP p q ⟨p - 1, by omega⟩ true := by
  rw [rface_wedge]
  have hv : wRevFun p q (wS p q 2) = wS p q 6 := by simp [wRevFun, wS]
  rw [hv]
  exact wRotFun_S6 hp hq

lemma rface_wedge_S3 :
    rface (WedgeSys p q hp hq) (wS p q 3) = wQ p q ⟨q - 1, by omega⟩ true := by
  rw [rface_wedge]
  have hv : wRevFun p q (wS p q 3) = wS p q 7 := by simp [wRevFun, wS]
  rw [hv]
  exact wRotFun_S7 hp hq

lemma rface_wedge_S4 :
    rface (WedgeSys p q hp hq) (wS p q 4) = wS p q 1 := by
  rw [rface_wedge]
  have hv : wRevFun p q (wS p q 4) = wS p q 0 := by simp [wRevFun, wS]
  rw [hv]
  exact wRotFun_S0 hp hq

lemma rface_wedge_S5 :
    rface (WedgeSys p q hp hq) (wS p q 5) = wS p q 2 := by
  rw [rface_wedge]
  have hv : wRevFun p q (wS p q 5) = wS p q 1 := by simp [wRevFun, wS]
  rw [hv]
  exact wRotFun_S1 hp hq

lemma rface_wedge_S6 :
    rface (WedgeSys p q hp hq) (wS p q 6) = wS p q 3 := by
  rw [rface_wedge]
  have hv : wRevFun p q (wS p q 6) = wS p q 2 := by simp [wRevFun, wS]
  rw [hv]
  exact wRotFun_S2 hp hq

lemma rface_wedge_S7 :
    rface (WedgeSys p q hp hq) (wS p q 7) = wS p q 0 := by
  rw [rface_wedge]
  have hv : wRevFun p q (wS p q 7) = wS p q 3 := by simp [wRevFun, wS]
  rw [hv]
  exact wRotFun_S3 hp hq

lemma rface_wedge_P_false (i : Fin p) :
    rface (WedgeSys p q hp hq) (wP p q i false) =
      (if h : i.val + 1 = p then wS p q 6
       else wP p q ⟨i.val + 1, by omega⟩ false) := by
  rw [rface_wedge]
  have hv : wRevFun p q (wP p q i false) = wP p q i true := by simp [wRevFun]
  rw [hv]
  exact wRotFun_apply_P_true p q hp hq i

lemma rface_wedge_P_true (i : Fin p) :
    rface (WedgeSys p q hp hq) (wP p q i true) =
      (if h : i.val = 0 then wS p q 4
       else wP p q ⟨i.val - 1, by omega⟩ true) := by
  rw [rface_wedge]
  have hv : wRevFun p q (wP p q i true) = wP p q i false := by simp [wRevFun]
  rw [hv]
  exact wRotFun_apply_P_false p q hp hq i

lemma rface_wedge_Q_false (j : Fin q) :
    rface (WedgeSys p q hp hq) (wQ p q j false) =
      (if h : j.val + 1 = q then wS p q 7
       else wQ p q ⟨j.val + 1, by omega⟩ false) := by
  rw [rface_wedge]
  have hv : wRevFun p q (wQ p q j false) = wQ p q j true := by simp [wRevFun]
  rw [hv]
  exact wRotFun_apply_Q_true p q hp hq j

lemma rface_wedge_Q_true (j : Fin q) :
    rface (WedgeSys p q hp hq) (wQ p q j true) =
      (if h : j.val = 0 then wS p q 5
       else wQ p q ⟨j.val - 1, by omega⟩ true) := by
  rw [rface_wedge]
  have hv : wRevFun p q (wQ p q j true) = wQ p q j false := by simp [wRevFun]
  rw [hv]
  exact wRotFun_apply_Q_false p q hp hq j

end WedgeFaces


section WedgeVC

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma Vcount_wedge : Vcount (WedgeSys p q hp hq) = p + q + 3 := by
  unfold Vcount
  have h := orbCount_eq_card_of_label (p := (WedgeSys p q hp hq).rot)
    (f := vLabel p q) (r := vRep p q hp hq)
    (fun x => vLabel_rot p q hp hq x)
    (fun k => vLabel_vRep p q hp hq k)
    (fun x => vLabel_same p q hp hq x)
  rw [h]
  simp [VIdx]
  omega

end WedgeVC


section ChainRel

lemma down_chain_rel {α : Type} (r : α → α → Prop)
    (hsymm : ∀ {a b}, r a b → r b a)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {n : ℕ} (hn : 0 < n) (g : ℕ → α) (a : α)
    (hstep : ∀ i, i + 1 < n → r (g (i + 1)) (g i))
    (hbase : r (g (n - 1)) a) :
    ∀ i < n, r (g i) a := by
  have key : ∀ k (i : ℕ), i < n → n - 1 - i = k → r (g i) a := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi hk
      by_cases htop : i = n - 1
      · rw [htop]; exact hbase
      · have hlt : i + 1 < n := by omega
        have hk' : n - 1 - (i + 1) < k := by omega
        exact htrans (hsymm (hstep i hlt))
          (ih (n - 1 - (i + 1)) hk' (i + 1) hlt rfl)
  intro i hi
  exact key (n - 1 - i) i hi rfl

lemma up_chain_rel {α : Type} (r : α → α → Prop)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {n : ℕ} (hn : 0 < n) (g : ℕ → α) (a : α)
    (hstep : ∀ i, i + 1 < n → r (g (i + 1)) (g i))
    (hbase : r (g 0) a) :
    ∀ i < n, r (g i) a := by
  have key : ∀ i, i < n → r (g i) a := by
    intro i
    induction i with
    | zero => intro _; exact hbase
    | succ i ih =>
      intro hi
      have hlt : i + 1 < n := hi
      exact htrans (hstep i hlt) (ih (by omega))
  exact key

end ChainRel


section WedgeC

lemma wedge_eqvGen_of_sameCycle_perm {β : Type} [Fintype β] {p : Equiv.Perm β}
    {x y : β} (h : p.SameCycle x y) :
    Relation.EqvGen (fun a b => b = p a) x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hmain : ∀ m : ℕ, Relation.EqvGen (fun a b => b = p a) x ((p ^ m) x) := by
    intro m
    induction m with
    | zero => simpa using Relation.EqvGen.refl x
    | succ q ih =>
      have hp : (p ^ (q + 1)) x = p ((p ^ q) x) := by
        rw [pow_succ']; rfl
      rw [hp]
      exact Relation.EqvGen.trans x ((p ^ q) x) (p ((p ^ q) x)) ih
        (Relation.EqvGen.rel _ _ rfl)
  have := hmain n
  rwa [hn] at this

lemma comp_wedge_of_sameCycle (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (x y : WD p q) (h : (wRotEquiv p q hp hq).SameCycle x y) :
    Relation.EqvGen (RRel (WedgeSys p q hp hq)) x y := by
  have h1 := wedge_eqvGen_of_sameCycle_perm h
  exact Relation.EqvGen.mono (fun a b hab => Or.inr hab) x y h1

lemma comp_wedge_rot_step (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (x : WD p q) :
    Relation.EqvGen (RRel (WedgeSys p q hp hq)) x (wRotFun p q hp hq x) :=
  Relation.EqvGen.rel x _ (Or.inr rfl)

lemma comp_wedge_rev_step (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (x : WD p q) :
    Relation.EqvGen (RRel (WedgeSys p q hp hq)) x (wRevFun p q x) :=
  Relation.EqvGen.rel x _ (Or.inl rfl)

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma comp_wedge_S (i : Fin 8) :
    Relation.EqvGen (RRel (WedgeSys p q hp hq)) (wS p q i) (wS p q 0) := by
  fin_cases i
  · exact Relation.EqvGen.refl _
  · have h01 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 0) (wS p q 1) := by
      have h := comp_wedge_rot_step p q hp hq (wS p q 0)
      rw [wRotFun_S0 (p := p) (q := q) hp hq] at h
      exact h
    exact Relation.EqvGen.symm _ _ h01
  · have h01 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 0) (wS p q 1) := by
      have h := comp_wedge_rot_step p q hp hq (wS p q 0)
      rw [wRotFun_S0 (p := p) (q := q) hp hq] at h
      exact h
    have h12 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 1) (wS p q 2) := by
      have h := comp_wedge_rot_step p q hp hq (wS p q 1)
      rw [wRotFun_S1 (p := p) (q := q) hp hq] at h
      exact h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h12)
      (Relation.EqvGen.symm _ _ h01)
  · have h01 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 0) (wS p q 1) := by
      have h := comp_wedge_rot_step p q hp hq (wS p q 0)
      rw [wRotFun_S0 (p := p) (q := q) hp hq] at h
      exact h
    have h12 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 1) (wS p q 2) := by
      have h := comp_wedge_rot_step p q hp hq (wS p q 1)
      rw [wRotFun_S1 (p := p) (q := q) hp hq] at h
      exact h
    have h23 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 2) (wS p q 3) := by
      have h := comp_wedge_rot_step p q hp hq (wS p q 2)
      rw [wRotFun_S2 (p := p) (q := q) hp hq] at h
      exact h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h23)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h12)
        (Relation.EqvGen.symm _ _ h01))
  · have h04 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 0) (wS p q 4) := by
      have h := comp_wedge_rev_step p q hp hq (wS p q 0)
      have hv : wRevFun p q (wS p q 0) = wS p q 4 := by simp [wRevFun, wS]
      rw [hv] at h
      exact h
    exact Relation.EqvGen.symm _ _ h04
  · have h01 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 0) (wS p q 1) := by
      have h := comp_wedge_rot_step p q hp hq (wS p q 0)
      rw [wRotFun_S0 (p := p) (q := q) hp hq] at h
      exact h
    have h15 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 1) (wS p q 5) := by
      have h := comp_wedge_rev_step p q hp hq (wS p q 1)
      have hv : wRevFun p q (wS p q 1) = wS p q 5 := by simp [wRevFun, wS]
      rw [hv] at h
      exact h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h15)
      (Relation.EqvGen.symm _ _ h01)
  · have h02 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 0) (wS p q 2) := by
      have h01 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
          (wS p q 0) (wS p q 1) := by
        have h := comp_wedge_rot_step p q hp hq (wS p q 0)
        rw [wRotFun_S0 (p := p) (q := q) hp hq] at h
        exact h
      have h12 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
          (wS p q 1) (wS p q 2) := by
        have h := comp_wedge_rot_step p q hp hq (wS p q 1)
        rw [wRotFun_S1 (p := p) (q := q) hp hq] at h
        exact h
      exact Relation.EqvGen.trans _ _ _ h01 h12
    have h26 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 2) (wS p q 6) := by
      have h := comp_wedge_rev_step p q hp hq (wS p q 2)
      have hv : wRevFun p q (wS p q 2) = wS p q 6 := by simp [wRevFun, wS]
      rw [hv] at h
      exact h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h26)
      (Relation.EqvGen.symm _ _ h02)
  · have h03 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 0) (wS p q 3) := by
      have h01 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
          (wS p q 0) (wS p q 1) := by
        have h := comp_wedge_rot_step p q hp hq (wS p q 0)
        rw [wRotFun_S0 (p := p) (q := q) hp hq] at h
        exact h
      have h12 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
          (wS p q 1) (wS p q 2) := by
        have h := comp_wedge_rot_step p q hp hq (wS p q 1)
        rw [wRotFun_S1 (p := p) (q := q) hp hq] at h
        exact h
      have h23 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
          (wS p q 2) (wS p q 3) := by
        have h := comp_wedge_rot_step p q hp hq (wS p q 2)
        rw [wRotFun_S2 (p := p) (q := q) hp hq] at h
        exact h
      exact Relation.EqvGen.trans _ _ _ h01
        (Relation.EqvGen.trans _ _ _ h12 h23)
    have h37 : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wS p q 3) (wS p q 7) := by
      have h := comp_wedge_rev_step p q hp hq (wS p q 3)
      have hv : wRevFun p q (wS p q 3) = wS p q 7 := by simp [wRevFun, wS]
      rw [hv] at h
      exact h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h37)
      (Relation.EqvGen.symm _ _ h03)

end WedgeC


section WedgeCompPQ

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma comp_wedge_Ptrue (i : Fin p) :
    Relation.EqvGen (RRel (WedgeSys p q hp hq)) (wP p q i true) (wS p q 0) := by
  let g : ℕ → WD p q :=
    fun k => if h : k < p then wP p q ⟨k, h⟩ true else wS p q 0
  have hsymm : ∀ {a b : WD p q},
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) a b →
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) b a :=
    fun h => Relation.EqvGen.symm _ _ h
  have htrans : ∀ {a b c : WD p q},
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) a b →
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) b c →
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) a c :=
    fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2
  have hbase : Relation.EqvGen (RRel (WedgeSys p q hp hq)) (g (p - 1)) (wS p q 0) := by
    have hlt : p - 1 < p := by omega
    have hg : g (p - 1) = wP p q ⟨p - 1, hlt⟩ true := by
      simp [g, hlt]
    rw [hg]
    have hrot := comp_wedge_rot_step p q hp hq (wP p q ⟨p - 1, hlt⟩ true)
    rw [wRotFun_apply_P_true] at hrot
    have hlast : (⟨p - 1, hlt⟩ : Fin p).val + 1 = p := by simp; omega
    rw [dif_pos hlast] at hrot
    exact Relation.EqvGen.trans _ _ _ hrot (comp_wedge_S hp hq 6)
  have hstep : ∀ k, k + 1 < p →
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) (g (k + 1)) (g k) := by
    intro k hlt
    have hupper : g (k + 1) = wP p q ⟨k + 1, hlt⟩ true := by
      simp [g, hlt]
    have hklt : k < p := by omega
    have hlower : g k = wP p q ⟨k, hklt⟩ true := by
      simp [g, hklt]
    rw [hupper, hlower]
    have hrot : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wP p q ⟨k, hklt⟩ true) (wP p q ⟨k + 1, hlt⟩ false) := by
      have h := comp_wedge_rot_step p q hp hq (wP p q ⟨k, hklt⟩ true)
      rw [wRotFun_apply_P_true] at h
      have hnotlast : ¬ (⟨k, hklt⟩ : Fin p).val + 1 = p := by simp; omega
      rw [dif_neg hnotlast] at h
      simpa using h
    have hrev : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wP p q ⟨k + 1, hlt⟩ false) (wP p q ⟨k + 1, hlt⟩ true) := by
      have h := comp_wedge_rev_step p q hp hq (wP p q ⟨k + 1, hlt⟩ false)
      rw [wRevFun_P] at h
      simpa using h
    exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.trans _ _ _ hrot hrev)
  have hchain := down_chain_rel
    (fun a b : WD p q => Relation.EqvGen (RRel (WedgeSys p q hp hq)) a b)
    hsymm htrans hp g (wS p q 0) hstep hbase
  have hi := hchain i.val i.isLt
  simpa [g, i.isLt] using hi

lemma comp_wedge_Qtrue (j : Fin q) :
    Relation.EqvGen (RRel (WedgeSys p q hp hq)) (wQ p q j true) (wS p q 0) := by
  let g : ℕ → WD p q :=
    fun k => if h : k < q then wQ p q ⟨k, h⟩ true else wS p q 0
  have hsymm : ∀ {a b : WD p q},
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) a b →
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) b a :=
    fun h => Relation.EqvGen.symm _ _ h
  have htrans : ∀ {a b c : WD p q},
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) a b →
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) b c →
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) a c :=
    fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2
  have hbase : Relation.EqvGen (RRel (WedgeSys p q hp hq)) (g (q - 1)) (wS p q 0) := by
    have hlt : q - 1 < q := by omega
    have hg : g (q - 1) = wQ p q ⟨q - 1, hlt⟩ true := by
      simp [g, hlt]
    rw [hg]
    have hrot := comp_wedge_rot_step p q hp hq (wQ p q ⟨q - 1, hlt⟩ true)
    rw [wRotFun_apply_Q_true] at hrot
    have hlast : (⟨q - 1, hlt⟩ : Fin q).val + 1 = q := by simp; omega
    rw [dif_pos hlast] at hrot
    exact Relation.EqvGen.trans _ _ _ hrot (comp_wedge_S hp hq 7)
  have hstep : ∀ k, k + 1 < q →
      Relation.EqvGen (RRel (WedgeSys p q hp hq)) (g (k + 1)) (g k) := by
    intro k hlt
    have hupper : g (k + 1) = wQ p q ⟨k + 1, hlt⟩ true := by
      simp [g, hlt]
    have hklt : k < q := by omega
    have hlower : g k = wQ p q ⟨k, hklt⟩ true := by
      simp [g, hklt]
    rw [hupper, hlower]
    have hrot : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wQ p q ⟨k, hklt⟩ true) (wQ p q ⟨k + 1, hlt⟩ false) := by
      have h := comp_wedge_rot_step p q hp hq (wQ p q ⟨k, hklt⟩ true)
      rw [wRotFun_apply_Q_true] at h
      have hnotlast : ¬ (⟨k, hklt⟩ : Fin q).val + 1 = q := by simp; omega
      rw [dif_neg hnotlast] at h
      simpa using h
    have hrev : Relation.EqvGen (RRel (WedgeSys p q hp hq))
        (wQ p q ⟨k + 1, hlt⟩ false) (wQ p q ⟨k + 1, hlt⟩ true) := by
      have h := comp_wedge_rev_step p q hp hq (wQ p q ⟨k + 1, hlt⟩ false)
      rw [wRevFun_Q] at h
      simpa using h
    exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.trans _ _ _ hrot hrev)
  have hchain := down_chain_rel
    (fun a b : WD p q => Relation.EqvGen (RRel (WedgeSys p q hp hq)) a b)
    hsymm htrans hq g (wS p q 0) hstep hbase
  have hi := hchain j.val j.isLt
  simpa [g, j.isLt] using hi

end WedgeCompPQ


section WedgeC2

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma comp_wedge_vRep (k : VIdx p q) :
    Relation.EqvGen (RRel (WedgeSys p q hp hq)) (vRep p q hp hq k) (wS p q 0) := by
  rcases k with k | k
  · fin_cases k
    simp [vRep]
    exact Relation.EqvGen.refl _
  · rcases k with k | k
    · by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by simp [hk])
        rw [hk0]
        simp [vRep]
        exact comp_wedge_S hp hq 4
      · have hkval : k.val ≠ 0 := hk
        simp [vRep, hkval]
        exact comp_wedge_Ptrue hp hq ⟨k.val - 1, by omega⟩
    · by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by simp [hk])
        rw [hk0]
        simp [vRep]
        exact comp_wedge_S hp hq 5
      · have hkval : k.val ≠ 0 := hk
        simp [vRep, hkval]
        exact comp_wedge_Qtrue hp hq ⟨k.val - 1, by omega⟩

lemma comp_wedge_all (x : WD p q) :
    Relation.EqvGen (RRel (WedgeSys p q hp hq)) x (wS p q 0) := by
  have h1 := comp_wedge_of_sameCycle p q hp hq x
    (vRep p q hp hq (vLabel p q x)) (vLabel_same p q hp hq x)
  exact Relation.EqvGen.trans _ _ _ h1
    (comp_wedge_vRep hp hq (vLabel p q x))

lemma Ccount_wedge : Ccount (WedgeSys p q hp hq) = 1 := by
  unfold Ccount
  rw [Fintype.card_eq_one_iff]
  refine ⟨Quotient.mk (compSetoid (WedgeSys p q hp hq)) (wS p q 0), ?_⟩
  intro qx
  induction qx using Quotient.inductionOn with
  | h x =>
    exact Quotient.sound (comp_wedge_all hp hq x)

end WedgeC2


section WedgeF

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma Fcount_wedge_all (x : WD p q) :
    (rface (WedgeSys p q hp hq)).SameCycle x (wS p q 0) := by
  let pF := rface (WedgeSys p q hp hq)
  let T := wS p q 0
  have hsymm : ∀ {a b : WD p q}, pF.SameCycle a b → pF.SameCycle b a :=
    fun h => h.symm
  have htrans : ∀ {a b c : WD p q}, pF.SameCycle a b → pF.SameCycle b c → pF.SameCycle a c :=
    fun h1 h2 => h1.trans h2
  -- P false chain
  let gPf : ℕ → WD p q :=
    fun k => if h : k < p then wP p q ⟨k, h⟩ false else wS p q 0
  have hbasePf : pF.SameCycle (gPf 0) T := by
    have hg : gPf 0 = wP p q ⟨0, hp⟩ false := by simp [gPf, hp]
    rw [hg]
    exact (sc_of_rot pF (rface_wedge_S0 (p := p) (q := q) hp hq)).symm
  have hstepPf : ∀ k, k + 1 < p → pF.SameCycle (gPf (k + 1)) (gPf k) := by
    intro k hlt
    have hk : k < p := by omega
    have hgu : gPf (k + 1) = wP p q ⟨k + 1, hlt⟩ false := by simp [gPf, hlt]
    have hgl : gPf k = wP p q ⟨k, hk⟩ false := by simp [gPf, hk]
    rw [hgu, hgl]
    have h := rface_wedge_P_false (p := p) (q := q) hp hq ⟨k, hk⟩
    have hnot : ¬ (⟨k, hk⟩ : Fin p).val + 1 = p := by simp; omega
    rw [dif_neg hnot] at h
    exact (sc_of_rot pF h).symm
  have hchainPf := up_chain_rel (fun a b : WD p q => pF.SameCycle a b)
    htrans hp gPf T hstepPf hbasePf
  have hPf : ∀ i : Fin p, pF.SameCycle (wP p q i false) T := by
    intro i
    have hi := hchainPf i.val i.isLt
    simpa [gPf, i.isLt] using hi
  -- S6
  have hS6 : pF.SameCycle (wS p q 6) T := by
    have hlasti : (⟨p - 1, by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ := rfl
    have h := rface_wedge_P_false (p := p) (q := q) hp hq ⟨p - 1, by omega⟩
    have hlast : (⟨p - 1, by omega⟩ : Fin p).val + 1 = p := by simp; omega
    rw [dif_pos hlast] at h
    have hsc : pF.SameCycle (wP p q ⟨p - 1, by omega⟩ false) (wS p q 6) :=
      sc_of_rot pF h
    exact hsc.symm.trans (hPf ⟨p - 1, by omega⟩)
  -- S3
  have hS3 : pF.SameCycle (wS p q 3) T := by
    have hsc : pF.SameCycle (wS p q 6) (wS p q 3) :=
      sc_of_rot pF (rface_wedge_S6 (p := p) (q := q) hp hq)
    exact hsc.symm.trans hS6
  -- Q true top
  have hQtop : pF.SameCycle (wQ p q ⟨q - 1, by omega⟩ true) T := by
    have h := rface_wedge_S3 (p := p) (q := q) hp hq
    have hsc : pF.SameCycle (wS p q 3) (wQ p q ⟨q - 1, by omega⟩ true) :=
      sc_of_rot pF h
    exact hsc.symm.trans hS3
  -- Q true chain
  let gQt : ℕ → WD p q :=
    fun k => if h : k < q then wQ p q ⟨k, h⟩ true else wS p q 0
  have hstepQt : ∀ k, k + 1 < q → pF.SameCycle (gQt (k + 1)) (gQt k) := by
    intro k hlt
    have hk : k < q := by omega
    have hgu : gQt (k + 1) = wQ p q ⟨k + 1, hlt⟩ true := by simp [gQt, hlt]
    have hgl : gQt k = wQ p q ⟨k, hk⟩ true := by simp [gQt, hk]
    rw [hgu, hgl]
    have h := rface_wedge_Q_true (p := p) (q := q) hp hq ⟨k + 1, hlt⟩
    have hne : (⟨k + 1, hlt⟩ : Fin q).val ≠ 0 := by simp
    rw [dif_neg hne] at h
    -- h : pF (Q (k+1) true) = Q ((k+1)-1) true, which is Q k true
    have hfin : (⟨(⟨k + 1, hlt⟩ : Fin q).val - 1, by omega⟩ : Fin q) = ⟨k, hk⟩ := by
      apply Fin.ext; simp
    rw [hfin] at h
    exact sc_of_rot pF h
  have hchainQt := down_chain_rel (fun a b : WD p q => pF.SameCycle a b)
    hsymm htrans hq gQt T hstepQt (by
      have hlth : q - 1 < q := by omega
      have hg : gQt (q - 1) = wQ p q ⟨q - 1, hlth⟩ true := by simp [gQt, hlth]
      rw [hg]
      have hfin : (⟨q - 1, hlth⟩ : Fin q) = ⟨q - 1, by omega⟩ := rfl
      rw [hfin]
      exact hQtop)
  have hQt : ∀ j : Fin q, pF.SameCycle (wQ p q j true) T := by
    intro j
    have hj := hchainQt j.val j.isLt
    simpa [gQt, j.isLt] using hj
  -- S5
  have hS5 : pF.SameCycle (wS p q 5) T := by
    have h := rface_wedge_Q_true (p := p) (q := q) hp hq ⟨0, hq⟩
    have h0 : (⟨0, hq⟩ : Fin q).val = 0 := rfl
    rw [dif_pos h0] at h
    have hsc : pF.SameCycle (wQ p q ⟨0, hq⟩ true) (wS p q 5) := sc_of_rot pF h
    exact hsc.symm.trans (hQt ⟨0, hq⟩)
  -- S2
  have hS2 : pF.SameCycle (wS p q 2) T := by
    have hsc : pF.SameCycle (wS p q 5) (wS p q 2) :=
      sc_of_rot pF (rface_wedge_S5 (p := p) (q := q) hp hq)
    exact hsc.symm.trans hS5
  -- P true top
  have hPtop : pF.SameCycle (wP p q ⟨p - 1, by omega⟩ true) T := by
    have h := rface_wedge_S2 (p := p) (q := q) hp hq
    have hsc : pF.SameCycle (wS p q 2) (wP p q ⟨p - 1, by omega⟩ true) :=
      sc_of_rot pF h
    exact hsc.symm.trans hS2
  -- P true chain
  let gPt : ℕ → WD p q :=
    fun k => if h : k < p then wP p q ⟨k, h⟩ true else wS p q 0
  have hstepPt : ∀ k, k + 1 < p → pF.SameCycle (gPt (k + 1)) (gPt k) := by
    intro k hlt
    have hk : k < p := by omega
    have hgu : gPt (k + 1) = wP p q ⟨k + 1, hlt⟩ true := by simp [gPt, hlt]
    have hgl : gPt k = wP p q ⟨k, hk⟩ true := by simp [gPt, hk]
    rw [hgu, hgl]
    have h := rface_wedge_P_true (p := p) (q := q) hp hq ⟨k + 1, hlt⟩
    have hne : (⟨k + 1, hlt⟩ : Fin p).val ≠ 0 := by simp
    rw [dif_neg hne] at h
    have hfin : (⟨(⟨k + 1, hlt⟩ : Fin p).val - 1, by omega⟩ : Fin p) = ⟨k, hk⟩ := by
      apply Fin.ext; simp
    rw [hfin] at h
    exact sc_of_rot pF h
  have hchainPt := down_chain_rel (fun a b : WD p q => pF.SameCycle a b)
    hsymm htrans hp gPt T hstepPt (by
      have hlth : p - 1 < p := by omega
      have hg : gPt (p - 1) = wP p q ⟨p - 1, hlth⟩ true := by simp [gPt, hlth]
      rw [hg]
      have hfin : (⟨p - 1, hlth⟩ : Fin p) = ⟨p - 1, by omega⟩ := rfl
      rw [hfin]
      exact hPtop)
  have hPt : ∀ i : Fin p, pF.SameCycle (wP p q i true) T := by
    intro i
    have hi := hchainPt i.val i.isLt
    simpa [gPt, i.isLt] using hi
  -- S4
  have hS4 : pF.SameCycle (wS p q 4) T := by
    have h := rface_wedge_P_true (p := p) (q := q) hp hq ⟨0, hp⟩
    have h0 : (⟨0, hp⟩ : Fin p).val = 0 := rfl
    rw [dif_pos h0] at h
    have hsc : pF.SameCycle (wP p q ⟨0, hp⟩ true) (wS p q 4) := sc_of_rot pF h
    exact hsc.symm.trans (hPt ⟨0, hp⟩)
  -- S1
  have hS1 : pF.SameCycle (wS p q 1) T := by
    have hsc : pF.SameCycle (wS p q 4) (wS p q 1) :=
      sc_of_rot pF (rface_wedge_S4 (p := p) (q := q) hp hq)
    exact hsc.symm.trans hS4
  -- Q false base and chain
  have hQ0f : pF.SameCycle (wQ p q ⟨0, hq⟩ false) T := by
    have h := rface_wedge_S1 (p := p) (q := q) hp hq
    have hsc : pF.SameCycle (wS p q 1) (wQ p q ⟨0, hq⟩ false) := sc_of_rot pF h
    exact hsc.symm.trans hS1
  let gQf : ℕ → WD p q :=
    fun k => if h : k < q then wQ p q ⟨k, h⟩ false else wS p q 0
  have hstepQf : ∀ k, k + 1 < q → pF.SameCycle (gQf (k + 1)) (gQf k) := by
    intro k hlt
    have hk : k < q := by omega
    have hgu : gQf (k + 1) = wQ p q ⟨k + 1, hlt⟩ false := by simp [gQf, hlt]
    have hgl : gQf k = wQ p q ⟨k, hk⟩ false := by simp [gQf, hk]
    rw [hgu, hgl]
    have h := rface_wedge_Q_false (p := p) (q := q) hp hq ⟨k, hk⟩
    have hnot : ¬ (⟨k, hk⟩ : Fin q).val + 1 = q := by simp; omega
    rw [dif_neg hnot] at h
    exact (sc_of_rot pF h).symm
  have hchainQf := up_chain_rel (fun a b : WD p q => pF.SameCycle a b)
    htrans hq gQf T hstepQf (by
      have hg : gQf 0 = wQ p q ⟨0, hq⟩ false := by simp [gQf, hq]
      rw [hg]
      exact hQ0f)
  have hQf : ∀ j : Fin q, pF.SameCycle (wQ p q j false) T := by
    intro j
    have hj := hchainQf j.val j.isLt
    simpa [gQf, j.isLt] using hj
  -- S7 and S0, then all spokes
  have hS7 : pF.SameCycle (wS p q 7) T :=
    sc_of_rot pF (rface_wedge_S7 (p := p) (q := q) hp hq)
  have hSall : ∀ i : Fin 8, pF.SameCycle (wS p q i) T := by
    intro i
    fin_cases i
    · change pF.SameCycle T T
      exact Equiv.Perm.SameCycle.refl pF T
    · exact hS1
    · exact hS2
    · exact hS3
    · exact hS4
    · exact hS5
    · exact hS6
    · exact hS7
  rcases x with i | s
  · exact hSall i
  · rcases s with ⟨i, b⟩ | ⟨j, b⟩
    · cases b
      · exact hPf i
      · exact hPt i
    · cases b
      · exact hQf j
      · exact hQt j

lemma Fcount_wedge : Fcount (WedgeSys p q hp hq) = 1 := by
  unfold Fcount
  exact orbCount_eq_one_of_label (rface (WedgeSys p q hp hq)) (wS p q 0)
    (Fcount_wedge_all hp hq)

end WedgeF


section WedgeG

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

lemma card_WD : Fintype.card (WD p q) = 2 * (p + q + 4) := by
  dsimp [WD]
  simp
  ring

lemma twiceG_wedge : twiceG (WedgeSys p q hp hq) = 2 := by
  unfold twiceG
  have hcard : Fintype.card (WedgeSys p q hp hq).D = 2 * (p + q + 4) := by
    change Fintype.card (WD p q) = 2 * (p + q + 4)
    exact card_WD
  have hdivZ : (((2 * (p + q + 4) : ℕ) : ℤ)) / 2 = (p + q + 4 : ℤ) := by
    push_cast
    omega
  rw [hcard, hdivZ, Vcount_wedge hp hq, Fcount_wedge hp hq, Ccount_wedge hp hq]
  omega

end WedgeG


section H1Aux

open OMA.S_arxiv_2504_08327

def cutGraph {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin 4 ↪ Fin n) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ s(a, b) ≠ s(v 0, v 2) ∧ s(a, b) ≠ s(v 1, v 3)
  symm := ⟨fun a b h => by
    refine ⟨h.1.symm, ?_, ?_⟩
    · intro hh; apply h.2.1; rwa [Sym2.eq_swap]
    · intro hh; apply h.2.2; rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

lemma H1_case1 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin 4 ↪ Fin n)
    (U : Set (Fin n)) (hv0 : v 0 ∈ U) (hv1 : v 1 ∉ U)
    (hv2 : v 2 ∈ U) (hv3 : v 3 ∉ U)
    (hnot : ¬ ((cutGraph G v).induce U).Reachable
      (⟨v 0, hv0⟩ : {x : Fin n // x ∈ U}) ⟨v 2, hv2⟩) :
    ∃ S : Set (Fin n), v 0 ∉ S ∧ v 1 ∉ S ∧
      ((v 2 ∈ S ∧ v 3 ∉ S) ∨ (v 2 ∉ S ∧ v 3 ∈ S)) ∧
      ∀ a b, G.Adj a b → s(a, b) ≠ s(v 0, v 2) → s(a, b) ≠ s(v 1, v 3) →
        (a ∈ U ↔ b ∈ U) → (a ∈ S ↔ b ∈ S) := by
  classical
  let S : Set (Fin n) := {x | ∃ hx : x ∈ U,
      ((cutGraph G v).induce U).Reachable ⟨v 2, hv2⟩ ⟨x, hx⟩}
  refine ⟨S, ?_, ?_, Or.inl ⟨?_, ?_⟩, ?_⟩
  · intro hS
    rcases hS with ⟨hx, hreach⟩
    apply hnot
    have h' : ((cutGraph G v).induce U).Reachable
        (⟨v 0, hv0⟩ : {x : Fin n // x ∈ U}) ⟨v 2, hv2⟩ := by
      have h2 := hreach.symm
      simpa using h2
    exact h'
  · intro hS
    rcases hS with ⟨hx, _⟩
    exact hv1 hx
  · exact ⟨hv2, SimpleGraph.Reachable.refl _⟩
  · intro hS
    rcases hS with ⟨hx, _⟩
    exact hv3 hx
  · intro a b hadj h02 h13 hU
    constructor
    · intro haS
      rcases haS with ⟨haU, hreach_a⟩
      have hbU : b ∈ U := hU.mp haU
      refine ⟨hbU, ?_⟩
      have hadj' : (cutGraph G v).Adj a b := ⟨hadj, h02, h13⟩
      have hstep : ((cutGraph G v).induce U).Adj ⟨a, haU⟩ ⟨b, hbU⟩ := hadj'
      exact hreach_a.trans hstep.reachable
    · intro hbS
      rcases hbS with ⟨hbU, hreach_b⟩
      have haU : a ∈ U := hU.mpr hbU
      refine ⟨haU, ?_⟩
      have hadj' : (cutGraph G v).Adj a b := ⟨hadj, h02, h13⟩
      have hstep : ((cutGraph G v).induce U).Adj ⟨a, haU⟩ ⟨b, hbU⟩ := hadj'
      exact hreach_b.trans hstep.symm.reachable

lemma H1_case2 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin 4 ↪ Fin n)
    (U : Set (Fin n)) (hv0 : v 0 ∈ U) (hv1 : v 1 ∉ U)
    (hv2 : v 2 ∈ U) (hv3 : v 3 ∉ U)
    (hnot : ¬ ((cutGraph G v).induce Uᶜ).Reachable
      (⟨v 1, hv1⟩ : {x : Fin n // x ∈ Uᶜ}) ⟨v 3, hv3⟩) :
    ∃ S : Set (Fin n), v 0 ∉ S ∧ v 1 ∉ S ∧
      ((v 2 ∈ S ∧ v 3 ∉ S) ∨ (v 2 ∉ S ∧ v 3 ∈ S)) ∧
      ∀ a b, G.Adj a b → s(a, b) ≠ s(v 0, v 2) → s(a, b) ≠ s(v 1, v 3) →
        (a ∈ U ↔ b ∈ U) → (a ∈ S ↔ b ∈ S) := by
  classical
  let S : Set (Fin n) := {x | ∃ hx : x ∈ Uᶜ,
      ((cutGraph G v).induce Uᶜ).Reachable ⟨v 3, hv3⟩ ⟨x, hx⟩}
  refine ⟨S, ?_, ?_, Or.inr ⟨?_, ?_⟩, ?_⟩
  · intro hS
    rcases hS with ⟨hx, _⟩
    exact hx hv0
  · intro hS
    rcases hS with ⟨hx, hreach⟩
    apply hnot
    have h2 := hreach.symm
    simpa using h2
  · intro hS
    rcases hS with ⟨hx, _⟩
    exact hx hv2
  · exact ⟨hv3, SimpleGraph.Reachable.refl _⟩
  · intro a b hadj h02 h13 hU
    constructor
    · intro haS
      rcases haS with ⟨haUc, hreach_a⟩
      have hbUc : b ∈ Uᶜ := by
        intro hbU
        exact haUc (hU.mpr hbU)
      refine ⟨hbUc, ?_⟩
      have hadj' : (cutGraph G v).Adj a b := ⟨hadj, h02, h13⟩
      have hstep : ((cutGraph G v).induce Uᶜ).Adj ⟨a, haUc⟩ ⟨b, hbUc⟩ := hadj'
      exact hreach_a.trans hstep.reachable
    · intro hbS
      rcases hbS with ⟨hbUc, hreach_b⟩
      have haUc : a ∈ Uᶜ := by
        intro haU
        exact hbUc (hU.mp haU)
      refine ⟨haUc, ?_⟩
      have hadj' : (cutGraph G v).Adj a b := ⟨hadj, h02, h13⟩
      have hstep : ((cutGraph G v).induce Uᶜ).Adj ⟨a, haUc⟩ ⟨b, hbUc⟩ := hadj'
      exact hreach_b.trans hstep.symm.reachable

end H1Aux


section WalkAux

variable {V : Type}

lemma walk_dart_fst_eq {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i : Fin p.darts.length) :
    (p.darts.get i).fst = p.support[i.val]'(by
      have hi := i.isLt
      have hlen := SimpleGraph.Walk.length_darts p
      have hsp := SimpleGraph.Walk.length_support p
      omega) := by
  have h := SimpleGraph.Walk.fst_darts_getElem (p := p) (i := i.val) i.isLt
  have hget : p.darts.get i = p.darts[i.val]'i.isLt := rfl
  rw [hget, h]
  simp

lemma walk_dart_snd_eq {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (i : Fin p.darts.length) :
    (p.darts.get i).snd = p.support[i.val + 1]'(by
      have hi := i.isLt
      have hlen := SimpleGraph.Walk.length_darts p
      have hsp := SimpleGraph.Walk.length_support p
      omega) := by
  have h := SimpleGraph.Walk.snd_darts_getElem (p := p) (i := i.val) i.isLt
  have hget : p.darts.get i = p.darts[i.val]'i.isLt := rfl
  rw [hget, h]
  simp

lemma walk_support_length_eq {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.length = p.darts.length + 1 := by
  rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_darts]

lemma path_darts_no_reverse {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.support.Nodup) (i j : Fin p.darts.length) :
    p.darts.get i ≠ (p.darts.get j).symm := by
  intro h
  have hfst : (p.darts.get i).fst = (p.darts.get j).snd := by
    have := congrArg (fun d : G.Dart => d.fst) h
    simpa [SimpleGraph.Dart.symm] using this
  have hsnd : (p.darts.get i).snd = (p.darts.get j).fst := by
    have := congrArg (fun d : G.Dart => d.snd) h
    simpa [SimpleGraph.Dart.symm] using this
  rw [walk_dart_fst_eq p i, walk_dart_snd_eq p j] at hfst
  rw [walk_dart_snd_eq p i, walk_dart_fst_eq p j] at hsnd
  have hlen : p.darts.length = p.length := SimpleGraph.Walk.length_darts p
  have hsp : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hi : i.val < p.support.length := by omega
  have hj1 : j.val + 1 < p.support.length := by omega
  have hi1 : i.val + 1 < p.support.length := by omega
  have hj : j.val < p.support.length := by omega
  have h1 : i.val = j.val + 1 :=
    (hp.getElem_inj_iff (i := i.val) (j := j.val + 1)).mp hfst
  have h2 : i.val + 1 = j.val :=
    (hp.getElem_inj_iff (i := i.val + 1) (j := j.val)).mp hsnd
  omega

end WalkAux


section WedgeDart

noncomputable def wedgeDart {V : Type} {H : SimpleGraph V}
    {a b c d : V} (e : Fin 4 → H.Dart) (P : H.Walk a b) (Q : H.Walk c d) :
    WD P.darts.length Q.darts.length → H.Dart
  | Sum.inl i =>
      if h : i.val < 4 then e ⟨i.val, h⟩
      else (e ⟨i.val - 4, by omega⟩).symm
  | Sum.inr (Sum.inl (i, b)) =>
      if b then (P.darts.get ⟨i.val, i.isLt⟩).symm
      else P.darts.get ⟨i.val, i.isLt⟩
  | Sum.inr (Sum.inr (j, b)) =>
      if b then (Q.darts.get ⟨j.val, j.isLt⟩).symm
      else Q.darts.get ⟨j.val, j.isLt⟩

lemma wedgeDart_wRevFun {V : Type} {H : SimpleGraph V}
    {a b c d : V} (e : Fin 4 → H.Dart) (P : H.Walk a b) (Q : H.Walk c d)
    (x : WD P.darts.length Q.darts.length) :
    wedgeDart e P Q (wRevFun P.darts.length Q.darts.length x) =
      (wedgeDart e P Q x).symm := by
  rcases x with i | s
  · by_cases h : i.val < 4
    · simp [wRevFun, wedgeDart, h]
    · have h2 : (⟨i.val - 4, by omega⟩ : Fin 8).val < 4 := by simp; omega
      simp [wRevFun, wedgeDart, h, h2]
  · rcases s with ⟨i, b⟩ | ⟨j, b⟩
    · cases b <;> simp [wRevFun, wedgeDart]
    · cases b <;> simp [wRevFun, wedgeDart]

end WedgeDart


section WedgeDartInj

lemma wedgeDart_inj {n : ℕ} {H : SimpleGraph (Option (Fin n))}
    (v : Fin 4 ↪ Fin n) (U : Set (Fin n))
    (e : Fin 4 → H.Dart)
    (he : ∀ i, (e i).fst = none ∧ (e i).snd = some (v i))
    (P : H.Walk (some (v 0)) (some (v 2)))
    (Q : H.Walk (some (v 1)) (some (v 3)))
    (hPpath : P.IsPath) (hQpath : Q.IsPath)
    (hPmem : ∀ z, z ∈ P.support → ∃ a, a ∈ U ∧ z = some a)
    (hQmem : ∀ z, z ∈ Q.support → ∃ b, b ∉ U ∧ z = some b) :
    Function.Injective (wedgeDart e P Q) := by
  have hPnd : P.darts.Nodup :=
    SimpleGraph.Walk.darts_nodup_of_support_nodup hPpath.support_nodup
  have hQnd : Q.darts.Nodup :=
    SimpleGraph.Walk.darts_nodup_of_support_nodup hQpath.support_nodup
  have hPcomp : ∀ (i : Fin P.darts.length) (b : Bool),
      ∃ a1 a2, a1 ∈ U ∧ a2 ∈ U ∧
        (if b then (P.darts.get i).symm else P.darts.get i).fst = some a1 ∧
        (if b then (P.darts.get i).symm else P.darts.get i).snd = some a2 := by
    intro i b
    have hi1 : i.val + 1 < P.support.length := by
      have := i.isLt
      have hlen := SimpleGraph.Walk.length_darts P
      have hsp := SimpleGraph.Walk.length_support P
      omega
    have hi0 : i.val < P.support.length := by omega
    rcases hPmem _ (List.getElem_mem hi0) with ⟨a0, ha0, hs0⟩
    rcases hPmem _ (List.getElem_mem hi1) with ⟨a1, ha1, hs1⟩
    have hf := walk_dart_fst_eq P i
    have hs := walk_dart_snd_eq P i
    cases b
    · refine ⟨a0, a1, ha0, ha1, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hf, hs0]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs, hs1]
    · refine ⟨a1, a0, ha1, ha0, ?_, ?_⟩
      · simp [SimpleGraph.Dart.symm, hs, hs1]
      · simp [SimpleGraph.Dart.symm, hf, hs0]
  have hQcomp : ∀ (j : Fin Q.darts.length) (b : Bool),
      ∃ b1 b2, b1 ∉ U ∧ b2 ∉ U ∧
        (if b then (Q.darts.get j).symm else Q.darts.get j).fst = some b1 ∧
        (if b then (Q.darts.get j).symm else Q.darts.get j).snd = some b2 := by
    intro j b
    have hj1 : j.val + 1 < Q.support.length := by
      have := j.isLt
      have hlen := SimpleGraph.Walk.length_darts Q
      have hsp := SimpleGraph.Walk.length_support Q
      omega
    have hj0 : j.val < Q.support.length := by omega
    rcases hQmem _ (List.getElem_mem hj0) with ⟨b0, hb0, hs0⟩
    rcases hQmem _ (List.getElem_mem hj1) with ⟨b1, hb1, hs1⟩
    have hf := walk_dart_fst_eq Q j
    have hs := walk_dart_snd_eq Q j
    cases b
    · refine ⟨b0, b1, hb0, hb1, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hf, hs0]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs, hs1]
    · refine ⟨b1, b0, hb1, hb0, ?_, ?_⟩
      · simp [SimpleGraph.Dart.symm, hs, hs1]
      · simp [SimpleGraph.Dart.symm, hf, hs0]
  intro x y hxy
  rcases x with i | s
  · rcases y with j | t
    · -- spoke vs spoke
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
      · have heq : e ⟨i.val, hi⟩ = e ⟨j.val, hj⟩ := by
          simpa [wedgeDart, hi, hj] using hxy
        have hsnd := congrArg (fun d : H.Dart => d.snd) heq
        rw [(he ⟨i.val, hi⟩).2, (he ⟨j.val, hj⟩).2] at hsnd
        have hv : v ⟨i.val, hi⟩ = v ⟨j.val, hj⟩ := Option.some.inj hsnd
        have hfin : (⟨i.val, hi⟩ : Fin 4) = ⟨j.val, hj⟩ := v.injective hv
        have hv8 : i.val = j.val := congrArg (fun x : Fin 4 => x.val) hfin
        exact congrArg Sum.inl (Fin.ext hv8)
      · have hfst := congrArg (fun d : H.Dart => d.fst) hxy
        have h1 : (wedgeDart e P Q (Sum.inl i)).fst = none := by
          simp [wedgeDart, hi, he]
        have h2 : (wedgeDart e P Q (Sum.inl j)).fst = some (v ⟨j.val - 4, by omega⟩) := by
          simp [wedgeDart, hj, SimpleGraph.Dart.symm, he]
        rw [h1, h2] at hfst
        simp at hfst
      · have hfst := congrArg (fun d : H.Dart => d.fst) hxy
        have h1 : (wedgeDart e P Q (Sum.inl i)).fst = some (v ⟨i.val - 4, by omega⟩) := by
          simp [wedgeDart, hi, SimpleGraph.Dart.symm, he]
        have h2 : (wedgeDart e P Q (Sum.inl j)).fst = none := by
          simp [wedgeDart, hj, he]
        rw [h1, h2] at hfst
        simp at hfst
      · have heq : (e ⟨i.val - 4, by omega⟩).symm =
            (e ⟨j.val - 4, by omega⟩).symm := by
          simpa [wedgeDart, hi, hj] using hxy
        have heq2 : e ⟨i.val - 4, by omega⟩ = e ⟨j.val - 4, by omega⟩ := by
          simpa using congrArg (fun d : H.Dart => d.symm) heq
        have hsnd := congrArg (fun d : H.Dart => d.snd) heq2
        rw [(he ⟨i.val - 4, by omega⟩).2, (he ⟨j.val - 4, by omega⟩).2] at hsnd
        have hv : v ⟨i.val - 4, by omega⟩ = v ⟨j.val - 4, by omega⟩ :=
          Option.some.inj hsnd
        have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨j.val - 4, by omega⟩ :=
          v.injective hv
        have hval := congrArg Fin.val hfin
        simp at hval
        have hv8 : i.val = j.val := by omega
        exact congrArg Sum.inl (Fin.ext hv8)
    · rcases t with tP | tQ
      · rcases tP with ⟨j, b⟩
        rcases hPcomp j b with ⟨a1, a2, ha1, ha2, hf, hs⟩
        have hPf : (wedgeDart e P Q (Sum.inr (Sum.inl (j, b)))).fst = some a1 := by
          simpa [wedgeDart] using hf
        have hPs : (wedgeDart e P Q (Sum.inr (Sum.inl (j, b)))).snd = some a2 := by
          simpa [wedgeDart] using hs
        by_cases hi : i.val < 4
        · have hSf : (wedgeDart e P Q (Sum.inl i)).fst = none := by
            simp [wedgeDart, hi, he]
          have hfst := congrArg (fun d : H.Dart => d.fst) hxy
          rw [hSf, hPf] at hfst
          simp at hfst
        · have hSs : (wedgeDart e P Q (Sum.inl i)).snd = none := by
            simp [wedgeDart, hi, SimpleGraph.Dart.symm, he]
          have hsnd := congrArg (fun d : H.Dart => d.snd) hxy
          rw [hSs, hPs] at hsnd
          simp at hsnd
      · rcases tQ with ⟨j, b⟩
        rcases hQcomp j b with ⟨b1, b2, hb1, hb2, hf, hs⟩
        have hQf : (wedgeDart e P Q (Sum.inr (Sum.inr (j, b)))).fst = some b1 := by
          simpa [wedgeDart] using hf
        have hQs : (wedgeDart e P Q (Sum.inr (Sum.inr (j, b)))).snd = some b2 := by
          simpa [wedgeDart] using hs
        by_cases hi : i.val < 4
        · have hSf : (wedgeDart e P Q (Sum.inl i)).fst = none := by
            simp [wedgeDart, hi, he]
          have hfst := congrArg (fun d : H.Dart => d.fst) hxy
          rw [hSf, hQf] at hfst
          simp at hfst
        · have hSs : (wedgeDart e P Q (Sum.inl i)).snd = none := by
            simp [wedgeDart, hi, SimpleGraph.Dart.symm, he]
          have hsnd := congrArg (fun d : H.Dart => d.snd) hxy
          rw [hSs, hQs] at hsnd
          simp at hsnd
  · rcases s with sP | sQ
    · rcases sP with ⟨i, bi⟩
      rcases y with j | t
      · -- P vs spoke
        rcases hPcomp i bi with ⟨a1, a2, ha1, ha2, hf, hs⟩
        have hPf : (wedgeDart e P Q (Sum.inr (Sum.inl (i, bi)))).fst = some a1 := by
          simpa [wedgeDart] using hf
        have hPs : (wedgeDart e P Q (Sum.inr (Sum.inl (i, bi)))).snd = some a2 := by
          simpa [wedgeDart] using hs
        by_cases hj : j.val < 4
        · have hSf : (wedgeDart e P Q (Sum.inl j)).fst = none := by
            simp [wedgeDart, hj, he]
          have hfst := congrArg (fun d : H.Dart => d.fst) hxy
          rw [hPf, hSf] at hfst
          simp at hfst
        · have hSs : (wedgeDart e P Q (Sum.inl j)).snd = none := by
            simp [wedgeDart, hj, SimpleGraph.Dart.symm, he]
          have hsnd := congrArg (fun d : H.Dart => d.snd) hxy
          rw [hPs, hSs] at hsnd
          simp at hsnd
      · rcases t with tP | tQ
        · -- P vs P
          rcases tP with ⟨j, bj⟩
          cases bi <;> cases bj
          · simp only [wedgeDart, Bool.false_eq_true, ↓reduceIte] at hxy
            have hidx : (⟨i.val, i.isLt⟩ : Fin P.darts.length) = ⟨j.val, j.isLt⟩ :=
              hPnd.get_inj_iff.mp hxy
            have hij : i = j := by
              apply Fin.ext
              exact congrArg Fin.val hidx
            exact congrArg (fun z : Fin P.darts.length => Sum.inr (Sum.inl (z, false))) hij
          · simp only [wedgeDart, Bool.false_eq_true, ↓reduceIte, if_true] at hxy
            exact absurd hxy (path_darts_no_reverse P hPpath.support_nodup
              ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩)
          · simp only [wedgeDart, Bool.false_eq_true, ↓reduceIte, if_true] at hxy
            exact absurd hxy.symm (path_darts_no_reverse P hPpath.support_nodup
              ⟨j.val, j.isLt⟩ ⟨i.val, i.isLt⟩)
          · simp only [wedgeDart, if_true] at hxy
            have h2 : P.darts.get ⟨i.val, i.isLt⟩ = P.darts.get ⟨j.val, j.isLt⟩ := by
              simpa using congrArg (fun d : H.Dart => d.symm) hxy
            have hidx : (⟨i.val, i.isLt⟩ : Fin P.darts.length) = ⟨j.val, j.isLt⟩ :=
              hPnd.get_inj_iff.mp h2
            have hij : i = j := by
              apply Fin.ext
              exact congrArg Fin.val hidx
            exact congrArg (fun z : Fin P.darts.length => Sum.inr (Sum.inl (z, true))) hij
        · -- P vs Q
          rcases tQ with ⟨j, bj⟩
          rcases hPcomp i bi with ⟨a1, a2, ha1, ha2, hpf, hps⟩
          rcases hQcomp j bj with ⟨b1, b2, hb1, hb2, hqf, hqs⟩
          have hpf' : (wedgeDart e P Q (Sum.inr (Sum.inl (i, bi)))).fst = some a1 := by
            simpa [wedgeDart] using hpf
          have hqf' : (wedgeDart e P Q (Sum.inr (Sum.inr (j, bj)))).fst = some b1 := by
            simpa [wedgeDart] using hqf
          have hfst := congrArg (fun d : H.Dart => d.fst) hxy
          rw [hpf', hqf'] at hfst
          have hab : a1 = b1 := Option.some.inj hfst
          exact absurd (hab ▸ ha1) hb1
    · rcases sQ with ⟨i, bi⟩
      rcases y with j | t
      · -- Q vs spoke
        rcases hQcomp i bi with ⟨b1, b2, hb1, hb2, hf, hs⟩
        have hQf : (wedgeDart e P Q (Sum.inr (Sum.inr (i, bi)))).fst = some b1 := by
          simpa [wedgeDart] using hf
        have hQs : (wedgeDart e P Q (Sum.inr (Sum.inr (i, bi)))).snd = some b2 := by
          simpa [wedgeDart] using hs
        by_cases hj : j.val < 4
        · have hSf : (wedgeDart e P Q (Sum.inl j)).fst = none := by
            simp [wedgeDart, hj, he]
          have hfst := congrArg (fun d : H.Dart => d.fst) hxy
          rw [hQf, hSf] at hfst
          simp at hfst
        · have hSs : (wedgeDart e P Q (Sum.inl j)).snd = none := by
            simp [wedgeDart, hj, SimpleGraph.Dart.symm, he]
          have hsnd := congrArg (fun d : H.Dart => d.snd) hxy
          rw [hQs, hSs] at hsnd
          simp at hsnd
      · rcases t with tP | tQ
        · -- Q vs P
          rcases tP with ⟨j, bj⟩
          rcases hPcomp j bj with ⟨a1, a2, ha1, ha2, hpf, hps⟩
          rcases hQcomp i bi with ⟨b1, b2, hb1, hb2, hqf, hqs⟩
          have hpf' : (wedgeDart e P Q (Sum.inr (Sum.inl (j, bj)))).fst = some a1 := by
            simpa [wedgeDart] using hpf
          have hqf' : (wedgeDart e P Q (Sum.inr (Sum.inr (i, bi)))).fst = some b1 := by
            simpa [wedgeDart] using hqf
          have hfst := congrArg (fun d : H.Dart => d.fst) hxy
          rw [hqf', hpf'] at hfst
          have hab : b1 = a1 := Option.some.inj hfst
          exfalso
          exact (hab ▸ hb1) ha1
        · -- Q vs Q
          rcases tQ with ⟨j, bj⟩
          cases bi <;> cases bj
          · simp only [wedgeDart, Bool.false_eq_true, ↓reduceIte] at hxy
            have hidx : (⟨i.val, i.isLt⟩ : Fin Q.darts.length) = ⟨j.val, j.isLt⟩ :=
              hQnd.get_inj_iff.mp hxy
            have hij : i = j := by
              apply Fin.ext
              exact congrArg Fin.val hidx
            exact congrArg (fun z : Fin Q.darts.length => Sum.inr (Sum.inr (z, false))) hij
          · simp only [wedgeDart, Bool.false_eq_true, ↓reduceIte, if_true] at hxy
            exact absurd hxy (path_darts_no_reverse Q hQpath.support_nodup
              ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩)
          · simp only [wedgeDart, Bool.false_eq_true, ↓reduceIte, if_true] at hxy
            exact absurd hxy.symm (path_darts_no_reverse Q hQpath.support_nodup
              ⟨j.val, j.isLt⟩ ⟨i.val, i.isLt⟩)
          · simp only [wedgeDart, if_true] at hxy
            have h2 : Q.darts.get ⟨i.val, i.isLt⟩ = Q.darts.get ⟨j.val, j.isLt⟩ := by
              simpa using congrArg (fun d : H.Dart => d.symm) hxy
            have hidx : (⟨i.val, i.isLt⟩ : Fin Q.darts.length) = ⟨j.val, j.isLt⟩ :=
              hQnd.get_inj_iff.mp h2
            have hij : i = j := by
              apply Fin.ext
              exact congrArg Fin.val hidx
            exact congrArg (fun z : Fin Q.darts.length => Sum.inr (Sum.inr (z, true))) hij

end WedgeDartInj


section FrTwo

lemma frPerm_apply_of_two {α : Type} [Fintype α] (p : Equiv.Perm α) (T : Set α)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hsame : p.SameCycle x y)
    (honly : ∀ z, z ∈ T → p.SameCycle x z → z = x ∨ z = y) :
    ((frPerm p T ⟨x, hx⟩ : {z : α // z ∈ T}) : α) = y := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (p ^ n) x = y := by
    obtain ⟨n, hn⟩ := hsame.exists_nat_pow_eq
    by_cases hn0 : n = 0
    · subst n
      simp at hn
      exact absurd hn hxy
    · exact ⟨n, Nat.pos_of_ne_zero hn0, hn⟩
  let n := Nat.find hex
  have hn1 : 1 ≤ n := (Nat.find_spec hex).1
  have hpn : (p ^ n) x = y := (Nat.find_spec hex).2
  have hnmin : ∀ m : ℕ, 1 ≤ m → (p ^ m) x = y → n ≤ m := by
    intro m hm1 hm
    exact Nat.find_min' hex ⟨hm1, hm⟩
  let k := retTime p T x hx
  have hk1 : 1 ≤ k := retTime_pos p T x hx
  have hkmem : (p ^ k) x ∈ T := retTime_mem p T x hx
  have hsc : p.SameCycle x ((p ^ k) x) :=
    ⟨(k : ℤ), by rw [zpow_natCast]⟩
  have hcases := honly ((p ^ k) x) hkmem hsc
  have hk_le_n : k ≤ n := by
    by_contra hgt
    have hlt : n < k := by omega
    exact retTime_min p T x hx hn1 hlt (by rwa [hpn])
  have hkn : k = n := by
    by_contra hne
    have hklt : k < n := by omega
    rcases hcases with hz | hz
    · have hpow : p ^ n = p ^ (n - k) * p ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, Equiv.Perm.mul_apply, hz] at hpn
      have hnmk_pos : 1 ≤ n - k := by omega
      have hcontra := hnmin (n - k) hnmk_pos hpn
      omega
    · have hcontra := hnmin k hk1 hz
      omega
  rw [frPerm_apply_val]
  have hret : retTime p T x hx = n := by simpa [k] using hkn
  rw [hret]
  exact hpn

end FrTwo


section WedgeClassify

lemma wedgeDart_fst_P_cases {n : ℕ} {H : SimpleGraph (Option (Fin n))}
    (v : Fin 4 ↪ Fin n) (U : Set (Fin n))
    (hv0 : v 0 ∈ U) (hv1 : v 1 ∉ U) (hv2 : v 2 ∈ U) (hv3 : v 3 ∉ U)
    (e : Fin 4 → H.Dart)
    (he : ∀ i, (e i).fst = none ∧ (e i).snd = some (v i))
    (P : H.Walk (some (v 0)) (some (v 2)))
    (Q : H.Walk (some (v 1)) (some (v 3)))
    (hPpath : P.IsPath)
    (hPmem : ∀ z, z ∈ P.support → ∃ a, a ∈ U ∧ z = some a)
    (hQmem : ∀ z, z ∈ Q.support → ∃ b, b ∉ U ∧ z = some b)
    (hp : 0 < P.darts.length)
    (k : ℕ) (hk : k ≤ P.darts.length)
    (z : H.Dart)
    (hz : z ∈ Set.range (wedgeDart e P Q))
    (hfst : z.fst = P.support[k]'(by
      have hlen := SimpleGraph.Walk.length_darts P
      have hsp := SimpleGraph.Walk.length_support P
      omega)) :
    (k = 0 ∧ (z = (e ⟨0, by norm_num⟩).symm ∨
      z = wedgeDart e P Q (wP P.darts.length Q.darts.length ⟨0, hp⟩ false))) ∨
    (k = P.darts.length ∧ (z = (e ⟨2, by norm_num⟩).symm ∨
      z = wedgeDart e P Q
        (wP P.darts.length Q.darts.length
          ⟨P.darts.length - 1, by omega⟩ true))) ∨
    (∃ hkpos : 1 ≤ k, ∃ hklt : k < P.darts.length,
      (z = wedgeDart e P Q
          (wP P.darts.length Q.darts.length ⟨k, hklt⟩ false) ∨
       z = wedgeDart e P Q
          (wP P.darts.length Q.darts.length ⟨k - 1, by omega⟩ true))) := by
  classical
  have hPnd : P.support.Nodup := hPpath.support_nodup
  have hk_supp : k < P.support.length := by
    have hlen := SimpleGraph.Walk.length_darts P
    have hsp := SimpleGraph.Walk.length_support P
    omega
  rcases hPmem _ (List.getElem_mem hk_supp) with ⟨aka, hakaU, hakaEq⟩
  have hP0 : P.support[0]'(by simp [SimpleGraph.Walk.length_support]) = some (v 0) :=
    SimpleGraph.Walk.support_getElem_zero P
  have hPp : P.support[P.darts.length]'(by
      have hsp := SimpleGraph.Walk.length_support P
      have hlen := SimpleGraph.Walk.length_darts P
      omega) = some (v 2) := by
    have h := SimpleGraph.Walk.support_getElem_length P
    simpa [SimpleGraph.Walk.length_darts] using h
  rcases hz with ⟨w, rfl⟩
  rcases w with i | s
  · -- spoke
    by_cases hi : i.val < 4
    · have hzf : (wedgeDart e P Q (Sum.inl i)).fst = none := by
        simp [wedgeDart, hi, he]
      rw [hzf] at hfst
      rw [hakaEq] at hfst
      simp at hfst
    · have hzf : (wedgeDart e P Q (Sum.inl i)).fst =
          some (v ⟨i.val - 4, by omega⟩) := by
        simp [wedgeDart, hi, SimpleGraph.Dart.symm, he]
      rw [hzf] at hfst
      have heq : P.support[k]'(by
          have hlen := SimpleGraph.Walk.length_darts P
          have hsp := SimpleGraph.Walk.length_support P
          omega) = some (v ⟨i.val - 4, by omega⟩) := hfst.symm
      have hsome : some aka = some (v ⟨i.val - 4, by omega⟩) := by
        rw [← hakaEq, heq]
      have hav : aka = v ⟨i.val - 4, by omega⟩ := Option.some.inj hsome
      have hvjU : v ⟨i.val - 4, by omega⟩ ∈ U := by
        rw [← hav]; exact hakaU
      by_cases h0 : (⟨i.val - 4, by omega⟩ : Fin 4).val = 0
      · have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨0, by norm_num⟩ :=
          Fin.ext (by simp at h0; exact h0)
        have hveq : v ⟨i.val - 4, by omega⟩ = v 0 := congrArg v hfin
        have hleft : P.support[k]'(by
            have hlen := SimpleGraph.Walk.length_darts P
            have hsp := SimpleGraph.Walk.length_support P
            omega) = some (v 0) := by
          rw [heq, hveq]
        have hsup_eq : P.support[k]'(by
            have hlen := SimpleGraph.Walk.length_darts P
            have hsp := SimpleGraph.Walk.length_support P
            omega) = P.support[0]'(by simp [SimpleGraph.Walk.length_support]) :=
          hleft.trans hP0.symm
        have hk0 : k = 0 := hPnd.getElem_inj_iff.mp hsup_eq
        left
        refine ⟨hk0, Or.inl ?_⟩
        have hfin4 : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨0, by norm_num⟩ := hfin
        simp [wedgeDart, hi, hfin4]
      · by_cases h1 : (⟨i.val - 4, by omega⟩ : Fin 4).val = 1
        · have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨1, by norm_num⟩ :=
            Fin.ext (by simp at h1; exact h1)
          have hv1eq : v ⟨i.val - 4, by omega⟩ = v 1 := by
            have := congrArg v hfin
            simpa using this
          rw [hv1eq] at hvjU
          exact absurd hvjU hv1
        · by_cases h2 : (⟨i.val - 4, by omega⟩ : Fin 4).val = 2
          · have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨2, by norm_num⟩ :=
              Fin.ext (by simp at h2; exact h2)
            have hveq : v ⟨i.val - 4, by omega⟩ = v 2 := congrArg v hfin
            have hleft : P.support[k]'(by
                have hlen := SimpleGraph.Walk.length_darts P
                have hsp := SimpleGraph.Walk.length_support P
                omega) = some (v 2) := by
              rw [heq, hveq]
            have hsup_eq : P.support[k]'(by
                have hlen := SimpleGraph.Walk.length_darts P
                have hsp := SimpleGraph.Walk.length_support P
                omega) = P.support[P.darts.length]'(by
                  have hlen := SimpleGraph.Walk.length_darts P
                  have hsp := SimpleGraph.Walk.length_support P
                  omega) := hleft.trans hPp.symm
            have hkp : k = P.darts.length := hPnd.getElem_inj_iff.mp hsup_eq
            right; left
            refine ⟨hkp, Or.inl ?_⟩
            have hfin4 : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨2, by norm_num⟩ := hfin
            simp [wedgeDart, hi, hfin4]
          · have h3 : (⟨i.val - 4, by omega⟩ : Fin 4).val = 3 := by
              have hjlt := (⟨i.val - 4, by omega⟩ : Fin 4).isLt
              omega
            have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨3, by norm_num⟩ :=
              Fin.ext (by simp at h3; exact h3)
            have hv3eq : v ⟨i.val - 4, by omega⟩ = v 3 := by
              have := congrArg v hfin
              simpa using this
            rw [hv3eq] at hvjU
            exact absurd hvjU hv3
  · rcases s with sP | sQ
    · rcases sP with ⟨i, b⟩
      cases b
      · -- P false
        have hzf : (wedgeDart e P Q (Sum.inr (Sum.inl (i, false)))).fst =
            P.support[i.val]'(by
              have hlen := SimpleGraph.Walk.length_darts P
              have hsp := SimpleGraph.Walk.length_support P
              omega) := by
          simp [wedgeDart]
        rw [hzf] at hfst
        have hsup_eq : P.support[i.val]'(by
            have hlen := SimpleGraph.Walk.length_darts P
            have hsp := SimpleGraph.Walk.length_support P
            omega) = P.support[k]'(by
              have hlen := SimpleGraph.Walk.length_darts P
              have hsp := SimpleGraph.Walk.length_support P
              omega) := hfst
        have hikeq : k = i.val := (hPnd.getElem_inj_iff.mp hsup_eq).symm
        by_cases hk0 : k = 0
        · left
          refine ⟨hk0, Or.inr ?_⟩
          have hival : i.val = 0 := by omega
          have hieq : i = (⟨0, hp⟩ : Fin P.darts.length) := Fin.ext hival
          have hweq : Sum.inr (Sum.inl (i, false)) =
              wP P.darts.length Q.darts.length ⟨0, hp⟩ false := by
            simp [wP, hieq]
          exact congrArg (wedgeDart e P Q) hweq
        · have hkpos : 1 ≤ k := by omega
          have hklt : k < P.darts.length := by
            have := i.isLt
            omega
          right; right
          refine ⟨hkpos, hklt, Or.inl ?_⟩
          have hival : i.val = k := by omega
          have hieq : i = (⟨k, hklt⟩ : Fin P.darts.length) := Fin.ext hival
          have hweq : Sum.inr (Sum.inl (i, false)) =
              wP P.darts.length Q.darts.length ⟨k, hklt⟩ false := by
            simp [wP, hieq]
          exact congrArg (wedgeDart e P Q) hweq
      · -- P true
        have hzf : (wedgeDart e P Q (Sum.inr (Sum.inl (i, true)))).fst =
            P.support[i.val + 1]'(by
              have hlen := SimpleGraph.Walk.length_darts P
              have hsp := SimpleGraph.Walk.length_support P
              have := i.isLt
              omega) := by
          simp [wedgeDart, SimpleGraph.Dart.symm]
        rw [hzf] at hfst
        have hsup_eq : P.support[i.val + 1]'(by
            have hlen := SimpleGraph.Walk.length_darts P
            have hsp := SimpleGraph.Walk.length_support P
            have := i.isLt
            omega) = P.support[k]'(by
              have hlen := SimpleGraph.Walk.length_darts P
              have hsp := SimpleGraph.Walk.length_support P
              omega) := hfst
        have hik : k = i.val + 1 := (hPnd.getElem_inj_iff.mp hsup_eq).symm
        by_cases hkp : k = P.darts.length
        · right; left
          refine ⟨hkp, Or.inr ?_⟩
          have hival : i.val = P.darts.length - 1 := by
            have := i.isLt
            omega
          have hieq : i = (⟨P.darts.length - 1, by omega⟩ : Fin P.darts.length) :=
            Fin.ext hival
          have hweq : Sum.inr (Sum.inl (i, true)) =
              wP P.darts.length Q.darts.length
                ⟨P.darts.length - 1, by omega⟩ true := by
            simp [wP, hieq]
          exact congrArg (wedgeDart e P Q) hweq
        · have hkpos : 1 ≤ k := by omega
          have hklt : k < P.darts.length := by omega
          right; right
          refine ⟨hkpos, hklt, Or.inr ?_⟩
          have hival : i.val = k - 1 := by
            have := i.isLt
            omega
          have hieq : i = (⟨k - 1, by omega⟩ : Fin P.darts.length) :=
            Fin.ext hival
          have hweq : Sum.inr (Sum.inl (i, true)) =
              wP P.darts.length Q.darts.length ⟨k - 1, by omega⟩ true := by
            simp [wP, hieq]
          exact congrArg (wedgeDart e P Q) hweq
    · -- Q branch contradiction
      rcases sQ with ⟨j, b⟩
      cases b
      · have hzf : (wedgeDart e P Q (Sum.inr (Sum.inr (j, false)))).fst =
            Q.support[j.val]'(by
              have hlen := SimpleGraph.Walk.length_darts Q
              have hsp := SimpleGraph.Walk.length_support Q
              omega) := by
          simp [wedgeDart]
        rw [hzf] at hfst
        have hj_lt : j.val < Q.support.length := by
          have := j.isLt
          have hlen := SimpleGraph.Walk.length_darts Q
          have hsp := SimpleGraph.Walk.length_support Q
          omega
        rcases hQmem _ (List.getElem_mem hj_lt) with ⟨b0, hb0, hb0eq⟩
        have : some b0 = some aka := by
          rw [← hb0eq, hfst, hakaEq]
        have hab : b0 = aka := Option.some.inj this
        exfalso
        exact (hab ▸ hb0) hakaU
      · have hzf : (wedgeDart e P Q (Sum.inr (Sum.inr (j, true)))).fst =
            Q.support[j.val + 1]'(by
              have hlen := SimpleGraph.Walk.length_darts Q
              have hsp := SimpleGraph.Walk.length_support Q
              have := j.isLt
              omega) := by
          simp [wedgeDart, SimpleGraph.Dart.symm]
        rw [hzf] at hfst
        have hj_lt : j.val + 1 < Q.support.length := by
          have := j.isLt
          have hlen := SimpleGraph.Walk.length_darts Q
          have hsp := SimpleGraph.Walk.length_support Q
          omega
        rcases hQmem _ (List.getElem_mem hj_lt) with ⟨b0, hb0, hb0eq⟩
        have : some b0 = some aka := by
          rw [← hb0eq, hfst, hakaEq]
        have hab : b0 = aka := Option.some.inj this
        exfalso
        exact (hab ▸ hb0) hakaU


lemma wedgeDart_fst_Q_cases {n : ℕ} {H : SimpleGraph (Option (Fin n))}
    (v : Fin 4 ↪ Fin n) (U : Set (Fin n))
    (hv0 : v 0 ∈ U) (hv1 : v 1 ∉ U) (hv2 : v 2 ∈ U) (hv3 : v 3 ∉ U)
    (e : Fin 4 → H.Dart)
    (he : ∀ i, (e i).fst = none ∧ (e i).snd = some (v i))
    (P : H.Walk (some (v 0)) (some (v 2)))
    (Q : H.Walk (some (v 1)) (some (v 3)))
    (hQpath : Q.IsPath)
    (hPmem : ∀ z, z ∈ P.support → ∃ a, a ∈ U ∧ z = some a)
    (hQmem : ∀ z, z ∈ Q.support → ∃ b, b ∉ U ∧ z = some b)
    (hq : 0 < Q.darts.length)
    (k : ℕ) (hk : k ≤ Q.darts.length)
    (z : H.Dart)
    (hz : z ∈ Set.range (wedgeDart e P Q))
    (hfst : z.fst = Q.support[k]'(by
      have hlen := SimpleGraph.Walk.length_darts Q
      have hsp := SimpleGraph.Walk.length_support Q
      omega)) :
    (k = 0 ∧ (z = (e ⟨1, by norm_num⟩).symm ∨
      z = wedgeDart e P Q (wQ P.darts.length Q.darts.length ⟨0, hq⟩ false))) ∨
    (k = Q.darts.length ∧ (z = (e ⟨3, by norm_num⟩).symm ∨
      z = wedgeDart e P Q
        (wQ P.darts.length Q.darts.length
          ⟨Q.darts.length - 1, by omega⟩ true))) ∨
    (∃ hkpos : 1 ≤ k, ∃ hklt : k < Q.darts.length,
      (z = wedgeDart e P Q
          (wQ P.darts.length Q.darts.length ⟨k, hklt⟩ false) ∨
       z = wedgeDart e P Q
          (wQ P.darts.length Q.darts.length ⟨k - 1, by omega⟩ true))) := by
  classical
  have hQnd : Q.support.Nodup := hQpath.support_nodup
  have hk_supp : k < Q.support.length := by
    have hlen := SimpleGraph.Walk.length_darts Q
    have hsp := SimpleGraph.Walk.length_support Q
    omega
  rcases hQmem _ (List.getElem_mem hk_supp) with ⟨aka, hakaNotU, hakaEq⟩
  have hQ0 : Q.support[0]'(by simp [SimpleGraph.Walk.length_support]) = some (v 1) :=
    SimpleGraph.Walk.support_getElem_zero Q
  have hQq : Q.support[Q.darts.length]'(by
      have hsp := SimpleGraph.Walk.length_support Q
      have hlen := SimpleGraph.Walk.length_darts Q
      omega) = some (v 3) := by
    have h := SimpleGraph.Walk.support_getElem_length Q
    simpa [SimpleGraph.Walk.length_darts] using h
  rcases hz with ⟨w, rfl⟩
  rcases w with i | s
  · -- spoke
    by_cases hi : i.val < 4
    · have hzf : (wedgeDart e P Q (Sum.inl i)).fst = none := by
        simp [wedgeDart, hi, he]
      rw [hzf] at hfst
      rw [hakaEq] at hfst
      simp at hfst
    · have hzf : (wedgeDart e P Q (Sum.inl i)).fst =
          some (v ⟨i.val - 4, by omega⟩) := by
        simp [wedgeDart, hi, SimpleGraph.Dart.symm, he]
      rw [hzf] at hfst
      have heq : Q.support[k]'(by
          have hlen := SimpleGraph.Walk.length_darts Q
          have hsp := SimpleGraph.Walk.length_support Q
          omega) = some (v ⟨i.val - 4, by omega⟩) := hfst.symm
      have hsome : some aka = some (v ⟨i.val - 4, by omega⟩) := by
        rw [← hakaEq, heq]
      have hav : aka = v ⟨i.val - 4, by omega⟩ := Option.some.inj hsome
      have hvjNot : v ⟨i.val - 4, by omega⟩ ∉ U := by
        rw [← hav]; exact hakaNotU
      by_cases h0 : (⟨i.val - 4, by omega⟩ : Fin 4).val = 0
      · have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨0, by norm_num⟩ :=
          Fin.ext (by simp at h0; exact h0)
        have hv0eq : v ⟨i.val - 4, by omega⟩ = v 0 := congrArg v hfin
        rw [hv0eq] at hvjNot
        exact absurd hv0 hvjNot
      · by_cases h1 : (⟨i.val - 4, by omega⟩ : Fin 4).val = 1
        · have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨1, by norm_num⟩ :=
            Fin.ext (by simp at h1; exact h1)
          have hveq : v ⟨i.val - 4, by omega⟩ = v 1 := congrArg v hfin
          have hleft : Q.support[k]'(by
              have hlen := SimpleGraph.Walk.length_darts Q
              have hsp := SimpleGraph.Walk.length_support Q
              omega) = some (v 1) := by
            rw [heq, hveq]
          have hsup_eq : Q.support[k]'(by
              have hlen := SimpleGraph.Walk.length_darts Q
              have hsp := SimpleGraph.Walk.length_support Q
              omega) = Q.support[0]'(by simp [SimpleGraph.Walk.length_support]) :=
            hleft.trans hQ0.symm
          have hk0 : k = 0 := hQnd.getElem_inj_iff.mp hsup_eq
          left
          refine ⟨hk0, Or.inl ?_⟩
          have hfin4 : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨1, by norm_num⟩ := hfin
          simp [wedgeDart, hi, hfin4]
        · by_cases h2 : (⟨i.val - 4, by omega⟩ : Fin 4).val = 2
          · have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨2, by norm_num⟩ :=
              Fin.ext (by simp at h2; exact h2)
            have hv2eq : v ⟨i.val - 4, by omega⟩ = v 2 := congrArg v hfin
            rw [hv2eq] at hvjNot
            exact absurd hv2 hvjNot
          · have h3 : (⟨i.val - 4, by omega⟩ : Fin 4).val = 3 := by
              have hjlt := (⟨i.val - 4, by omega⟩ : Fin 4).isLt
              omega
            have hfin : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨3, by norm_num⟩ :=
              Fin.ext (by simp at h3; exact h3)
            have hveq : v ⟨i.val - 4, by omega⟩ = v 3 := congrArg v hfin
            have hleft : Q.support[k]'(by
                have hlen := SimpleGraph.Walk.length_darts Q
                have hsp := SimpleGraph.Walk.length_support Q
                omega) = some (v 3) := by
              rw [heq, hveq]
            have hsup_eq : Q.support[k]'(by
                have hlen := SimpleGraph.Walk.length_darts Q
                have hsp := SimpleGraph.Walk.length_support Q
                omega) = Q.support[Q.darts.length]'(by
                  have hlen := SimpleGraph.Walk.length_darts Q
                  have hsp := SimpleGraph.Walk.length_support Q
                  omega) := hleft.trans hQq.symm
            have hkq : k = Q.darts.length := hQnd.getElem_inj_iff.mp hsup_eq
            right; left
            refine ⟨hkq, Or.inl ?_⟩
            have hfin4 : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨3, by norm_num⟩ := hfin
            simp [wedgeDart, hi, hfin4]
  · rcases s with sP | sQ
    · -- P branch contradiction
      rcases sP with ⟨j, b⟩
      cases b
      · have hzf : (wedgeDart e P Q (Sum.inr (Sum.inl (j, false)))).fst =
            P.support[j.val]'(by
              have hlen := SimpleGraph.Walk.length_darts P
              have hsp := SimpleGraph.Walk.length_support P
              omega) := by
          simp [wedgeDart]
        rw [hzf] at hfst
        have hj_lt : j.val < P.support.length := by
          have := j.isLt
          have hlen := SimpleGraph.Walk.length_darts P
          have hsp := SimpleGraph.Walk.length_support P
          omega
        rcases hPmem _ (List.getElem_mem hj_lt) with ⟨a0, ha0, ha0eq⟩
        have : some a0 = some aka := by
          rw [← ha0eq, hfst, hakaEq]
        have hab : a0 = aka := Option.some.inj this
        exfalso
        exact hakaNotU (hab ▸ ha0)
      · have hzf : (wedgeDart e P Q (Sum.inr (Sum.inl (j, true)))).fst =
            P.support[j.val + 1]'(by
              have hlen := SimpleGraph.Walk.length_darts P
              have hsp := SimpleGraph.Walk.length_support P
              have := j.isLt
              omega) := by
          simp [wedgeDart, SimpleGraph.Dart.symm]
        rw [hzf] at hfst
        have hj_lt : j.val + 1 < P.support.length := by
          have := j.isLt
          have hlen := SimpleGraph.Walk.length_darts P
          have hsp := SimpleGraph.Walk.length_support P
          omega
        rcases hPmem _ (List.getElem_mem hj_lt) with ⟨a0, ha0, ha0eq⟩
        have : some a0 = some aka := by
          rw [← ha0eq, hfst, hakaEq]
        have hab : a0 = aka := Option.some.inj this
        exfalso
        exact hakaNotU (hab ▸ ha0)
    · rcases sQ with ⟨i, b⟩
      cases b
      · -- Q false
        have hzf : (wedgeDart e P Q (Sum.inr (Sum.inr (i, false)))).fst =
            Q.support[i.val]'(by
              have hlen := SimpleGraph.Walk.length_darts Q
              have hsp := SimpleGraph.Walk.length_support Q
              omega) := by
          simp [wedgeDart]
        rw [hzf] at hfst
        have hsup_eq : Q.support[i.val]'(by
            have hlen := SimpleGraph.Walk.length_darts Q
            have hsp := SimpleGraph.Walk.length_support Q
            omega) = Q.support[k]'(by
              have hlen := SimpleGraph.Walk.length_darts Q
              have hsp := SimpleGraph.Walk.length_support Q
              omega) := hfst
        have hikeq : k = i.val := (hQnd.getElem_inj_iff.mp hsup_eq).symm
        by_cases hk0 : k = 0
        · left
          refine ⟨hk0, Or.inr ?_⟩
          have hival : i.val = 0 := by omega
          have hieq : i = (⟨0, hq⟩ : Fin Q.darts.length) := Fin.ext hival
          have hweq : Sum.inr (Sum.inr (i, false)) =
              wQ P.darts.length Q.darts.length ⟨0, hq⟩ false := by
            simp [wQ, hieq]
          exact congrArg (wedgeDart e P Q) hweq
        · have hkpos : 1 ≤ k := by omega
          have hklt : k < Q.darts.length := by
            have := i.isLt
            omega
          right; right
          refine ⟨hkpos, hklt, Or.inl ?_⟩
          have hival : i.val = k := by omega
          have hieq : i = (⟨k, hklt⟩ : Fin Q.darts.length) := Fin.ext hival
          have hweq : Sum.inr (Sum.inr (i, false)) =
              wQ P.darts.length Q.darts.length ⟨k, hklt⟩ false := by
            simp [wQ, hieq]
          exact congrArg (wedgeDart e P Q) hweq
      · -- Q true
        have hzf : (wedgeDart e P Q (Sum.inr (Sum.inr (i, true)))).fst =
            Q.support[i.val + 1]'(by
              have hlen := SimpleGraph.Walk.length_darts Q
              have hsp := SimpleGraph.Walk.length_support Q
              have := i.isLt
              omega) := by
          simp [wedgeDart, SimpleGraph.Dart.symm]
        rw [hzf] at hfst
        have hsup_eq : Q.support[i.val + 1]'(by
            have hlen := SimpleGraph.Walk.length_darts Q
            have hsp := SimpleGraph.Walk.length_support Q
            have := i.isLt
            omega) = Q.support[k]'(by
              have hlen := SimpleGraph.Walk.length_darts Q
              have hsp := SimpleGraph.Walk.length_support Q
              omega) := hfst
        have hik : k = i.val + 1 := (hQnd.getElem_inj_iff.mp hsup_eq).symm
        by_cases hkq : k = Q.darts.length
        · right; left
          refine ⟨hkq, Or.inr ?_⟩
          have hival : i.val = Q.darts.length - 1 := by
            have := i.isLt
            omega
          have hieq : i = (⟨Q.darts.length - 1, by omega⟩ : Fin Q.darts.length) :=
            Fin.ext hival
          have hweq : Sum.inr (Sum.inr (i, true)) =
              wQ P.darts.length Q.darts.length
                ⟨Q.darts.length - 1, by omega⟩ true := by
            simp [wQ, hieq]
          exact congrArg (wedgeDart e P Q) hweq
        · have hkpos : 1 ≤ k := by omega
          have hklt : k < Q.darts.length := by omega
          right; right
          refine ⟨hkpos, hklt, Or.inr ?_⟩
          have hival : i.val = k - 1 := by
            have := i.isLt
            omega
          have hieq : i = (⟨k - 1, by omega⟩ : Fin Q.darts.length) :=
            Fin.ext hival
          have hweq : Sum.inr (Sum.inr (i, true)) =
              wQ P.darts.length Q.darts.length ⟨k - 1, by omega⟩ true := by
            simp [wQ, hieq]
          exact congrArg (wedgeDart e P Q) hweq

end WedgeClassify


section WedgeRotApply

open OMA.S_arxiv_2504_08327

lemma wedgeDart_rot_apply {n : ℕ} {H : SimpleGraph (Option (Fin n))}
    (v : Fin 4 ↪ Fin n) (U : Set (Fin n))
    (hv0 : v 0 ∈ U) (hv1 : v 1 ∉ U) (hv2 : v 2 ∈ U) (hv3 : v 3 ∉ U)
    (e : Fin 4 → H.Dart)
    (he : ∀ i, (e i).fst = none ∧ (e i).snd = some (v i))
    (P : H.Walk (some (v 0)) (some (v 2)))
    (Q : H.Walk (some (v 1)) (some (v 3)))
    (hPpath : P.IsPath) (hQpath : Q.IsPath)
    (hPmem : ∀ z, z ∈ P.support → ∃ a, a ∈ U ∧ z = some a)
    (hQmem : ∀ z, z ∈ Q.support → ∃ b, b ∉ U ∧ z = some b)
    (hp : 0 < P.darts.length) (hq : 0 < Q.darts.length)
    (rot : Equiv.Perm H.Dart) (hplanar : HasPlanarRotation H rot)
    (hrot_e : ∀ i : Fin 4, rot (e i) = e (i + 1))
    (x : WD P.darts.length Q.darts.length) :
    wedgeDart e P Q (wRotFun P.darts.length Q.darts.length hp hq x) =
      ((frPerm rot (Set.range (wedgeDart e P Q))
        ⟨wedgeDart e P Q x, Set.mem_range_self x⟩ :
          {d : H.Dart // d ∈ Set.range (wedgeDart e P Q)}) : H.Dart) := by
  classical
  let p := P.darts.length
  let q := Q.darts.length
  let d : WD p q → H.Dart := wedgeDart e P Q
  let T : Set H.Dart := Set.range d
  change d (wRotFun p q hp hq x) =
    ((frPerm rot T ⟨d x, Set.mem_range_self x⟩ : {z : H.Dart // z ∈ T}) : H.Dart)
  have hinj : Function.Injective d := by
    change Function.Injective (wedgeDart e P Q)
    exact wedgeDart_inj v U e he P Q hPpath hQpath hPmem hQmem
  have hP0eq : P.support[0]'(by simp [SimpleGraph.Walk.length_support]) = some (v 0) :=
    SimpleGraph.Walk.support_getElem_zero P
  have hPpeq : P.support[p]'(by
      have hsp := SimpleGraph.Walk.length_support P
      have hlen := SimpleGraph.Walk.length_darts P
      change p < P.support.length
      omega) = some (v 2) := by
    have h := SimpleGraph.Walk.support_getElem_length P
    have hlen : P.darts.length = P.length := SimpleGraph.Walk.length_darts P
    change P.support[p]'(by
      have hsp := SimpleGraph.Walk.length_support P
      have hlen := SimpleGraph.Walk.length_darts P
      omega) = some (v 2)
    simpa [p, SimpleGraph.Walk.length_darts] using h
  have hQ0eq : Q.support[0]'(by simp [SimpleGraph.Walk.length_support]) = some (v 1) :=
    SimpleGraph.Walk.support_getElem_zero Q
  have hQqeq : Q.support[q]'(by
      have hsp := SimpleGraph.Walk.length_support Q
      have hlen := SimpleGraph.Walk.length_darts Q
      change q < Q.support.length
      omega) = some (v 3) := by
    have h := SimpleGraph.Walk.support_getElem_length Q
    change Q.support[q]'(by
      have hsp := SimpleGraph.Walk.length_support Q
      have hlen := SimpleGraph.Walk.length_darts Q
      omega) = some (v 3)
    simpa [q, SimpleGraph.Walk.length_darts] using h
  have hPcases : ∀ (k : ℕ) (hk : k ≤ p) (z : H.Dart) (hz : z ∈ T)
      (hfst : z.fst = P.support[k]'(by
        have hlen := SimpleGraph.Walk.length_darts P
        have hsp := SimpleGraph.Walk.length_support P
        omega)),
      (k = 0 ∧ (z = (e ⟨0, by norm_num⟩).symm ∨
        z = d (wP p q ⟨0, hp⟩ false))) ∨
      (k = p ∧ (z = (e ⟨2, by norm_num⟩).symm ∨
        z = d (wP p q ⟨p - 1, by omega⟩ true))) ∨
      (∃ hkpos : 1 ≤ k, ∃ hklt : k < p,
        (z = d (wP p q ⟨k, hklt⟩ false) ∨
         z = d (wP p q ⟨k - 1, by omega⟩ true))) := by
    intro k hk z hz hfst
    have hk' : k ≤ P.darts.length := hk
    have hz' : z ∈ Set.range (wedgeDart e P Q) := hz
    have hfst' : z.fst = P.support[k]'(by
        have hlen := SimpleGraph.Walk.length_darts P
        have hsp := SimpleGraph.Walk.length_support P
        omega) := hfst
    exact wedgeDart_fst_P_cases v U hv0 hv1 hv2 hv3 e he P Q hPpath hPmem hQmem hp k hk' z hz' hfst'
  have hQcases : ∀ (k : ℕ) (hk : k ≤ q) (z : H.Dart) (hz : z ∈ T)
      (hfst : z.fst = Q.support[k]'(by
        have hlen := SimpleGraph.Walk.length_darts Q
        have hsp := SimpleGraph.Walk.length_support Q
        omega)),
      (k = 0 ∧ (z = (e ⟨1, by norm_num⟩).symm ∨
        z = d (wQ p q ⟨0, hq⟩ false))) ∨
      (k = q ∧ (z = (e ⟨3, by norm_num⟩).symm ∨
        z = d (wQ p q ⟨q - 1, by omega⟩ true))) ∨
      (∃ hkpos : 1 ≤ k, ∃ hklt : k < q,
        (z = d (wQ p q ⟨k, hklt⟩ false) ∨
         z = d (wQ p q ⟨k - 1, by omega⟩ true))) := by
    intro k hk z hz hfst
    have hk' : k ≤ Q.darts.length := hk
    have hz' : z ∈ Set.range (wedgeDart e P Q) := hz
    have hfst' : z.fst = Q.support[k]'(by
        have hlen := SimpleGraph.Walk.length_darts Q
        have hsp := SimpleGraph.Walk.length_support Q
        omega) := hfst
    exact wedgeDart_fst_Q_cases v U hv0 hv1 hv2 hv3 e he P Q hQpath hPmem hQmem hq k hk' z hz' hfst'
  have hfr_two : ∀ (x y : H.Dart) (hx : x ∈ T) (hy : y ∈ T), x ≠ y →
      x.fst = y.fst →
      (∀ z, z ∈ T → z.fst = x.fst → z = x ∨ z = y) →
      ((frPerm rot T ⟨x, hx⟩ : {z : H.Dart // z ∈ T}) : H.Dart) = y := by
    intro a b ha hb hab hfab honly
    exact frPerm_apply_of_two rot T ha hb hab (hplanar.2.1 a b hfab)
      (by intro z hz hsc; exact honly z hz (sameCycle_fst_eq H rot hplanar hsc))
  -- maps of some basic darts
  have hdS0 : d (wS p q 0) = e (0 : Fin 4) := by simp [d, wedgeDart, wS]
  have hdS1 : d (wS p q 1) = e (1 : Fin 4) := by simp [d, wedgeDart, wS]
  have hdS2 : d (wS p q 2) = e (2 : Fin 4) := by simp [d, wedgeDart, wS]
  have hdS3 : d (wS p q 3) = e (3 : Fin 4) := by simp [d, wedgeDart, wS]
  have hdS4 : d (wS p q 4) = (e (0 : Fin 4)).symm := by simp [d, wedgeDart, wS]
  have hdS5 : d (wS p q 5) = (e (1 : Fin 4)).symm := by simp [d, wedgeDart, wS]
  have hdS6 : d (wS p q 6) = (e (2 : Fin 4)).symm := by simp [d, wedgeDart, wS]
  have hdS7 : d (wS p q 7) = (e (3 : Fin 4)).symm := by simp [d, wedgeDart, wS]
  -- classification-derived uniqueness helpers
  have hfS4 : (d (wS p q 4)).fst = P.support[0]'(by simp [SimpleGraph.Walk.length_support]) := by
    rw [hdS4]
    rw [show ((e (0 : Fin 4)).symm).fst = some (v 0) from by
      simp [SimpleGraph.Dart.symm, he]]
    exact hP0eq.symm
  have hfS6 : (d (wS p q 6)).fst = P.support[p]'(by
      have hsp := SimpleGraph.Walk.length_support P
      have hlen := SimpleGraph.Walk.length_darts P
      change p < P.support.length
      omega) := by
    rw [hdS6]
    rw [show ((e (2 : Fin 4)).symm).fst = some (v 2) from by
      simp [SimpleGraph.Dart.symm, he]]
    exact hPpeq.symm
  have hfS5 : (d (wS p q 5)).fst = Q.support[0]'(by simp [SimpleGraph.Walk.length_support]) := by
    rw [hdS5]
    rw [show ((e (1 : Fin 4)).symm).fst = some (v 1) from by
      simp [SimpleGraph.Dart.symm, he]]
    exact hQ0eq.symm
  have hfS7 : (d (wS p q 7)).fst = Q.support[q]'(by
      have hsp := SimpleGraph.Walk.length_support Q
      have hlen := SimpleGraph.Walk.length_darts Q
      change q < Q.support.length
      omega) := by
    rw [hdS7]
    rw [show ((e (3 : Fin 4)).symm).fst = some (v 3) from by
      simp [SimpleGraph.Dart.symm, he]]
    exact hQqeq.symm
  have hPonly0 : ∀ z, z ∈ T →
      z.fst = P.support[0]'(by simp [SimpleGraph.Walk.length_support]) →
      z = d (wS p q 4) ∨ z = d (wP p q ⟨0, hp⟩ false) := by
    intro z hz hfz
    rcases hPcases 0 (by omega) z hz hfz with ⟨_, h⟩ | ⟨hkp, _⟩ | ⟨hpos, _⟩
    · rcases h with h | h
      · rw [h]; exact Or.inl rfl
      · exact Or.inr h
    · omega
    · omega
  have hPonlyInt : ∀ (k : ℕ) (hkpos : 1 ≤ k) (hklt : k < p),
      ∀ z, z ∈ T → z.fst = P.support[k]'(by
        have hlen := SimpleGraph.Walk.length_darts P
        have hsp := SimpleGraph.Walk.length_support P
        omega) →
      z = d (wP p q ⟨k, hklt⟩ false) ∨ z = d (wP p q ⟨k - 1, by omega⟩ true) := by
    intro k hkpos hklt z hz hfz
    rcases hPcases k (by omega) z hz hfz with ⟨hk0, _⟩ | ⟨hkp, _⟩ | ⟨_, _, h⟩
    · omega
    · omega
    · exact h
  have hPonlyLast : ∀ z, z ∈ T →
      z.fst = P.support[p]'(by
        have hsp := SimpleGraph.Walk.length_support P
        have hlen := SimpleGraph.Walk.length_darts P
        change p < P.support.length
        omega) →
      z = d (wS p q 6) ∨ z = d (wP p q ⟨p - 1, by omega⟩ true) := by
    intro z hz hfz
    rcases hPcases p (by omega) z hz hfz with ⟨hk0, _⟩ | ⟨_, h⟩ | ⟨hpos, hlt, _⟩
    · omega
    · rcases h with h | h
      · rw [h]; exact Or.inl rfl
      · exact Or.inr h
    · omega
  have hQonly0 : ∀ z, z ∈ T →
      z.fst = Q.support[0]'(by simp [SimpleGraph.Walk.length_support]) →
      z = d (wS p q 5) ∨ z = d (wQ p q ⟨0, hq⟩ false) := by
    intro z hz hfz
    rcases hQcases 0 (by omega) z hz hfz with ⟨_, h⟩ | ⟨hkq, _⟩ | ⟨hpos, _⟩
    · rcases h with h | h
      · rw [h]; exact Or.inl rfl
      · exact Or.inr h
    · omega
    · omega
  have hQonlyInt : ∀ (k : ℕ) (hkpos : 1 ≤ k) (hklt : k < q),
      ∀ z, z ∈ T → z.fst = Q.support[k]'(by
        have hlen := SimpleGraph.Walk.length_darts Q
        have hsp := SimpleGraph.Walk.length_support Q
        omega) →
      z = d (wQ p q ⟨k, hklt⟩ false) ∨ z = d (wQ p q ⟨k - 1, by omega⟩ true) := by
    intro k hkpos hklt z hz hfz
    rcases hQcases k (by omega) z hz hfz with ⟨hk0, _⟩ | ⟨hkq, _⟩ | ⟨_, _, h⟩
    · omega
    · omega
    · exact h
  have hQonlyLast : ∀ z, z ∈ T →
      z.fst = Q.support[q]'(by
        have hsp := SimpleGraph.Walk.length_support Q
        have hlen := SimpleGraph.Walk.length_darts Q
        change q < Q.support.length
        omega) →
      z = d (wS p q 7) ∨ z = d (wQ p q ⟨q - 1, by omega⟩ true) := by
    intro z hz hfz
    rcases hQcases q (by omega) z hz hfz with ⟨hk0, _⟩ | ⟨_, h⟩ | ⟨hpos, hlt, _⟩
    · omega
    · rcases h with h | h
      · rw [h]; exact Or.inl rfl
      · exact Or.inr h
    · omega
  -- now cases on x
  rcases x with i | s
  · fin_cases i
    · -- S0 -> S1
      change d (wRotFun p q hp hq (wS p q 0)) =
        ((frPerm rot T ⟨d (wS p q 0), Set.mem_range_self (wS p q 0)⟩ :
          {z : H.Dart // z ∈ T}) : H.Dart)
      rw [wRotFun_S0 (p := p) (q := q) hp hq, hdS1]
      have hpx : rot (d (wS p q 0)) ∈ T := by
        refine ⟨wS p q 1, ?_⟩
        rw [hdS0, hdS1]
        simpa using (hrot_e (0 : Fin 4)).symm
      have hfr := frPerm_apply_of_apply_mem (R := rotSysOfGraph H rot) (p := rot) (T := T) (x := d (wS p q 0)) (Set.mem_range_self (wS p q 0)) hpx
      have hR : d (wS p q 1) = rot (d (wS p q 0)) := by
        rw [hdS1, hdS0]
        simpa using (hrot_e (0 : Fin 4)).symm
      exact hR.trans hfr.symm
    · -- S1 -> S2
      change d (wRotFun p q hp hq (wS p q 1)) =
        ((frPerm rot T ⟨d (wS p q 1), Set.mem_range_self (wS p q 1)⟩ :
          {z : H.Dart // z ∈ T}) : H.Dart)
      rw [wRotFun_S1 (p := p) (q := q) hp hq, hdS2]
      have hpx : rot (d (wS p q 1)) ∈ T := by
        refine ⟨wS p q 2, ?_⟩
        rw [hdS1, hdS2]
        simpa using (hrot_e (1 : Fin 4)).symm
      have hfr := frPerm_apply_of_apply_mem (R := rotSysOfGraph H rot) (p := rot) (T := T) (x := d (wS p q 1)) (Set.mem_range_self (wS p q 1)) hpx
      have hR : d (wS p q 2) = rot (d (wS p q 1)) := by
        rw [hdS2, hdS1]
        simpa using (hrot_e (1 : Fin 4)).symm
      exact hR.trans hfr.symm
    · -- S2 -> S3
      change d (wRotFun p q hp hq (wS p q 2)) =
        ((frPerm rot T ⟨d (wS p q 2), Set.mem_range_self (wS p q 2)⟩ :
          {z : H.Dart // z ∈ T}) : H.Dart)
      rw [wRotFun_S2 (p := p) (q := q) hp hq, hdS3]
      have hpx : rot (d (wS p q 2)) ∈ T := by
        refine ⟨wS p q 3, ?_⟩
        rw [hdS2, hdS3]
        simpa using (hrot_e (2 : Fin 4)).symm
      have hfr := frPerm_apply_of_apply_mem (R := rotSysOfGraph H rot) (p := rot) (T := T) (x := d (wS p q 2)) (Set.mem_range_self (wS p q 2)) hpx
      have hR : d (wS p q 3) = rot (d (wS p q 2)) := by
        rw [hdS3, hdS2]
        simpa using (hrot_e (2 : Fin 4)).symm
      exact hR.trans hfr.symm
    · -- S3 -> S0
      change d (wRotFun p q hp hq (wS p q 3)) =
        ((frPerm rot T ⟨d (wS p q 3), Set.mem_range_self (wS p q 3)⟩ :
          {z : H.Dart // z ∈ T}) : H.Dart)
      rw [wRotFun_S3 (p := p) (q := q) hp hq, hdS0]
      have hpx : rot (d (wS p q 3)) ∈ T := by
        refine ⟨wS p q 0, ?_⟩
        rw [hdS3, hdS0]
        simpa using (hrot_e (3 : Fin 4)).symm
      have hfr := frPerm_apply_of_apply_mem (R := rotSysOfGraph H rot) (p := rot) (T := T) (x := d (wS p q 3)) (Set.mem_range_self (wS p q 3)) hpx
      have hR : d (wS p q 0) = rot (d (wS p q 3)) := by
        rw [hdS0, hdS3]
        simpa using (hrot_e (3 : Fin 4)).symm
      exact hR.trans hfr.symm
    · -- S4 -> P0 false
      change d (wRotFun p q hp hq (wS p q 4)) =
        ((frPerm rot T ⟨d (wS p q 4), Set.mem_range_self (wS p q 4)⟩ :
          {z : H.Dart // z ∈ T}) : H.Dart)
      rw [wRotFun_S4 (p := p) (q := q) hp hq]
      have hx : d (wS p q 4) ∈ T := Set.mem_range_self _
      have hy : d (wP p q ⟨0, hp⟩ false) ∈ T := Set.mem_range_self _
      have hyfst : (d (wP p q ⟨0, hp⟩ false)).fst =
          P.support[0]'(by simp [SimpleGraph.Walk.length_support]) := by
        have hd : d (wP p q ⟨0, hp⟩ false) = P.darts.get ⟨0, by simpa [p] using hp⟩ := by
          simp [d, wedgeDart, wP]
        rw [hd]
        have := walk_dart_fst_eq P ⟨0, by simpa [p] using hp⟩
        simpa using this
      have hxy : d (wS p q 4) ≠ d (wP p q ⟨0, hp⟩ false) := by
        intro h
        have := hinj h
        simp [wS, wP] at this
      have hfst : (d (wS p q 4)).fst = (d (wP p q ⟨0, hp⟩ false)).fst := by
        rw [hfS4, hyfst]
      have honly : ∀ z, z ∈ T → z.fst = (d (wS p q 4)).fst →
          z = d (wS p q 4) ∨ z = d (wP p q ⟨0, hp⟩ false) := by
        intro z hz hz'
        exact hPonly0 z hz (hz'.trans hfS4)
      exact (hfr_two (d (wS p q 4)) (d (wP p q ⟨0, hp⟩ false)) hx hy hxy hfst honly).symm
    · -- S5 -> Q0 false
      change d (wRotFun p q hp hq (wS p q 5)) =
        ((frPerm rot T ⟨d (wS p q 5), Set.mem_range_self (wS p q 5)⟩ :
          {z : H.Dart // z ∈ T}) : H.Dart)
      rw [wRotFun_S5 (p := p) (q := q) hp hq]
      have hx : d (wS p q 5) ∈ T := Set.mem_range_self _
      have hy : d (wQ p q ⟨0, hq⟩ false) ∈ T := Set.mem_range_self _
      have hyfst : (d (wQ p q ⟨0, hq⟩ false)).fst =
          Q.support[0]'(by simp [SimpleGraph.Walk.length_support]) := by
        have hd : d (wQ p q ⟨0, hq⟩ false) = Q.darts.get ⟨0, by simpa [q] using hq⟩ := by
          simp [d, wedgeDart, wQ]
        rw [hd]
        have := walk_dart_fst_eq Q ⟨0, by simpa [q] using hq⟩
        simpa using this
      have hxy : d (wS p q 5) ≠ d (wQ p q ⟨0, hq⟩ false) := by
        intro h
        have := hinj h
        simp [wS, wQ] at this
      have hfst : (d (wS p q 5)).fst = (d (wQ p q ⟨0, hq⟩ false)).fst := by
        rw [hfS5, hyfst]
      have honly : ∀ z, z ∈ T → z.fst = (d (wS p q 5)).fst →
          z = d (wS p q 5) ∨ z = d (wQ p q ⟨0, hq⟩ false) := by
        intro z hz hz'
        exact hQonly0 z hz (hz'.trans hfS5)
      exact (hfr_two (d (wS p q 5)) (d (wQ p q ⟨0, hq⟩ false)) hx hy hxy hfst honly).symm
    · -- S6 -> P last true
      change d (wRotFun p q hp hq (wS p q 6)) =
        ((frPerm rot T ⟨d (wS p q 6), Set.mem_range_self (wS p q 6)⟩ :
          {z : H.Dart // z ∈ T}) : H.Dart)
      rw [wRotFun_S6 (p := p) (q := q) hp hq]
      have hx : d (wS p q 6) ∈ T := Set.mem_range_self _
      have hy : d (wP p q ⟨p - 1, by omega⟩ true) ∈ T := Set.mem_range_self _
      have hyfst : (d (wP p q ⟨p - 1, by omega⟩ true)).fst =
          P.support[p]'(by
            have hsp := SimpleGraph.Walk.length_support P
            have hlen := SimpleGraph.Walk.length_darts P
            change p < P.support.length
            omega) := by
        have hd : d (wP p q ⟨p - 1, by omega⟩ true) =
            (P.darts.get ⟨p - 1, by omega⟩).symm := by
          simp [d, wedgeDart, wP]
        rw [hd]
        have hidx : (⟨p - 1, by omega⟩ : Fin P.darts.length) = ⟨P.darts.length - 1, by omega⟩ := rfl
        have hs := walk_dart_snd_eq P ⟨p - 1, by omega⟩
        rw [show ((P.darts.get ⟨p - 1, by omega⟩).symm).fst =
            (P.darts.get ⟨p - 1, by omega⟩).snd from by simp [SimpleGraph.Dart.symm]]
        rw [hs]
        congr 1
        simp
        omega
      have hxy : d (wS p q 6) ≠ d (wP p q ⟨p - 1, by omega⟩ true) := by
        intro h
        have := hinj h
        simp [wS, wP] at this
      have hfst : (d (wS p q 6)).fst = (d (wP p q ⟨p - 1, by omega⟩ true)).fst := by
        rw [hfS6, hyfst]
      have honly : ∀ z, z ∈ T → z.fst = (d (wS p q 6)).fst →
          z = d (wS p q 6) ∨ z = d (wP p q ⟨p - 1, by omega⟩ true) := by
        intro z hz hz'
        exact hPonlyLast z hz (hz'.trans hfS6)
      exact (hfr_two (d (wS p q 6)) (d (wP p q ⟨p - 1, by omega⟩ true)) hx hy hxy hfst honly).symm
    · -- S7 -> Q last true
      change d (wRotFun p q hp hq (wS p q 7)) =
        ((frPerm rot T ⟨d (wS p q 7), Set.mem_range_self (wS p q 7)⟩ :
          {z : H.Dart // z ∈ T}) : H.Dart)
      rw [wRotFun_S7 (p := p) (q := q) hp hq]
      have hx : d (wS p q 7) ∈ T := Set.mem_range_self _
      have hy : d (wQ p q ⟨q - 1, by omega⟩ true) ∈ T := Set.mem_range_self _
      have hyfst : (d (wQ p q ⟨q - 1, by omega⟩ true)).fst =
          Q.support[q]'(by
            have hsp := SimpleGraph.Walk.length_support Q
            have hlen := SimpleGraph.Walk.length_darts Q
            change q < Q.support.length
            omega) := by
        have hd : d (wQ p q ⟨q - 1, by omega⟩ true) =
            (Q.darts.get ⟨q - 1, by omega⟩).symm := by
          simp [d, wedgeDart, wQ]
        rw [hd]
        have hs := walk_dart_snd_eq Q ⟨q - 1, by omega⟩
        rw [show ((Q.darts.get ⟨q - 1, by omega⟩).symm).fst =
            (Q.darts.get ⟨q - 1, by omega⟩).snd from by simp [SimpleGraph.Dart.symm]]
        rw [hs]
        congr 1
        simp
        omega
      have hxy : d (wS p q 7) ≠ d (wQ p q ⟨q - 1, by omega⟩ true) := by
        intro h
        have := hinj h
        simp [wS, wQ] at this
      have hfst : (d (wS p q 7)).fst = (d (wQ p q ⟨q - 1, by omega⟩ true)).fst := by
        rw [hfS7, hyfst]
      have honly : ∀ z, z ∈ T → z.fst = (d (wS p q 7)).fst →
          z = d (wS p q 7) ∨ z = d (wQ p q ⟨q - 1, by omega⟩ true) := by
        intro z hz hz'
        exact hQonlyLast z hz (hz'.trans hfS7)
      exact (hfr_two (d (wS p q 7)) (d (wQ p q ⟨q - 1, by omega⟩ true)) hx hy hxy hfst honly).symm
  · rcases s with sP | sQ
    · rcases sP with ⟨i, b⟩
      cases b
      · -- P false
        rw [wRotFun_apply_P_false p q hp hq i]
        by_cases h0 : i.val = 0
        · rw [dif_pos h0]
          have hx : d (wP p q i false) ∈ T := Set.mem_range_self _
          have hy : d (wS p q 4) ∈ T := Set.mem_range_self _
          have hxfst : (d (wP p q i false)).fst =
              P.support[0]'(by simp [SimpleGraph.Walk.length_support]) := by
            have hd : d (wP p q i false) = P.darts.get i := by simp [d, wedgeDart, wP]
            rw [hd]
            have hf := walk_dart_fst_eq P i
            simpa [h0] using hf
          have hxy : d (wP p q i false) ≠ d (wS p q 4) := by
            intro h
            have := hinj h
            simp [wS, wP] at this
          have hfst : (d (wP p q i false)).fst = (d (wS p q 4)).fst := by
            rw [hxfst, hfS4]
          have hi0 : i = (⟨0, hp⟩ : Fin p) := Fin.ext (by simpa [p] using h0)
          have heq0 : d (wP p q ⟨0, hp⟩ false) = d (wP p q i false) :=
            congrArg d (by simp [wP, hi0])
          have honly : ∀ z, z ∈ T → z.fst = (d (wP p q i false)).fst →
              z = d (wP p q i false) ∨ z = d (wS p q 4) := by
            intro z hz hz'
            rcases hPonly0 z hz (hz'.trans hxfst) with h | h
            · exact Or.inr h
            · exact Or.inl (h.trans heq0)
          exact (hfr_two (d (wP p q i false)) (d (wS p q 4)) hx hy hxy hfst honly).symm
        · rw [dif_neg h0]
          have hkpos : 1 ≤ i.val := by omega
          have hklt : i.val < p := i.isLt
          have hxfst : (d (wP p q i false)).fst =
              P.support[i.val]'(by
                have hlen := SimpleGraph.Walk.length_darts P
                have hsp := SimpleGraph.Walk.length_support P
                omega) := by
            have hd : d (wP p q i false) = P.darts.get i := by simp [d, wedgeDart, wP]
            rw [hd]
            exact walk_dart_fst_eq P i
          have hyfst : (d (wP p q ⟨i.val - 1, by omega⟩ true)).fst =
              P.support[i.val]'(by
                have hlen := SimpleGraph.Walk.length_darts P
                have hsp := SimpleGraph.Walk.length_support P
                omega) := by
            have hd : d (wP p q ⟨i.val - 1, by omega⟩ true) =
                (P.darts.get ⟨i.val - 1, by omega⟩).symm := by
              simp [d, wedgeDart, wP]
            rw [hd]
            have hs := walk_dart_snd_eq P ⟨i.val - 1, by omega⟩
            rw [show ((P.darts.get ⟨i.val - 1, by omega⟩).symm).fst =
                (P.darts.get ⟨i.val - 1, by omega⟩).snd from by
              simp [SimpleGraph.Dart.symm]]
            rw [hs]
            congr 1
            simp
            omega
          have hx : d (wP p q i false) ∈ T := Set.mem_range_self _
          have hy : d (wP p q ⟨i.val - 1, by omega⟩ true) ∈ T := Set.mem_range_self _
          have hxy : d (wP p q i false) ≠ d (wP p q ⟨i.val - 1, by omega⟩ true) := by
            intro h
            have := hinj h
            simp [wP] at this
          have hfst : (d (wP p q i false)).fst =
              (d (wP p q ⟨i.val - 1, by omega⟩ true)).fst := by
            rw [hxfst, hyfst]
          have honly : ∀ z, z ∈ T →
              z.fst = (d (wP p q i false)).fst →
              z = d (wP p q i false) ∨ z = d (wP p q ⟨i.val - 1, by omega⟩ true) := by
            intro z hz hz'
            exact hPonlyInt i.val hkpos hklt z hz (hz'.trans hxfst)
          exact (hfr_two (d (wP p q i false))
            (d (wP p q ⟨i.val - 1, by omega⟩ true)) hx hy hxy hfst honly).symm
      · -- P true
        rw [wRotFun_apply_P_true p q hp hq i]
        by_cases hlast : i.val + 1 = p
        · rw [dif_pos hlast]
          have hx : d (wP p q i true) ∈ T := Set.mem_range_self _
          have hy : d (wS p q 6) ∈ T := Set.mem_range_self _
          have hxfst : (d (wP p q i true)).fst =
              P.support[p]'(by
                have hsp := SimpleGraph.Walk.length_support P
                have hlen := SimpleGraph.Walk.length_darts P
                change p < P.support.length
                omega) := by
            have hd : d (wP p q i true) = (P.darts.get i).symm := by simp [d, wedgeDart, wP]
            rw [hd]
            have hs := walk_dart_snd_eq P i
            rw [show ((P.darts.get i).symm).fst = (P.darts.get i).snd from by
              simp [SimpleGraph.Dart.symm]]
            simpa [hlast] using hs
          have hxy : d (wP p q i true) ≠ d (wS p q 6) := by
            intro h
            have := hinj h
            simp [wS, wP] at this
          have hfst : (d (wP p q i true)).fst = (d (wS p q 6)).fst := by
            rw [hxfst, hfS6]
          have hival : i.val = p - 1 := by omega
          have hi' : i = (⟨p - 1, by omega⟩ : Fin p) := Fin.ext hival
          have heq0 : d (wP p q ⟨p - 1, by omega⟩ true) = d (wP p q i true) :=
            congrArg d (by simp [wP, hi'])
          have honly : ∀ z, z ∈ T → z.fst = (d (wP p q i true)).fst →
              z = d (wP p q i true) ∨ z = d (wS p q 6) := by
            intro z hz hz'
            rcases hPonlyLast z hz (hz'.trans hxfst) with h | h
            · exact Or.inr h
            · exact Or.inl (h.trans heq0)
          exact (hfr_two (d (wP p q i true)) (d (wS p q 6)) hx hy hxy hfst honly).symm
        · rw [dif_neg hlast]
          have hkpos : 1 ≤ i.val + 1 := by omega
          have hklt : i.val + 1 < p := by omega
          have hxfst : (d (wP p q i true)).fst =
              P.support[i.val + 1]'(by
                have hlen := SimpleGraph.Walk.length_darts P
                have hsp := SimpleGraph.Walk.length_support P
                have := i.isLt
                omega) := by
            have hd : d (wP p q i true) = (P.darts.get i).symm := by
              simp [d, wedgeDart, wP]
            rw [hd]
            have hs := walk_dart_snd_eq P i
            rw [show ((P.darts.get i).symm).fst = (P.darts.get i).snd from by
              simp [SimpleGraph.Dart.symm]]
            exact hs
          have hyfst : (d (wP p q ⟨i.val + 1, by omega⟩ false)).fst =
              P.support[i.val + 1]'(by
                have hlen := SimpleGraph.Walk.length_darts P
                have hsp := SimpleGraph.Walk.length_support P
                omega) := by
            have hd : d (wP p q ⟨i.val + 1, by omega⟩ false) =
                P.darts.get ⟨i.val + 1, by omega⟩ := by
              simp [d, wedgeDart, wP]
            rw [hd]
            have hf := walk_dart_fst_eq P ⟨i.val + 1, by omega⟩
            simpa using hf
          have hx : d (wP p q i true) ∈ T := Set.mem_range_self _
          have hy : d (wP p q ⟨i.val + 1, by omega⟩ false) ∈ T := Set.mem_range_self _
          have hxy : d (wP p q i true) ≠ d (wP p q ⟨i.val + 1, by omega⟩ false) := by
            intro h
            have := hinj h
            simp [wP] at this
          have hfst : (d (wP p q i true)).fst =
              (d (wP p q ⟨i.val + 1, by omega⟩ false)).fst := by
            rw [hxfst, hyfst]
          have honly : ∀ z, z ∈ T →
              z.fst = (d (wP p q i true)).fst →
              z = d (wP p q i true) ∨ z = d (wP p q ⟨i.val + 1, by omega⟩ false) := by
            intro z hz hz'
            have hfz := hz'.trans hxfst
            rcases hPonlyInt (i.val + 1) hkpos hklt z hz hfz with h | h
            · exact Or.inr h
            · exact Or.inl h
          exact (hfr_two (d (wP p q i true))
            (d (wP p q ⟨i.val + 1, by omega⟩ false)) hx hy hxy hfst honly).symm
    · rcases sQ with ⟨j, b⟩
      cases b
      · -- Q false
        rw [wRotFun_apply_Q_false p q hp hq j]
        by_cases h0 : j.val = 0
        · rw [dif_pos h0]
          have hx : d (wQ p q j false) ∈ T := Set.mem_range_self _
          have hy : d (wS p q 5) ∈ T := Set.mem_range_self _
          have hxfst : (d (wQ p q j false)).fst =
              Q.support[0]'(by simp [SimpleGraph.Walk.length_support]) := by
            have hd : d (wQ p q j false) = Q.darts.get j := by simp [d, wedgeDart, wQ]
            rw [hd]
            have hf := walk_dart_fst_eq Q j
            simpa [h0] using hf
          have hxy : d (wQ p q j false) ≠ d (wS p q 5) := by
            intro h
            have := hinj h
            simp [wS, wQ] at this
          have hfst : (d (wQ p q j false)).fst = (d (wS p q 5)).fst := by
            rw [hxfst, hfS5]
          have hj0 : j = (⟨0, hq⟩ : Fin q) := Fin.ext (by simpa [q] using h0)
          have heq0 : d (wQ p q ⟨0, hq⟩ false) = d (wQ p q j false) :=
            congrArg d (by simp [wQ, hj0])
          have honly : ∀ z, z ∈ T → z.fst = (d (wQ p q j false)).fst →
              z = d (wQ p q j false) ∨ z = d (wS p q 5) := by
            intro z hz hz'
            rcases hQonly0 z hz (hz'.trans hxfst) with h | h
            · exact Or.inr h
            · exact Or.inl (h.trans heq0)
          exact (hfr_two (d (wQ p q j false)) (d (wS p q 5)) hx hy hxy hfst honly).symm
        · rw [dif_neg h0]
          have hkpos : 1 ≤ j.val := by omega
          have hklt : j.val < q := j.isLt
          have hxfst : (d (wQ p q j false)).fst =
              Q.support[j.val]'(by
                have hlen := SimpleGraph.Walk.length_darts Q
                have hsp := SimpleGraph.Walk.length_support Q
                omega) := by
            have hd : d (wQ p q j false) = Q.darts.get j := by simp [d, wedgeDart, wQ]
            rw [hd]
            exact walk_dart_fst_eq Q j
          have hyfst : (d (wQ p q ⟨j.val - 1, by omega⟩ true)).fst =
              Q.support[j.val]'(by
                have hlen := SimpleGraph.Walk.length_darts Q
                have hsp := SimpleGraph.Walk.length_support Q
                omega) := by
            have hd : d (wQ p q ⟨j.val - 1, by omega⟩ true) =
                (Q.darts.get ⟨j.val - 1, by omega⟩).symm := by
              simp [d, wedgeDart, wQ]
            rw [hd]
            have hs := walk_dart_snd_eq Q ⟨j.val - 1, by omega⟩
            rw [show ((Q.darts.get ⟨j.val - 1, by omega⟩).symm).fst =
                (Q.darts.get ⟨j.val - 1, by omega⟩).snd from by
              simp [SimpleGraph.Dart.symm]]
            rw [hs]
            congr 1
            simp
            omega
          have hx : d (wQ p q j false) ∈ T := Set.mem_range_self _
          have hy : d (wQ p q ⟨j.val - 1, by omega⟩ true) ∈ T := Set.mem_range_self _
          have hxy : d (wQ p q j false) ≠ d (wQ p q ⟨j.val - 1, by omega⟩ true) := by
            intro h
            have := hinj h
            simp [wQ] at this
          have hfst : (d (wQ p q j false)).fst =
              (d (wQ p q ⟨j.val - 1, by omega⟩ true)).fst := by
            rw [hxfst, hyfst]
          have honly : ∀ z, z ∈ T →
              z.fst = (d (wQ p q j false)).fst →
              z = d (wQ p q j false) ∨ z = d (wQ p q ⟨j.val - 1, by omega⟩ true) := by
            intro z hz hz'
            exact hQonlyInt j.val hkpos hklt z hz (hz'.trans hxfst)
          exact (hfr_two (d (wQ p q j false))
            (d (wQ p q ⟨j.val - 1, by omega⟩ true)) hx hy hxy hfst honly).symm
      · -- Q true
        rw [wRotFun_apply_Q_true p q hp hq j]
        by_cases hlast : j.val + 1 = q
        · rw [dif_pos hlast]
          have hx : d (wQ p q j true) ∈ T := Set.mem_range_self _
          have hy : d (wS p q 7) ∈ T := Set.mem_range_self _
          have hxfst : (d (wQ p q j true)).fst =
              Q.support[q]'(by
                have hsp := SimpleGraph.Walk.length_support Q
                have hlen := SimpleGraph.Walk.length_darts Q
                change q < Q.support.length
                omega) := by
            have hd : d (wQ p q j true) = (Q.darts.get j).symm := by simp [d, wedgeDart, wQ]
            rw [hd]
            have hs := walk_dart_snd_eq Q j
            rw [show ((Q.darts.get j).symm).fst = (Q.darts.get j).snd from by
              simp [SimpleGraph.Dart.symm]]
            simpa [hlast] using hs
          have hxy : d (wQ p q j true) ≠ d (wS p q 7) := by
            intro h
            have := hinj h
            simp [wS, wQ] at this
          have hfst : (d (wQ p q j true)).fst = (d (wS p q 7)).fst := by
            rw [hxfst, hfS7]
          have hivalj : j.val = q - 1 := by omega
          have hj' : j = (⟨q - 1, by omega⟩ : Fin q) := Fin.ext hivalj
          have heq0 : d (wQ p q ⟨q - 1, by omega⟩ true) = d (wQ p q j true) :=
            congrArg d (by simp [wQ, hj'])
          have honly : ∀ z, z ∈ T → z.fst = (d (wQ p q j true)).fst →
              z = d (wQ p q j true) ∨ z = d (wS p q 7) := by
            intro z hz hz'
            rcases hQonlyLast z hz (hz'.trans hxfst) with h | h
            · exact Or.inr h
            · exact Or.inl (h.trans heq0)
          exact (hfr_two (d (wQ p q j true)) (d (wS p q 7)) hx hy hxy hfst honly).symm
        · rw [dif_neg hlast]
          have hkpos : 1 ≤ j.val + 1 := by omega
          have hklt : j.val + 1 < q := by omega
          have hxfst : (d (wQ p q j true)).fst =
              Q.support[j.val + 1]'(by
                have hlen := SimpleGraph.Walk.length_darts Q
                have hsp := SimpleGraph.Walk.length_support Q
                have := j.isLt
                omega) := by
            have hd : d (wQ p q j true) = (Q.darts.get j).symm := by
              simp [d, wedgeDart, wQ]
            rw [hd]
            have hs := walk_dart_snd_eq Q j
            rw [show ((Q.darts.get j).symm).fst = (Q.darts.get j).snd from by
              simp [SimpleGraph.Dart.symm]]
            exact hs
          have hyfst : (d (wQ p q ⟨j.val + 1, by omega⟩ false)).fst =
              Q.support[j.val + 1]'(by
                have hlen := SimpleGraph.Walk.length_darts Q
                have hsp := SimpleGraph.Walk.length_support Q
                omega) := by
            have hd : d (wQ p q ⟨j.val + 1, by omega⟩ false) =
                Q.darts.get ⟨j.val + 1, by omega⟩ := by
              simp [d, wedgeDart, wQ]
            rw [hd]
            have hf := walk_dart_fst_eq Q ⟨j.val + 1, by omega⟩
            simpa using hf
          have hx : d (wQ p q j true) ∈ T := Set.mem_range_self _
          have hy : d (wQ p q ⟨j.val + 1, by omega⟩ false) ∈ T := Set.mem_range_self _
          have hxy : d (wQ p q j true) ≠ d (wQ p q ⟨j.val + 1, by omega⟩ false) := by
            intro h
            have := hinj h
            simp [wQ] at this
          have hfst : (d (wQ p q j true)).fst =
              (d (wQ p q ⟨j.val + 1, by omega⟩ false)).fst := by
            rw [hxfst, hyfst]
          have honly : ∀ z, z ∈ T →
              z.fst = (d (wQ p q j true)).fst →
              z = d (wQ p q j true) ∨ z = d (wQ p q ⟨j.val + 1, by omega⟩ false) := by
            intro z hz hz'
            have hfz := hz'.trans hxfst
            rcases hQonlyInt (j.val + 1) hkpos hklt z hz hfz with h | h
            · exact Or.inr h
            · exact Or.inl h
          exact (hfr_two (d (wQ p q j true))
            (d (wQ p q ⟨j.val + 1, by omega⟩ false)) hx hy hxy hfst honly).symm

end WedgeRotApply


section WedgeResIso

open OMA.S_arxiv_2504_08327

lemma wedgeDart_rev_closed {V : Type} {H : SimpleGraph V}
    {a b c d : V} (e : Fin 4 → H.Dart) (P : H.Walk a b) (Q : H.Walk c d) :
    ∀ x : H.Dart, x ∈ Set.range (wedgeDart e P Q) →
      reverseDarts H x ∈ Set.range (wedgeDart e P Q) := by
  intro x hx
  rcases hx with ⟨w, rfl⟩
  refine ⟨wRevFun P.darts.length Q.darts.length w, ?_⟩
  rw [wedgeDart_wRevFun e P Q w]
  rfl

end WedgeResIso


section WedgeResIso

open OMA.S_arxiv_2504_08327

noncomputable def wedgeDart_iso {n : ℕ} {H : SimpleGraph (Option (Fin n))}
    (v : Fin 4 ↪ Fin n) (U : Set (Fin n))
    (hv0 : v 0 ∈ U) (hv1 : v 1 ∉ U) (hv2 : v 2 ∈ U) (hv3 : v 3 ∉ U)
    (e : Fin 4 → H.Dart)
    (he : ∀ i, (e i).fst = none ∧ (e i).snd = some (v i))
    (P : H.Walk (some (v 0)) (some (v 2)))
    (Q : H.Walk (some (v 1)) (some (v 3)))
    (hPpath : P.IsPath) (hQpath : Q.IsPath)
    (hPmem : ∀ z, z ∈ P.support → ∃ a, a ∈ U ∧ z = some a)
    (hQmem : ∀ z, z ∈ Q.support → ∃ b, b ∉ U ∧ z = some b)
    (hp : 0 < P.darts.length) (hq : 0 < Q.darts.length)
    (rot : Equiv.Perm H.Dart) (hplanar : HasPlanarRotation H rot)
    (hrot_e : ∀ i : Fin 4, rot (e i) = e (i + 1)) :
    RotIso (WedgeSys P.darts.length Q.darts.length hp hq)
      (Res (rotSysOfGraph H rot) (Set.range (wedgeDart e P Q))
        (wedgeDart_rev_closed e P Q)) := by
  let f : WD P.darts.length Q.darts.length →
      (Res (rotSysOfGraph H rot) (Set.range (wedgeDart e P Q))
        (wedgeDart_rev_closed e P Q)).D :=
    fun w => ⟨wedgeDart e P Q w, ⟨w, rfl⟩⟩
  have hfinj : Function.Injective f := by
    intro w1 w2 h
    have hd : wedgeDart e P Q w1 = wedgeDart e P Q w2 := congrArg Subtype.val h
    exact wedgeDart_inj v U e he P Q hPpath hQpath hPmem hQmem hd
  have hfsurj : Function.Surjective f := by
    intro y
    rcases y.2 with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    apply Subtype.ext
    exact hw
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, ?_, ?_⟩
  · intro w
    apply Subtype.ext
    change wedgeDart e P Q (wRevFun P.darts.length Q.darts.length w) =
      reverseDarts H (wedgeDart e P Q w)
    rw [wedgeDart_wRevFun e P Q w]
    rfl
  · intro w
    apply Subtype.ext
    change wedgeDart e P Q (wRotFun P.darts.length Q.darts.length hp hq w) =
      ((frPerm rot (Set.range (wedgeDart e P Q))
        ⟨wedgeDart e P Q w, ⟨w, rfl⟩⟩ :
          {z : H.Dart // z ∈ Set.range (wedgeDart e P Q)}) : H.Dart)
    have h := wedgeDart_rot_apply v U hv0 hv1 hv2 hv3 e he P Q hPpath hQpath
      hPmem hQmem hp hq rot hplanar hrot_e w
    simpa using h

end WedgeResIso


section FinalH1

open OMA.S_arxiv_2504_08327

theorem H1_full : OMA.R_arxiv_2504_08327_R1.H1 := by
  intro n G v hc U hv0 hv1 hv2 hv3
  classical
  rcases hc with ⟨hadj02, hadj13, H, hH_some, hH_none, rot, hplanar, e, he, hrot_e⟩
  by_cases h02 : ((cutGraph G v).induce U).Reachable
      (⟨v 0, hv0⟩ : {x : Fin n // x ∈ U}) ⟨v 2, hv2⟩
  · by_cases h13 : ((cutGraph G v).induce Uᶜ).Reachable
        (⟨v 1, hv1⟩ : {x : Fin n // x ∈ Uᶜ}) ⟨v 3, hv3⟩
    · -- Case 3: two disjoint paths giving a wedge of genus 2
      obtain ⟨Psub, hPsub⟩ := h02.exists_isPath
      obtain ⟨Qsub, hQsub⟩ := h13.exists_isPath
      let homP : ((cutGraph G v).induce U) →g H :=
        { toFun := fun x => some x.1
          map_rel' := by
            intro x y hxy
            exact (hH_some x.1 y.1).mpr hxy }
      let homQ : ((cutGraph G v).induce Uᶜ) →g H :=
        { toFun := fun x => some x.1
          map_rel' := by
            intro x y hxy
            exact (hH_some x.1 y.1).mpr hxy }
      have hhomPinj : Function.Injective homP := by
        intro x y hxy
        have := Option.some.inj hxy
        exact Subtype.ext this
      have hhomQinj : Function.Injective homQ := by
        intro x y hxy
        have := Option.some.inj hxy
        exact Subtype.ext this
      let P : H.Walk (some (v 0)) (some (v 2)) := Psub.map homP
      let Q : H.Walk (some (v 1)) (some (v 3)) := Qsub.map homQ
      have hPpath : P.IsPath := by
        change (Psub.map homP).IsPath
        exact (SimpleGraph.Walk.isPath_map_iff_of_injective (p := Psub) (f := homP) hhomPinj).mpr hPsub
      have hQpath : Q.IsPath := by
        change (Qsub.map homQ).IsPath
        exact (SimpleGraph.Walk.isPath_map_iff_of_injective (p := Qsub) (f := homQ) hhomQinj).mpr hQsub
      have hPmem : ∀ z, z ∈ P.support → ∃ a, a ∈ U ∧ z = some a := by
        intro z hz
        change z ∈ (Psub.map homP).support at hz
        rw [SimpleGraph.Walk.support_map] at hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      have hQmem : ∀ z, z ∈ Q.support → ∃ b, b ∉ U ∧ z = some b := by
        intro z hz
        change z ∈ (Qsub.map homQ).support at hz
        rw [SimpleGraph.Walk.support_map] at hz
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      have hp : 0 < P.darts.length := by
        by_contra hnot
        have hlen := SimpleGraph.Walk.length_darts P
        have hlen0 : P.length = 0 := by omega
        have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
        have hv02 : v 0 = v 2 := Option.some.inj heq
        have hfin : (0 : Fin 4) = 2 := v.injective hv02
        exact absurd hfin (by decide)
      have hq : 0 < Q.darts.length := by
        by_contra hnot
        have hlen := SimpleGraph.Walk.length_darts Q
        have hlen0 : Q.length = 0 := by omega
        have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
        have hv13 : v 1 = v 3 := Option.some.inj heq
        have hfin : (1 : Fin 4) = 3 := v.injective hv13
        exact absurd hfin (by decide)
      let hiso := wedgeDart_iso v U hv0 hv1 hv2 hv3 e he P Q
        hPpath hQpath hPmem hQmem hp hq rot hplanar hrot_e
      have htwRes : twiceG (Res (rotSysOfGraph H rot)
          (Set.range (wedgeDart e P Q)) (wedgeDart_rev_closed e P Q)) = 2 := by
        exact (twiceG_eq_of_iso hiso).symm.trans (twiceG_wedge hp hq)
      have hle := twiceG_Res_le (rotSysOfGraph H rot)
        (Set.range (wedgeDart e P Q)) (wedgeDart_rev_closed e P Q)
      have hzero := twiceG_rotSysOfGraph H rot hplanar
      rw [htwRes, hzero] at hle
      omega
    · exact H1_case2 G v U hv0 hv1 hv2 hv3 h13
  · exact H1_case1 G v U hv0 hv1 hv2 hv3 h02

end FinalH1

end OMA.Proof2504

theorem OMA.solution : OMA.R_arxiv_2504_08327_R1.H1 := OMA.Proof2504.H1_full
