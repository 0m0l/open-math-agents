import OMAStatements.S_mo_391182
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Fintype.Prod

-- Reduction mo-391182.R1 of Decidable membership for a three-generator subgroup of F₂ × F₂
-- Credit: @para1lel
-- Source: https://mathoverflow.net/questions/391182
-- The source discussion and @davidturon's desk note #711765 suggest the fiber-product approach.

namespace OMA.R_mo_391182_R1

open Encodable

private abbrev Word (n : ℕ) := List (Fin n × Bool)
private abbrev G := FreeGroup (Fin 2)

/-- Given lifts in both projections, a single lift exists exactly when their
quotient is in the join of the two projection kernels. -/
theorem mem_pair_range_iff {A B C : Type} [Group A] [Group B] [Group C]
    (p : A →* B) (q : A →* C) (a b : A) :
    (p a, q b) ∈ (p.prod q).range ↔ a * b⁻¹ ∈ p.ker ⊔ q.ker := by
  constructor
  · rintro ⟨c, hc⟩
    have hp := congrArg Prod.fst hc
    have hq := congrArg Prod.snd hc
    change p c = p a at hp
    change q c = q b at hq
    have ha : a * c⁻¹ ∈ p.ker := by simp [MonoidHom.mem_ker, hp]
    have hb : c * b⁻¹ ∈ q.ker := by simp [MonoidHom.mem_ker, hq]
    simpa [mul_assoc] using Subgroup.mul_mem_sup ha hb
  · intro h
    obtain ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup_of_normal_right.mp h
    have hh : u⁻¹ * a = v * b := by
      calc
        u⁻¹ * a = u⁻¹ * ((a * b⁻¹) * b) := by simp
        _ = v * b := by rw [← huv]; simp [← mul_assoc]
    refine ⟨u⁻¹ * a, Prod.ext ?_ ?_⟩
    · change p (u⁻¹ * a) = p a
      simp [MonoidHom.mem_ker.mp hu]
    · change q (u⁻¹ * a) = q b
      rw [hh]
      simp [MonoidHom.mem_ker.mp hv]

open Primrec in
private theorem prim_reduce (n : ℕ) : Primrec (FreeGroup.reduce (α := Fin n)) := by
  let letter := Fin n × Bool
  let step (a : letter) (ys : Word n) : Word n :=
    List.casesOn ys [a] fun b tail =>
      if a.1 = b.1 ∧ a.2 = !b.2 then tail else a :: b :: tail
  have hs : Primrec₂ step := by
    change Primrec (fun p : letter × Word n => step p.1 p.2)
    unfold step
    refine list_casesOn snd (list_cons.comp fst (const []))
      (h := fun p (b : letter × Word n) =>
        if p.1.1 = b.1.1 ∧ p.1.2 = !b.1.2 then b.2 else p.1 :: b.1 :: b.2) ?_
    let first : (letter × Word n) × (letter × Word n) → letter := fun p => p.1.1
    let head : (letter × Word n) × (letter × Word n) → letter := fun p => p.2.1
    have hf : Primrec first := fst.comp fst
    have hh : Primrec head := fst.comp snd
    have ht : Primrec (fun p : (letter × Word n) × (letter × Word n) => p.2.2) := snd.comp snd
    exact (Primrec.ite ((Primrec.eq.comp (fst.comp hf) (fst.comp hh)).and
      (Primrec.eq.comp (snd.comp hf) (Primrec.not.comp (snd.comp hh)))) ht
      (list_cons.comp hf (list_cons.comp hh ht))).to₂
  refine (list_foldr (Primrec.id (α := Word n)) (const ([] : Word n))
    (h := fun (_ : Word n) (p : letter × Word n) => step p.1 p.2)
    (hs.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    change step a (List.foldr step [] w) = FreeGroup.reduce (a :: w)
    rw [show List.foldr step [] w = FreeGroup.reduce w from ih]
    rfl

open Primrec in
private theorem prim_inv (n : ℕ) : Primrec (FreeGroup.invRev (α := Fin n)) := by
  unfold FreeGroup.invRev
  exact list_reverse.comp (list_map (Primrec.id (α := Word n))
    (Primrec₂.pair.comp₂ (fst.comp₂ Primrec₂.right) (Primrec.not.comp₂ (snd.comp₂ Primrec₂.right))))

private def expand (f : Fin 3 → G) (w : Word 3) : Word 2 :=
  w.flatMap fun a => FreeGroup.toWord (bif a.2 then f a.1 else (f a.1)⁻¹)

private theorem expand_spec (f : Fin 3 → G) (w : Word 3) :
    FreeGroup.mk (expand f w) = FreeGroup.lift f (FreeGroup.mk w) := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons a w ih =>
    change FreeGroup.mk (FreeGroup.toWord (bif a.2 then f a.1 else (f a.1)⁻¹) ++ expand f w) = _
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, ih]
    rfl

private theorem prim_expand (f : Fin 3 → G) : Primrec (expand f) :=
  Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite (fun a : Fin 3 × Bool =>
      FreeGroup.toWord (bif a.2 then f a.1 else (f a.1)⁻¹))).comp Primrec.snd).to₂

private theorem kernel_decidable (f : Fin 3 → G) :
    ComputablePred (fun w : Word 3 => FreeGroup.mk w ∈ (FreeGroup.lift f).ker) := by
  have heq : Primrec (fun w : Word 3 => decide (FreeGroup.reduce (expand f w) = [])) :=
    Primrec.eq.decide.comp ((prim_reduce 2).comp (prim_expand f)) (Primrec.const [])
  refine heq.to_comp.computablePred.of_eq fun w => ?_
  change (FreeGroup.reduce (expand f w) = []) ↔ (FreeGroup.lift f) (FreeGroup.mk w) = 1
  rw [← expand_spec]
  constructor
  · intro h
    exact FreeGroup.reduce.exact (h.trans FreeGroup.reduce_nil.symm)
  · intro h
    exact FreeGroup.reduce.sound (L₂ := []) h

private theorem lift_selector (f : Fin 3 → G)
    (h : ComputablePred (fun w : Word 2 => FreeGroup.mk w ∈ (FreeGroup.lift f).range)) :
    ∃ choose : Word 2 → Option (Word 3), Computable choose ∧
      ∀ w, match choose w with
        | none => FreeGroup.mk w ∉ (FreeGroup.lift f).range
        | some v => FreeGroup.lift f (FreeGroup.mk v) = FreeGroup.mk w := by
  obtain ⟨inside, hinside, hspec⟩ := ComputablePred.computable_iff.mp h
  let verified (w : Word 2) (k : ℕ) : Bool :=
    Option.casesOn (decode (α := Word 3) k) false fun v =>
      decide (FreeGroup.reduce (expand f v) = FreeGroup.reduce w)
  have hv : Computable₂ verified := by
    have hd : Computable (fun p : Word 2 × ℕ => decode (α := Word 3) p.2) :=
      Computable.decode.comp Computable.snd
    have ht : Computable (fun p : (Word 2 × ℕ) × Word 3 =>
        decide (FreeGroup.reduce (expand f p.2) = FreeGroup.reduce p.1.1)) := by
      have ha := (prim_reduce 2).comp ((prim_expand f).comp (Primrec.snd (α := Word 2 × ℕ)))
      have hb : Primrec (fun p : (Word 2 × ℕ) × Word 3 => FreeGroup.reduce p.1.1) :=
        (prim_reduce 2).comp (Primrec.fst.comp Primrec.fst)
      have heq : Primrec₂ (fun a b : Word 2 => decide (a = b)) := Primrec.eq.decide
      exact (heq.comp ha hb).to_comp
    exact (Computable.option_casesOn hd (Computable.const false) ht.to₂).to₂
  let stop (w : Word 2) (k : ℕ) := !inside w || verified w k
  have hs : Computable₂ stop := (Primrec.or.to_comp.comp
    (Primrec.not.to_comp.comp (hinside.comp Computable.fst))
    (show Computable (fun p : Word 2 × ℕ => verified p.1 p.2) from hv)).to₂
  have hins (w : Word 2) : inside w = true ↔ FreeGroup.mk w ∈ (FreeGroup.lift f).range :=
    (congrFun hspec w).symm.to_iff
  have witness (w : Word 2) : ∃ k, stop w k = true := by
    by_cases hw : inside w = true
    · obtain ⟨x, hx⟩ := (hins w).mp hw
      let v := FreeGroup.toWord x
      have he : FreeGroup.mk (expand f v) = FreeGroup.mk w := by
        rw [expand_spec, FreeGroup.mk_toWord, hx]
      exact ⟨encode v, by simp [stop, verified, FreeGroup.reduce.sound he]⟩
    · exact ⟨0, by simp [stop, Bool.eq_false_iff.mpr hw]⟩
  let first (w : Word 2) := Nat.find (witness w)
  have hfirst : Computable first := Computable.find
    (ComputablePred.computable_iff.mpr ⟨_, hs, rfl⟩) witness
  let choose (w : Word 2) := bif inside w then decode (α := Word 3) (first w) else none
  refine ⟨choose, Computable.cond hinside (Computable.decode.comp hfirst) (Computable.const none), ?_⟩
  intro w
  by_cases hw : inside w = true
  · have hstop : stop w (first w) = true := Nat.find_spec (witness w)
    have ht : verified w (first w) = true := by simpa [stop, hw] using hstop
    cases hv : decode (α := Word 3) (first w) with
    | none => simp [verified, hv] at ht
    | some v =>
      have he : FreeGroup.reduce (expand f v) = FreeGroup.reduce w := by simpa [verified, hv] using ht
      simpa [choose, hw, hv, expand_spec] using FreeGroup.reduce.exact he
  · simpa [choose, Bool.eq_false_iff.mpr hw] using fun h => hw ((hins w).mpr h)

private theorem product_lift (g : Fin 3 → G × G) :
    (FreeGroup.lift (fun i => (g i).1)).prod (FreeGroup.lift (fun i => (g i).2)) =
      FreeGroup.lift g := by
  apply FreeGroup.ext_hom
  intro i
  simp

/-- Membership in a subgroup of the rank-two free group generated by three elements. -/
def H1 : Prop := ∀ f : Fin 3 → FreeGroup (Fin 2),
  ComputablePred (fun w : List (Fin 2 × Bool) => FreeGroup.mk w ∈ (FreeGroup.lift f).range)

/-- The word problem in the quotient of the rank-three free group by the join
of two kernels of noninjective maps to the rank-two free group. -/
def H2 : Prop := ∀ f g : Fin 3 → FreeGroup (Fin 2),
  ¬ Function.Injective (FreeGroup.lift f) → ¬ Function.Injective (FreeGroup.lift g) →
  ComputablePred (fun w : List (Fin 3 × Bool) =>
    FreeGroup.mk w ∈ (FreeGroup.lift f).ker ⊔ (FreeGroup.lift g).ker)

theorem main : H1 → H2 → type_of% @OMA.S_mo_391182.main := by
  intro h1 h2 g
  let p (i : Fin 3) := (g i).1
  let q (i : Fin 3) := (g i).2
  obtain ⟨left, hl, hls⟩ := lift_selector p (h1 p)
  obtain ⟨right, hr, hrs⟩ := lift_selector q (h1 q)
  have hjoin : ComputablePred (fun w : Word 3 =>
      FreeGroup.mk w ∈ (FreeGroup.lift p).ker ⊔ (FreeGroup.lift q).ker) := by
    classical
    by_cases hp : Function.Injective (FreeGroup.lift p)
    · rw [(FreeGroup.lift p).ker_eq_bot hp, bot_sup_eq]
      exact kernel_decidable q
    by_cases hq : Function.Injective (FreeGroup.lift q)
    · rw [(FreeGroup.lift q).ker_eq_bot hq, sup_bot_eq]
      exact kernel_decidable p
    exact h2 p q hp hq
  obtain ⟨test, ht, hts⟩ := ComputablePred.computable_iff.mp hjoin
  let decidePair (w : Word 2 × Word 2) : Bool :=
    Option.casesOn (left w.1) false fun a =>
      Option.casesOn (right w.2) false fun b => test (a ++ FreeGroup.invRev b)
  have hc : Computable decidePair := by
    have hleft : Computable (fun w : Word 2 × Word 2 => left w.1) := hl.comp Computable.fst
    refine Computable.option_casesOn hleft (Computable.const false)
      (g := fun w a => Option.casesOn (right w.2) false fun b => test (a ++ FreeGroup.invRev b)) ?_
    have hright : Computable (fun w : (Word 2 × Word 2) × Word 3 => right w.1.2) :=
      hr.comp (Computable.snd.comp Computable.fst)
    refine (Computable.option_casesOn hright (Computable.const false)
      (g := fun w b => test (w.2 ++ FreeGroup.invRev b)) ?_).to₂
    exact (ht.comp (Computable.list_append.comp (Computable.snd.comp Computable.fst)
      ((prim_inv 3).to_comp.comp Computable.snd))).to₂
  refine ComputablePred.computable_iff.mpr ⟨decidePair, hc, ?_⟩
  funext w
  apply propext
  have hL := hls w.1
  have hR := hrs w.2
  rw [← FreeGroup.range_lift_eq_closure, ← product_lift]
  cases ha : left w.1 with
  | none =>
    simp only [ha] at hL
    simp only [decidePair, ha, Bool.false_eq_true, iff_false]
    rintro ⟨x, hx⟩
    exact hL ⟨x, congrArg Prod.fst hx⟩
  | some a =>
    simp only [ha] at hL
    cases hb : right w.2 with
    | none =>
      simp only [hb] at hR
      simp only [decidePair, ha, hb, Bool.false_eq_true, iff_false]
      rintro ⟨x, hx⟩
      exact hR ⟨x, congrArg Prod.snd hx⟩
    | some b =>
      simp only [hb] at hR
      have htest := (congrFun hts (a ++ FreeGroup.invRev b)).to_iff
      simp only [decidePair, ha, hb]
      rw [← hL, ← hR, mem_pair_range_iff, FreeGroup.inv_mk, FreeGroup.mul_mk]
      exact htest

end OMA.R_mo_391182_R1
