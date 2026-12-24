import OMAStatements.S_mo_411865
import Mathlib.Order.Disjointed
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.PFilter
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Data.Set.Lattice.Image
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Countably complete Boolean algebras at a singular cardinal

This independently developed reduction formalizes the cofinality classification
given in the body of statement PR #169946 for Ioannis Souldatos's MO-411865.
The companion reduction in #252230 uses a countable-cofinality obstruction and
a block construction as hypotheses. Here the two steps separate the ordinary
spectrum of σ-complete Boolean algebras from the fixed-point construction for
principal countably complete ultrafilters. The construction is proved below.

Comfort and Hager's cardinality theorem supplies the obstruction. For each
singular κ below the first measurable with κ < 2^{<κ} < 2^κ, the algebra
exists if and only if cf(κ) > ω. The registered global assertion is equivalent
to the absence of a countable-cofinality κ satisfying the strict inequalities.

Original question: https://mathoverflow.net/questions/411865
W. W. Comfort and A. W. Hager, Theorem 2, Pacific J. Math. 40 (1972), 541–545:
https://msp.org/pjm/1972/40-3/pjm-v40-n3-p03-s.pdf
-/

namespace OMA.R_mo_411865_R2
open Cardinal OMA.S_mo_411865

section
universe u

/-- The countably complete Boolean algebra cardinality spectrum at the prescribed gap. -/
def H1 : Prop :=
  ∀ κ : Cardinal.{0}, κ.IsSingular → BelowFirstMeasurable κ →
    κ < 2 ^< κ → 2 ^< κ < 2 ^ κ →
    ∃ (B : Type) (_ : BooleanAlgebra B), #B = 2 ^< κ ∧ SigmaComplete B

/-- Construct an algebra controlling countably complete ultrafilters at a countable-power fixed point. -/
def H2 : Prop :=
  ∀ κ : Cardinal.{0}, κ.IsSingular → BelowFirstMeasurable κ →
    κ < 2 ^< κ → (2 ^< κ) ^ ℵ₀ = 2 ^< κ →
    ∃ (B : Type) (_ : BooleanAlgebra B),
      #B = 2 ^< κ ∧ SigmaComplete B ∧ HasOnlyPrincipalCCUltrafilters B

namespace ComfortHager
open Cardinal
open scoped Cardinal

theorem countable_prod_power_bound (A : ℕ → Type u) (κ : Cardinal.{u})
    (hκ : 𝔠 ≤ κ) (hA : ∀ n, #(ℕ → A n) ≤ #(A n) * 𝔠)
    (hprod : #(∀ n, A n) ≤ κ) : #(ℕ → (∀ n, A n)) ≤ κ := by
  classical
  let C := (continuum.{u}).out
  have emb (n : ℕ) : Nonempty ((ℕ → A n) ↪ (A n × C)) := by
    apply (Cardinal.le_def _ _).mp
    simpa [C, Cardinal.mk_prod] using hA n
  let e (n : ℕ) := (emb n).some
  let code (f : ℕ → ∀ n, A n) : (∀ n, A n) × (ℕ → C) :=
    (fun n => (e n (fun j => f j n)).1, fun n => (e n (fun j => f j n)).2)
  have hinj : Function.Injective code := by
    intro f g h
    funext j n
    have he : e n (fun j => f j n) = e n (fun j => g j n) :=
      Prod.ext (congrFun (congrArg Prod.fst h) n) (congrFun (congrArg Prod.snd h) n)
    exact congrFun ((e n).injective he) j
  have hcod : #(ℕ → C) = 𝔠 := by simp [C]
  calc
    #(ℕ → (∀ n, A n)) ≤ #((∀ n, A n) × (ℕ → C)) := Cardinal.mk_le_of_injective hinj
    _ = #(∀ n, A n) * 𝔠 := by simp [Cardinal.mk_prod, hcod]
    _ ≤ κ * κ := mul_le_mul' hprod hκ
    _ = κ := Cardinal.mul_eq_self (Cardinal.aleph0_le_continuum.trans hκ)

theorem sigma_bound (I : Type u) (P : I → Type u) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ) (hP : ∀ i, #(P i) ≤ κ) : #(Σ i, P i) ≤ κ := by
  calc
    #(Σ i, P i) = Cardinal.sum (fun i => #(P i)) := Cardinal.mk_sigma P
    _ ≤ Cardinal.sum (fun _ : I => κ) := Cardinal.sum_le_sum _ _ hP
    _ = #I * κ := Cardinal.sum_const' I κ
    _ ≤ κ * κ := mul_le_mul' hI le_rfl
    _ = κ := Cardinal.mul_eq_self hκ

end ComfortHager
namespace ComfortHager
open Cardinal Set
open scoped Cardinal
variable {B : Type u} [BooleanAlgebra B]
/-- Finite meets preserve every countable join that exists in a Boolean algebra. -/
theorem lub_inf_seq {f : ℕ → B} {b : B} (h : IsLUB (Set.range f) b) (t : B) :
    IsLUB (Set.range (fun n => f n ⊓ t)) (b ⊓ t) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact inf_le_inf_right _ (h.1 ⟨n,rfl⟩)
  · intro z hz
    apply le_himp_iff.mp
    apply h.2
    rintro _ ⟨n,rfl⟩
    exact le_himp_iff.mpr (hz ⟨n,rfl⟩)

/-- A countable disjoint join decomposes its principal ideal as the product of the component ideals. -/
theorem interval_prod (hσ : SigmaComplete B) (f : ℕ → B)
    (hd : Pairwise fun i j => Disjoint (f i) (f j)) {b : B} (hb : IsLUB (Set.range f) b) :
    #(Iic b) = #(∀ n, Set.Iic (f n)) := by
  let p : Set.Iic b → ∀ n, Set.Iic (f n) := fun x n => ⟨(x : B) ⊓ f n, inf_le_right⟩
  apply Cardinal.mk_congr (Equiv.ofBijective p _)
  constructor
  · intro x y h
    apply Subtype.ext
    have recur (v : Set.Iic b) : IsLUB (Set.range fun n => (v : B) ⊓ f n) v.val := by
      have := lub_inf_seq hb (v : B)
      simpa only [inf_comm (f _) _,inf_eq_right.mpr v.2] using this
    apply (recur x).unique
    have : (fun n => (x : B) ⊓ f n) = (fun n => (y : B) ⊓ f n) := by
      funext n
      exact congrArg Subtype.val (congrFun h n)
    rw [this]
    exact recur y
  · intro t
    obtain ⟨a, ha⟩ := hσ (fun n => (t n : B))
    have hab : a ≤ b := ha.2 (by rintro _ ⟨n,rfl⟩; exact (t n).2.trans (hb.1 ⟨n,rfl⟩))
    refine ⟨⟨a, hab⟩, ?_⟩
    funext n
    apply Subtype.ext
    change a ⊓ f n = t n
    apply le_antisymm
    · apply (lub_inf_seq ha (f n)).2
      rintro _ ⟨i,rfl⟩
      by_cases e : i = n
      · exact e ▸ inf_le_left
      · exact ((hd e).mono_left (t i).2).le_bot.trans bot_le
    · exact le_inf (ha.1 ⟨n,rfl⟩) (t n).2

theorem disjointed_lub {f : ℕ → B} {b : B} (h : IsLUB (Set.range f) b) :
    IsLUB (Set.range (disjointed f)) b := by
  have hs : upperBounds (Set.range (disjointed f)) = upperBounds (Set.range f) := by
    rw [← upperBounds_range_partialSups (disjointed f), partialSups_disjointed, upperBounds_range_partialSups]
  change IsLeast (upperBounds (Set.range (disjointed f))) b
  rwa [hs]

theorem vol_mono {a b : B} (h : a ≤ b) : #(Iic a) ≤ #(Iic b) :=
  Cardinal.mk_le_of_injective (f := fun x : Set.Iic a => (⟨x.1, x.2.trans h⟩ : Set.Iic b))
    (fun _ _ e => Subtype.ext (congrArg (fun z : Iic b => z.val) e))


theorem vol_sup_le_mul (a b : B) : #(Iic (a ⊔ b)) ≤ #(Iic a) * #(Iic b) := by
  change #(Iic (a ⊔ b)) ≤ #(Iic a × Iic b)
  let p : Iic (a ⊔ b) → Iic a × Iic b := fun x =>
    (⟨x.1 ⊓ a,inf_le_right⟩, ⟨x.1 ⊓ b,inf_le_right⟩)
  apply Cardinal.mk_le_of_injective (f := p)
  intro x y h
  apply Subtype.ext
  have z := congrArg (fun q : Iic a × Iic b => (q.1 : B) ⊔ (q.2 : B)) h
  simpa only [p, ← inf_sup_left, inf_eq_left.mpr x.2, inf_eq_left.mpr y.2] using z

theorem split_tower (P Q : B → Prop) {b : B} (hb : P b)
    (hs : ∀ x, P x → ∃ y z, y ≤ x ∧ z ≤ x ∧ Disjoint y z ∧ P y ∧ Q z) :
    ∃ d : ℕ → B, (∀ n, d n ≤ b) ∧ (∀ n, Q (d n)) ∧ Pairwise (fun i j => Disjoint (d i) (d j)) := by
  classical
  choose y z hy hz hd hp hq using (fun x : {x : B // P x} => hs x x.2)
  let f : ℕ → {x : B // P x} := Nat.rec ⟨b,hb⟩ (fun _ a => ⟨y a, hp a⟩)
  have step (n : ℕ) : (f (n+1)).val ≤ (f n).val := hy (f n)
  have ant : Antitone (fun i => (f i).val) := antitone_nat_of_succ_le step
  have dij {i j : ℕ} (e : i < j) : Disjoint (z (f i)) (z (f j)) :=
    (hd (f i)).symm.mono_right ((hz (f j)).trans (ant (Nat.succ_le_of_lt e)))
  refine ⟨fun n => z (f n), fun n => (hz (f n)).trans (ant (Nat.zero_le n)), fun n => hq (f n), ?_⟩
  intro i j h
  rcases lt_or_gt_of_ne h with lt | gt
  · exact dij lt
  · exact (dij gt).symm

theorem infinite_split {x : B} (h : ℵ₀ ≤ #(Iic x)) :
    ∃ y z, y ≤ x ∧ z ≤ x ∧ Disjoint y z ∧ ℵ₀ ≤ #(Iic y) ∧ z ≠ ⊥ := by
  classical
  have : Infinite (Iic x) := Cardinal.aleph0_le_mk_iff.mp h
  let botx : Iic x := ⟨⊥,bot_le⟩
  let topx : Iic x := ⟨x,le_rfl⟩
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({botx,topx} : Finset (Iic x))
  have hw0 : w.val ≠ ⊥ := by intro e; exact hw (by simp [show w = botx from Subtype.ext e])
  have hw1 : w.val ≠ x := by intro e; exact hw (by simp [show w = topx from Subtype.ext e])
  have eq : w.val ⊔ x \ w.val = x := by simpa [inf_eq_right.mpr w.2] using (sup_inf_sdiff x w.val)
  have dis : Disjoint w.val (x \ w.val) := by
    simpa [inf_eq_right.mpr w.2] using (disjoint_inf_sdiff (x := x) (y := w.val))
  have hn : x \ w.val ≠ ⊥ := by
    intro e
    exact hw1 (by simpa [e] using eq)
  by_cases hi : ℵ₀ ≤ #(Iic w.val)
  · exact ⟨w.val, x \ w.val,w.2,sdiff_le,dis,hi,hn⟩
  · refine ⟨x \ w.val,w.val,sdiff_le,w.2,dis.symm,?_,hw0⟩
    by_contra hh
    apply (not_lt_of_ge h)
    have hg := vol_sup_le_mul w.val (x \ w.val)
    rw [eq] at hg
    exact hg.trans_lt (Cardinal.mul_lt_aleph0 (lt_of_not_ge hi) (lt_of_not_ge hh))

/-- Repeatedly splitting an infinite principal ideal produces countably many disjoint, nonzero elements. -/
theorem continuum_le_vol (hσ : SigmaComplete B) {b : B} (hinf : ℵ₀ ≤ #(Iic b)) : 𝔠 ≤ #(Iic b) := by
  obtain ⟨f, hf, hn, hd⟩ := split_tower (fun v => ℵ₀ ≤ #(Iic v)) (· ≠ ⊥) hinf (fun _ h => infinite_split h)
  obtain ⟨s,hs⟩ := hσ f
  have hsb : s ≤ b := hs.2 (by rintro _ ⟨n,rfl⟩; exact hf n)
  apply le_trans _ (vol_mono hsb)
  rw [interval_prod hσ f hd hs]
  let g (s : ℕ → Bool) (n : ℕ) : Iic (f n) := if s n then ⟨f n,le_rfl⟩ else ⟨⊥,bot_le⟩
  have ginj : Function.Injective g := by
    intro s t he
    funext i
    have hc := congrArg Subtype.val (congrFun he i)
    cases hs' : s i <;> cases ht' : t i
    · rfl
    · exact False.elim (hn i (by simpa only [g, hs', ht', Bool.false_eq_true, if_false, if_true] using hc.symm))
    · exact False.elim (hn i (by simpa only [g, hs', ht', Bool.false_eq_true, if_false, if_true] using hc))
    · rfl
  have hc := Cardinal.lift_mk_le_lift_mk_of_injective ginj
  simpa [Cardinal.mk_arrow, Cardinal.two_power_aleph0] using hc

theorem vol_pos (b : B) : 1 ≤ #(Iic b) := Cardinal.one_le_iff_ne_zero.mpr
  (Cardinal.mk_ne_zero_iff.mpr ⟨⟨⊥,bot_le⟩⟩)

theorem mk_nat_arrow (T : Type u) : #(ℕ → T) = #T ^ ℵ₀ := by simp

set_option maxHeartbeats 1200000 in
theorem vol_pow (hσ : SigmaComplete B) (b : B) (hb : ℵ₀ ≤ #(Iic b)) :
    #(Iic b) ^ ℵ₀ = #(Iic b) := by
  classical
  revert hb
  apply (InvImage.wf (fun x : B => #(Iic x)) Cardinal.lt_wf).induction
    (C := fun x : B => ℵ₀ ≤ #(Iic x) → #(Iic x) ^ ℵ₀ = #(Iic x)) b
  intro b ih hb
  ·
    refine le_antisymm ?_ (Cardinal.self_le_power _ Cardinal.one_le_aleph0)
    by_contra contra
    have hcont := continuum_le_vol hσ hb
    have powBound (x : B) (hx : #(Iic x) < #(Iic b)) : #(ℕ → Iic x) ≤ #(Iic x) * 𝔠 := by
      rw [mk_nat_arrow]
      change #(Iic x) ^ ℵ₀ ≤ #(Iic x) * 𝔠
      by_cases hi : ℵ₀ ≤ #(Iic x)
      · have ihx : #(Iic x) ^ ℵ₀ = #(Iic x) := ih x hx hi
        rw [ihx]
        simpa using (mul_le_mul' (le_refl (#(Iic x))) (Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum))
      · calc
          #(Iic x) ^ ℵ₀ ≤ ℵ₀ ^ ℵ₀ := Cardinal.power_le_power_right (le_of_not_ge hi)
          _ = 𝔠 := Cardinal.aleph0_power_aleph0
          _ ≤ #(Iic x) * 𝔠 := by simpa using (mul_le_mul' (vol_pos x) (le_refl (𝔠 : Cardinal.{u})))
    -- Under a counterexample, the subelements of smaller cardinality form a σ-ideal.
    have joinSmall (f : ℕ → B) (hle : ∀ n, f n ≤ b) (hlt : ∀ n, #(Iic (f n)) < #(Iic b))
        {s : B} (hs : IsLUB (Set.range f) s) : #(Iic s) < #(Iic b) := by
      have hsb : s ≤ b := hs.2 (by rintro _ ⟨n,rfl⟩; exact hle n)
      apply lt_of_le_of_ne (vol_mono hsb)
      intro he
      let d := disjointed f
      have heq := interval_prod hσ d (disjoint_disjointed f) (disjointed_lub hs)
      have hcard := countable_prod_power_bound (fun n => Iic (d n)) (#(Iic b)) hcont
        (fun n => powBound _ ((vol_mono (disjointed_le f n)).trans_lt (hlt n)))
        (heq.symm.le.trans (vol_mono hsb))
      have hfinal : #(Iic b) ^ ℵ₀ ≤ #(Iic b) := by
        rw [mk_nat_arrow, ← heq, he] at hcard
        exact hcard
      exact contra hfinal
    -- Repeatedly splitting two full-sized ideals would embed a countable power of the whole interval.
    obtain ⟨a, hab, ha, focus⟩ : ∃ a, a ≤ b ∧ #(Iic a) = #(Iic b) ∧
        ∀ x ≤ a, #(Iic x) < #(Iic b) ∨ #(Iic (a \ x)) < #(Iic b) := by
      by_contra h
      push Not at h
      let P := fun x => x ≤ b ∧ #(Iic x) = #(Iic b)
      have split (x : B) (hx : P x) :
          ∃ y z, y ≤ x ∧ z ≤ x ∧ Disjoint y z ∧ P y ∧ P z := by
        obtain ⟨y, hy, h1, h2⟩ := h x hx.1 hx.2
        have hz : x \ y ≤ x := sdiff_le
        have hyb := hy.trans hx.1
        have hzb := hz.trans hx.1
        refine ⟨y,x \ y,hy,hz,?_,⟨hyb,(vol_mono hyb).antisymm h1⟩,⟨hzb,(vol_mono hzb).antisymm h2⟩⟩
        simpa [inf_eq_right.mpr hy] using (disjoint_inf_sdiff (x := x) (y := y))
      obtain ⟨d, hdb, hdP, hdis⟩ := split_tower P P (b := b) ⟨le_rfl,rfl⟩ split
      obtain ⟨s, hs⟩ := hσ d
      have hsb : s ≤ b := hs.2 (by rintro _ ⟨n,rfl⟩; exact hdb n)
      have he := interval_prod hσ d hdis hs
      have hp : #(∀ n, Iic (d n)) = #(ℕ → Iic b) := Cardinal.mk_pi_congrRight (fun n => (hdP n).2)
      have hfinal : #(Iic b) ^ ℵ₀ ≤ #(Iic b) := by
        simpa only [he,hp,mk_nat_arrow]
          using vol_mono hsb
      exact contra hfinal
    -- Code a sequence of smaller elements by its join and a sequence in that one principal ideal.
    let J := {x : Iic a // #(Iic x.val) < #(Iic b)}
    have hj : #J ≤ #(Iic b) := (Cardinal.mk_subtype_le _).trans ha.le
    have sm (x : J) : #(ℕ → Iic x.val.val) ≤ #(Iic b) := by
      have mulbd := mul_le_mul' (le_of_lt x.2) hcont
      exact (powBound _ x.2).trans (mulbd.trans_eq (Cardinal.mul_eq_self hb))
    have js : #(ℕ → J) ≤ #(Iic b) := by
      let F (t : ℕ → J) (n : ℕ) : B := (t n).val.val
      choose s hs using fun t => hσ (F t)
      have ub (t : ℕ → J) : s t ≤ a := (hs t).2 (by rintro _ ⟨n,rfl⟩; exact (t n).val.2)
      have sml (t : ℕ → J) : #(Iic (s t)) < #(Iic b) :=
        joinSmall (F t) (fun n => (t n).val.2.trans hab) (fun n => (t n).2) (hs t)
      let code (t : ℕ → J) : Σ j : J, ℕ → Iic j.val.val :=
        ⟨⟨⟨s t,ub t⟩,sml t⟩,fun n => ⟨F t n,(hs t).1 ⟨n,rfl⟩⟩⟩
      have hi : Function.Injective code := by
        intro t r h
        have hc := congrArg (fun w : Σ j : J, ℕ → Iic j.val.val => fun n => (w.2 n).val) h
        funext n
        exact Subtype.ext (Subtype.ext (congrFun hc n))
      exact (Cardinal.mk_le_of_injective hi).trans (sigma_bound J _ _ hb hj sm)
    -- Every subelement of a is small, or its complement relative to a is small.
    let enc (x : Iic a) : Bool × J :=
      if h : #(Iic x.val) < #(Iic b) then (false,⟨x,h⟩)
      else (true,⟨⟨a \ x.val,sdiff_le⟩,(focus _ x.2).resolve_left h⟩)
    let dec (x : Bool × J) : B := if x.1 then a \ x.2.val.val else x.2.val.val
    have leftinv (x : Iic a) : dec (enc x) = x.val := by
      dsimp only [enc]
      split <;> simp [dec,sdiff_sdiff_eq_self x.2]
    let code (f : ℕ → Iic a) : (ℕ → J) × (ℕ → Bool) :=
      (fun n => (enc (f n)).2,fun n => (enc (f n)).1)
    have ci : Function.Injective code := by
      intro f g eq
      funext n
      have hv : enc (f n) = enc (g n) :=
        Prod.ext (congrFun (congrArg Prod.snd eq) n) (congrFun (congrArg Prod.fst eq) n)
      exact Subtype.ext ((leftinv _).symm.trans ((congrArg dec hv).trans (leftinv _)))
    have bound : #(ℕ → Iic a) ≤ #(Iic b) := calc
      _ ≤ #((ℕ → J) × (ℕ → Bool)) := Cardinal.mk_le_of_injective ci
      _ = #(ℕ → J) * 𝔠 := by simp [Cardinal.mk_prod,Cardinal.two_power_aleph0]
      _ ≤ #(Iic b) * #(Iic b) := mul_le_mul' js hcont
      _ = #(Iic b) := Cardinal.mul_eq_self hb
    rw [mk_nat_arrow] at bound
    change #(Iic a) ^ ℵ₀ ≤ #(Iic b) at bound
    exact contra (ha ▸ bound)

/-- The cardinality theorem of Comfort and Hager for infinite countably complete Boolean algebras. -/
theorem cardinal_power_of_sigma_complete (hσ : SigmaComplete B) [Infinite B] :
    #B ^ ℵ₀ = #B := by
  have equiv : Set.Iic (⊤ : B) ≃ B :=
    ⟨Subtype.val, fun b => ⟨b,le_top⟩, fun _ => rfl, fun _ => rfl⟩
  have eq : #(Iic (⊤ : B)) = #B := Cardinal.mk_congr equiv
  simpa only [eq] using vol_pow hσ (⊤ : B) (eq.symm ▸ Cardinal.aleph0_le_mk B)
end ComfortHager

theorem main : H1 → H2 → type_of% @OMA.S_mo_411865.main := by
  intro spectrum construct κ hκ measurable gap upper
  obtain ⟨B, alg, hB, hσ⟩ := spectrum κ hκ measurable gap upper
  letI := alg
  have hcard : ℵ₀ ≤ #B := hB.symm ▸ hκ.aleph0_le.trans gap.le
  have : Infinite B := Cardinal.aleph0_le_mk_iff.mp hcard
  have fixed := ComfortHager.cardinal_power_of_sigma_complete (B := B) hσ
  rw [hB] at fixed
  exact construct κ hκ measurable gap fixed

end

namespace MO411865Blocks
open Cardinal Ordinal

universe u

/-- Index sets for the disjoint union of blocks. Their powersets exhaust the
cardinal bound 2 to the less than κ, and there are only cf(κ) blocks. -/
theorem cofinalBlocks (κ : Cardinal.{u}) :
    ∃ (I : Type u) (X : I → Type u), #I = κ.ord.cof ∧
      (∀ i, #(X i) < κ) ∧ (∀ μ < κ, ∃ i, μ ≤ #(X i)) := by
  obtain ⟨I, f, hsup, hI⟩ := Ordinal.exists_lsub_cof κ.ord
  refine ⟨I, fun i => (f i).card.out, hI, ?_, ?_⟩
  · intro i
    rw [Cardinal.mk_out]
    apply Cardinal.lt_ord.mp
    rw [← hsup]
    exact Ordinal.lt_lsub f i
  · intro μ hμ
    have hm : μ.ord < Ordinal.lsub f := by
      rw [hsup]
      exact Cardinal.ord_lt_ord.mpr hμ
    obtain ⟨i, hi⟩ := Ordinal.lt_lsub_iff.mp hm
    exact ⟨i, by simpa only [Cardinal.mk_out] using Cardinal.ord_le.mp hi⟩

/-- Block generators have the exact requested supremum; all block unions
also contribute no more than the requested number of generators. -/
theorem blockCardinals {κ : Cardinal.{u}} (hκ : κ.IsSingular) (hg : κ < 2 ^< κ) :
    ∃ (I : Type u) (X : I → Type u), #I < κ ∧ (∀ i, #(X i) < κ) ∧
      ℵ₀ ≤ 2 ^< κ ∧ #I ≤ 2 ^< κ ∧ 2 ^ #I ≤ 2 ^< κ ∧
      (∀ i, 2 ^ #(X i) ≤ 2 ^< κ) ∧
      (∀ c : Cardinal.{u}, (∀ i, 2 ^ #(X i) ≤ c) → 2 ^< κ ≤ c) := by
  obtain ⟨I, X, hI, hX, hcof⟩ := cofinalBlocks κ
  have hsmall : #I < κ := hI.trans_lt hκ.cof_ord_lt
  refine ⟨I, X, hsmall, hX, hκ.aleph0_le.trans hg.le, hsmall.le.trans hg.le,
    Cardinal.le_powerlt 2 hsmall, fun i => Cardinal.le_powerlt 2 (hX i), ?_⟩
  intro c h
  apply Cardinal.powerlt_le.mpr
  intro μ hμ
  obtain ⟨i, hi⟩ := hcof μ hμ
  exact (Cardinal.power_le_power_left (by simp : (2 : Cardinal.{u}) ≠ 0) hi).trans (h i)
end MO411865Blocks


open Cardinal Set
namespace MO411865
universe u

theorem blockBelowMeasurable {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hM : OMA.S_mo_411865.BelowFirstMeasurable κ)
    {ι : Type u} {X : ι → Type u} (hi : #ι < κ) (hx : ∀ i, #(X i) < κ) :
    OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters (Set ι) ∧
      ∀ i : ι, OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters
        (Set {x : (Σ j, X j) // x.1 = i}) := by
  refine ⟨hM _ hi.le, ?_⟩
  intro i
  apply hM
  apply (Cardinal.mk_subtype_le _).trans
  calc
    #(Σ j, X j) = Cardinal.sum (fun j => #(X j)) := Cardinal.mk_sigma X
    _ ≤ Cardinal.sum (fun _ : ι => κ) := Cardinal.sum_le_sum _ _ fun j => (hx j).le
    _ = #ι * κ := Cardinal.sum_const' ι κ
    _ ≤ κ * κ := mul_le_mul' hi.le le_rfl
    _ = κ := Cardinal.mul_eq_self hκ

/-- A sigma-algebra containing full powersets on the index and on every block. -/
theorem blockSigma (ι : Type u) (X : ι → Type u) (bound : Cardinal.{u})
    (hω : ℵ₀ ≤ bound) (hi : #ι ≤ bound) (hindex : 2 ^ #ι ≤ bound)
    (hpieces : ∀ i, 2 ^ #(X i) ≤ bound)
    (hcof : ∀ c : Cardinal.{u}, (∀ i, 2 ^ #(X i) ≤ c) → bound ≤ c)
    (hfix : bound ^ ℵ₀ = bound) :
    ∃ m : MeasurableSpace (Σ i, X i),
      letI := m
      #(Subtype (MeasurableSet : Set (Σ i, X i) → Prop)) = bound ∧
      (∀ s : Set ι, MeasurableSet (Sigma.fst ⁻¹' s : Set (Σ i, X i))) ∧
      (∀ (i : ι) (s : Set (X i)), MeasurableSet (Sigma.mk i '' s)) ∧
      OMA.S_mo_411865.SigmaComplete (Subtype (MeasurableSet : Set (Σ i, X i) → Prop)) := by
  let whole : Set ι → Set (Σ i, X i) := fun s => Sigma.fst ⁻¹' s
  let piece : (Σ i, Set (X i)) → Set (Σ i, X i) := fun p => Sigma.mk p.1 '' p.2
  let S := range whole ∪ range piece
  letI m := MeasurableSpace.generateFrom S
  have hw (s : Set ι) : MeasurableSet (whole s) :=
    MeasurableSpace.GenerateMeasurable.basic _ (Or.inl (mem_range_self _))
  have hp (i : ι) (s : Set (X i)) : MeasurableSet (Sigma.mk i '' s) :=
    MeasurableSpace.GenerateMeasurable.basic _ (Or.inr (show _ ∈ range piece from ⟨⟨i,s⟩, rfl⟩))
  have hwc : #(range whole) ≤ bound := mk_range_le.trans (by simpa using hindex)
  have hpc : #(range piece) ≤ bound := by
    apply mk_range_le.trans
    rw [mk_sigma]
    calc
      Cardinal.sum (fun i => #(Set (X i))) ≤ Cardinal.sum (fun _ : ι => bound) :=
        sum_le_sum _ _ (fun i => by simpa using hpieces i)
      _ = #ι * bound := by simp
      _ ≤ bound * bound := mul_le_mul' hi le_rfl
      _ = bound := mul_eq_self hω
  have hgen : #S ≤ bound := (mk_union_le _ _).trans
    ((add_le_add hwc hpc).trans (add_eq_self hω).le)
  have hup : #(Subtype (MeasurableSet : Set (Σ i, X i) → Prop)) ≤ bound :=
    (MeasurableSpace.cardinal_measurableSet_le S).trans
      ((power_le_power_right <| max_le hgen ((nat_lt_aleph0 2).le.trans hω)).trans hfix.le)
  have hlow : bound ≤ #(Subtype (MeasurableSet : Set (Σ i, X i) → Prop)) := by
    apply hcof
    intro i
    rw [← mk_set]
    apply mk_le_of_injective (f := fun s : Set (X i) =>
      (⟨Sigma.mk i '' s, hp i s⟩ : Subtype (MeasurableSet : Set (Σ i, X i) → Prop)))
    intro a b h
    exact (Set.image_injective.mpr sigma_mk_injective) (congrArg Subtype.val h)
  refine ⟨m, le_antisymm hup hlow, hw, hp, ?_⟩
  intro f
  refine ⟨⟨⋃ n, (f n : Set (Σ i, X i)), MeasurableSet.iUnion fun n => (f n).property⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact subset_iUnion (fun n => (f n : Set (Σ i, X i))) n
  · intro z hz
    exact iUnion_subset fun n => hz (mem_range_self n)

end MO411865

namespace BlockUF

open Set Order

theorem singleton_of_pred {Y : Type*} (hY : OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters (Set Y)) (P : Set Y → Prop)
    (hu : P univ) (hz : ¬ P ∅) (hm : ∀ s t, s ⊆ t → P s → P t)
    (hi : ∀ s t, P s → P t → P (s ∩ t)) (hd : ∀ s, P s ∨ P sᶜ)
    (hc : ∀ s : ℕ → Set Y, (∀ n, P (s n)) → P (⋂ n, s n)) :
    ∃ y : Y, P {y} := by
  let pf : IsPFilter {s : Set Y | P s} := IsPFilter.of_def ⟨univ, hu⟩
    (fun a ha b hb => ⟨a ∩ b, hi _ _ ha hb, inter_subset_left, inter_subset_right⟩)
    (fun h hs => hm _ _ h hs)
  let F := pf.toPFilter
  have hcc : ∀ (s : ℕ → Set Y) (a : Set Y), (∀ n, s n ∈ F) →
      IsGLB (range s) a → a ∈ F := by
    intro s a hs ha
    have heq : a = ⋂ n, s n := ha.unique (isGLB_iInf : IsGLB (range s) (iInf s))
    rw [heq]
    exact hc s hs
  obtain ⟨p, hp⟩ := hY F hz hd hcc
  have hpmem : p ∈ F := (hp p).2 le_rfl
  obtain ⟨y, hy⟩ : p.Nonempty := by
    by_contra hn
    have he : p = ∅ := not_nonempty_iff_eq_empty.mp hn
    exact hz (he ▸ hpmem)
  refine ⟨y, (hd {y}).resolve_right ?_⟩
  intro hh
  exact ((hp _).1 hh hy) (mem_singleton y)

/-- A set-theoretic intersection that belongs to a Boolean subalgebra is the order meet there. -/
theorem glb_inter {X : Type*} {B : BooleanSubalgebra (Set X)} (f : ℕ → B)
    (s : B) (hs : (s : Set X) = ⋂ n, (f n : Set X)) : IsGLB (range f) s := by
  constructor
  · rintro _ ⟨n,rfl⟩ x hx
    change x ∈ (s : Set X) at hx
    rw [hs] at hx
    exact mem_iInter.mp hx n
  · intro t ht x hx
    change x ∈ (s : Set X)
    rw [hs]
    exact mem_iInter.mpr fun n => ht (mem_range_self n) hx

/-- If all unions of blocks and every subset of a single block are present,
countably complete ultrafilters first choose a block and then a point of it. -/
theorem principal_of_blocks {X I : Type*} (π : X → I) (B : BooleanSubalgebra (Set X))
    (hpre : ∀ s : Set I, π ⁻¹' s ∈ B)
    (hfib : ∀ i : I, ∀ s : Set X, s ⊆ π ⁻¹' {i} → s ∈ B)
    (hI : OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters (Set I)) (hX : ∀ i : I, OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters (Set {x : X // π x = i})) :
    OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters B := by
  intro F hproper hdec hcc
  let pre (s : Set I) : B := ⟨π ⁻¹' s, hpre s⟩
  obtain ⟨i, hi⟩ := singleton_of_pred hI (fun s => pre s ∈ F)
    F.top_mem hproper
    (fun _ _ h hF => PFilter.mem_of_le (preimage_mono h) hF)
    (fun _ _ h₁ h₂ => F.inf_mem h₁ h₂)
    (fun s => hdec (pre s))
    (fun s hs => hcc (fun n => pre (s n)) (pre (⋂ n, s n)) hs
      (glb_inter _ _ preimage_iInter))
  let Y := {x : X // π x = i}
  let inc : Y → X := Subtype.val
  let embed (s : Set Y) : B := ⟨inc '' s, hfib i _ (by
    rintro _ ⟨x,_,rfl⟩
    exact x.property)⟩
  have hu : embed univ = pre {i} := by
    apply Subtype.ext
    ext x
    change (∃ y ∈ (univ : Set Y), inc y = x) ↔ π x = i
    constructor
    · rintro ⟨y,_,rfl⟩; exact y.property
    · intro hx; exact ⟨⟨x,hx⟩, trivial, rfl⟩
  have he : embed ∅ = ⊥ := Subtype.ext (image_empty inc)
  have hdis (s : Set Y) : embed s ∈ F ∨ embed sᶜ ∈ F := by
    rcases hdec (embed s) with h | h
    · exact Or.inl h
    · right
      refine PFilter.mem_of_le (x := pre {i} ⊓ (embed s)ᶜ) ?_ (F.inf_mem hi h)
      rintro x ⟨hxi,hnot⟩
      exact ⟨⟨x,hxi⟩, fun hx => hnot ⟨_,hx,rfl⟩, rfl⟩
  obtain ⟨y,hy⟩ := singleton_of_pred (hX i) (fun s => embed s ∈ F)
    (hu.symm ▸ hi) (fun h => hproper (he ▸ h))
    (fun _ _ h hF => PFilter.mem_of_le (image_mono h) hF)
    (fun s t h₁ h₂ => PFilter.mem_of_le (x := embed s ⊓ embed t) (by
      rintro _ ⟨⟨x,hxs,rfl⟩,y,hyt,hxy⟩
      have e : y = x := Subtype.val_injective hxy
      exact ⟨x, ⟨hxs,e ▸ hyt⟩,rfl⟩) (F.inf_mem h₁ h₂))
    hdis
    (fun s hs => hcc (fun n => embed (s n)) (embed (⋂ n, s n)) hs (glb_inter _ _ (by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact mem_iInter.mpr fun n => ⟨y,mem_iInter.mp hy n,rfl⟩
      · intro hx
        obtain ⟨y,_,rfl⟩ := mem_iInter.mp hx 0
        refine ⟨y,mem_iInter.mpr (fun n => ?_),rfl⟩
        obtain ⟨z,hz,hzy⟩ := mem_iInter.mp hx n
        exact Subtype.val_injective hzy ▸ hz)))
  refine ⟨embed {y}, fun b => ⟨?_,fun h => PFilter.mem_of_le h hy⟩⟩
  intro hb x hx
  obtain ⟨z,hz,rfl⟩ := hx
  have ez : z = y := mem_singleton_iff.mp hz
  subst z
  by_contra hn
  apply hproper
  refine PFilter.mem_of_le (x := embed {y} ⊓ b) ?_ (F.inf_mem hy hb)
  rintro _ ⟨⟨z,hz,rfl⟩,hzb⟩
  have ez : z = y := mem_singleton_iff.mp hz
  exact hn (ez ▸ hzb)

end BlockUF

namespace BlockUF

open Set

/-- Version for a sigma-algebra on the disjoint sum of a family. -/
theorem principal_of_measurable_blocks {I : Type*} {X : I → Type*}
    (m : MeasurableSpace (Σ i, X i))
    (hpre : ∀ s : Set I, @MeasurableSet _ m (Sigma.fst ⁻¹' s))
    (hfib : ∀ i (s : Set (X i)), @MeasurableSet _ m (Sigma.mk i '' s))
    (hI : OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters (Set I))
    (hX : ∀ i : I, OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters (Set {x : (Σ j, X j) // x.1 = i})) :
    OMA.S_mo_411865.HasOnlyPrincipalCCUltrafilters (Subtype (@MeasurableSet _ m)) := by
  letI := m
  let B : BooleanSubalgebra (Set (Σ i, X i)) := {
    carrier := {s | MeasurableSet s}
    supClosed' := fun _ hs _ ht => hs.union ht
    infClosed' := fun _ hs _ ht => hs.inter ht
    compl_mem' := fun hs => hs.compl
    bot_mem' := MeasurableSet.empty }
  apply principal_of_blocks Sigma.fst B hpre _ hI hX
  intro i s hs
  change MeasurableSet s
  convert hfib i (Sigma.mk i ⁻¹' s) using 1
  ext ⟨j,y⟩
  constructor
  · intro hy
    have hj : j = i := hs hy
    subst j
    exact ⟨y,hy,rfl⟩
  · rintro ⟨z,hz,he⟩
    exact he ▸ hz

end BlockUF
open Cardinal Set
open OMA.S_mo_411865 MO411865Blocks
universe v
theorem sigma_algebra_exists_of_fixed {κ : Cardinal.{v}} (hκ : κ.IsSingular)
    (hM : BelowFirstMeasurable κ) (hg : κ < 2 ^< κ)
    (hfixed : (2 ^< κ) ^ ℵ₀ = 2 ^< κ) :
    ∃ (B : Type v) (_ : BooleanAlgebra B),
      #B = 2 ^< κ ∧ SigmaComplete B ∧ HasOnlyPrincipalCCUltrafilters B := by
  obtain ⟨I, X, hi, hx, hω, hI, hpi, hpieces, hsup⟩ := blockCardinals hκ hg
  obtain ⟨m, hm⟩ := MO411865.blockSigma I X (2 ^< κ) hω hI hpi hpieces hsup hfixed
  letI := m
  obtain ⟨hsize, whole, piece, complete⟩ := hm
  obtain ⟨hfirst, hsecond⟩ := MO411865.blockBelowMeasurable hκ.aleph0_le hM hi hx
  exact ⟨Subtype (MeasurableSet : Set (Σ i, X i) → Prop), inferInstance, hsize, complete,
    BlockUF.principal_of_measurable_blocks m whole piece hfirst hsecond⟩

open Set Ordinal Cardinal
open scoped Cardinal

namespace CardinalArithmetic411865

universe u

lemma twoPower_le_powerlt_cof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    2 ^ κ ≤ (2 ^< κ) ^ κ.ord.cof := by
  induction κ using Cardinal.inductionOn with
  | mk α =>
    obtain ⟨_, _, hα⟩ := exists_ord_eq_type_lt α
    have : NoMaxOrder α := by
      rw [← isSuccPrelimit_type_lt_iff, ← hα]
      exact (isSuccLimit_ord hκ).isSuccPrelimit
    obtain ⟨s, hs, ht⟩ := exists_ord_cof_eq α
    have hcard : #s = (#α).ord.cof := by
      rw [hα, cof_type, ← card_ord (Order.cof α), ← ht, card_type]
    have hsum : #α ≤ Cardinal.sum (fun i : s => #(Set.Iio i.1)) := by
      apply Cardinal.mk_iUnion_le_sum_mk.trans'
      rw [← mk_univ, ← isCofinal_iff_iUnion_Iio_eq_univ.1 hs, iUnion_coe_set]
    calc
      2 ^ #α ≤ 2 ^ Cardinal.sum (fun i : s => #(Set.Iio i.1)) :=
        power_le_power_left (by simp) hsum
      _ = Cardinal.prod (fun i : s => 2 ^ #(Set.Iio i.1)) := Cardinal.power_sum _ _
      _ ≤ Cardinal.prod (fun _ : s => 2 ^< #α) :=
        prod_le_prod _ _ fun i => le_powerlt 2 (mk_Iio_lt i.1 hα)
      _ = (2 ^< #α) ^ (#α).ord.cof := by rw [prod_const', hcard]

lemma countableCof {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hcf : κ.ord.cof = ℵ₀) :
    (2 ^< κ) ^ ℵ₀ = 2 ^ κ := by
  apply le_antisymm
  · calc
      (2 ^< κ) ^ ℵ₀ ≤ (2 ^ κ) ^ ℵ₀ :=
        power_le_power_right (powerlt_le.mpr fun c hc => power_le_power_left (by simp) hc.le)
      _ = 2 ^ κ := by rw [← power_mul, mul_aleph0_eq hκ]
  · simpa [hcf] using twoPower_le_powerlt_cof hκ

lemma uncountableCof {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hδ : κ ≤ 2 ^< κ) (hcf : ℵ₀ < κ.ord.cof) : (2 ^< κ) ^ ℵ₀ = 2 ^< κ := by
  classical
  let δ := 2 ^< κ
  let X := δ.ord.ToType
  let I := κ.ord.ToType
  let rank (i : I) := (i : Ordinal).card
  let B (i : I) : Set (ℕ → X) := {f | ∀ n, (f n : Ordinal) < ((2 : Cardinal.{u}) ^ rank i).ord}
  have hω : ℵ₀ < κ := hcf.trans hκ.cof_ord_lt
  have hr (i : I) : rank i < κ := Cardinal.lt_ord.mp i.toOrd.2
  have cover (f : ℕ → X) : ∃ i, f ∈ B i := by
    have bound (n : ℕ) : ∃ b < κ, (f n : Ordinal).card < 2 ^ b := by
      by_contra! h
      exact (Cardinal.lt_ord.mp (f n).toOrd.2).not_ge (powerlt_le.mpr h)
    choose b hb hpow using bound
    let a := ⨆ n, b n
    have ha : a < κ := lift_iSup_lt_of_lt_cof_ord (by simpa using hcf) hb
    let i : I := Ordinal.ToType.mk ⟨a.ord, ord_lt_ord.mpr ha⟩
    have hi : rank i = a := by simp [rank, i, Ordinal.ToType.toOrd]
    refine ⟨i, fun n => Cardinal.lt_ord.mpr ?_⟩
    rw [hi]
    exact (hpow n).trans_le (power_le_power_left (by simp) (le_ciSup (Cardinal.bddAbove_of_small) n))
  have size (i : I) : #(B i) ≤ δ := by
    let Y := ((2 : Cardinal.{u}) ^ rank i).ord.ToType
    let g (f : B i) (n : ℕ) : Y := Ordinal.ToType.mk ⟨(f.1 n : Ordinal), f.2 n⟩
    have hg : Function.Injective g := by
      intro f f' h
      apply Subtype.ext
      funext n
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      have heq : (⟨(f.1 n : Ordinal), f.2 n⟩ : Set.Iio ((2 : Cardinal.{u}) ^ rank i).ord) =
          ⟨(f'.1 n : Ordinal), f'.2 n⟩ := Ordinal.ToType.mk.injective (congrFun h n)
      exact congrArg (fun z : Set.Iio ((2 : Cardinal.{u}) ^ rank i).ord => z.1) heq
    have hmax : max (rank i) ℵ₀ < κ := max_lt (hr i) hω
    calc
      #(B i) ≤ #(ℕ → Y) := mk_le_of_injective hg
      _ = (2 ^ rank i) ^ ℵ₀ := by simp [Y]
      _ = 2 ^ (rank i * ℵ₀) := (power_mul ..).symm
      _ ≤ 2 ^ max (rank i) ℵ₀ := power_le_power_left (by simp) (mul_le_max_of_aleph0_le_right le_rfl)
      _ ≤ δ := le_powerlt 2 hmax
  have hu : (⋃ i, B i) = Set.univ := Set.eq_univ_of_forall fun f => Set.mem_iUnion.mpr (cover f)
  have hX : #(ℕ → X) ≤ δ := by
    calc
      #(ℕ → X) = #(⋃ i, B i) := by rw [hu, mk_univ]
      _ ≤ Cardinal.sum (fun i => #(B i)) := mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : I => δ) := sum_le_sum _ _ size
      _ = κ * δ := by simp [I]
      _ = δ := mul_eq_right (hω.le.trans hδ) hδ hκ.pos.ne'
  apply le_antisymm
  · simpa [X, δ, mk_arrow] using hX
  · exact self_le_power _ one_lt_aleph0.le

lemma powerlt_fixed_iff {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hδ : κ < 2 ^< κ) (hgap : 2 ^< κ < 2 ^ κ) :
    (2 ^< κ) ^ ℵ₀ = 2 ^< κ ↔ ℵ₀ < κ.ord.cof := by
  constructor
  · intro h
    by_contra! hn
    have hl : ℵ₀ ≤ κ.ord.cof :=
      Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (isSuccLimit_ord hκ.aleph0_le))
    have e := countableCof hκ.aleph0_le (le_antisymm hn hl)
    exact hgap.ne (h.symm.trans e)
  · exact uncountableCof hκ hδ.le

end CardinalArithmetic411865

open Cardinal OMA.S_mo_411865
universe w
/-- Classification for every prescribed singular cardinal satisfying both strict inequalities. -/
theorem mo411865_classification {κ : Cardinal.{w}} (hκ : κ.IsSingular)
    (hM : BelowFirstMeasurable κ) (hg : κ < 2 ^< κ) (h2 : 2 ^< κ < 2 ^ κ) :
    (∃ (B : Type w) (_ : BooleanAlgebra B), #B = 2 ^< κ ∧
        SigmaComplete B ∧ HasOnlyPrincipalCCUltrafilters B) ↔ ℵ₀ < κ.ord.cof := by
  have fixed := CardinalArithmetic411865.powerlt_fixed_iff hκ hg h2
  constructor
  · rintro ⟨B, alg, hcard, hsig, _⟩
    letI := alg
    haveI : Infinite B := Cardinal.infinite_iff.mpr (hκ.aleph0_le.trans (hg.le.trans hcard.ge))
    apply fixed.mp
    rw [← hcard]
    exact ComfortHager.cardinal_power_of_sigma_complete hsig
  · intro hcf
    exact sigma_algebra_exists_of_fixed hκ hM hg (fixed.mpr hcf)

/-- Fixed-point cardinalities admit the required block algebra. -/
theorem construction_at_fixed_points : H2 := by
  intro κ hs hm gap fixed
  exact sigma_algebra_exists_of_fixed hs hm gap fixed

/-- The registered assertion is determined entirely by the cofinalities of the
singular cardinals satisfying the two strict inequalities. -/
theorem main_iff_no_countable_cofinality_gap :
    (type_of% @OMA.S_mo_411865.main) ↔
      ∀ κ : Cardinal.{0}, κ.IsSingular → BelowFirstMeasurable κ →
        κ < 2 ^< κ → 2 ^< κ < 2 ^ κ → ℵ₀ < κ.ord.cof := by
  constructor
  · intro h κ hs hm gap upper
    exact (mo411865_classification hs hm gap upper).mp (h κ hs hm gap upper)
  · intro h κ hs hm gap upper
    exact (mo411865_classification hs hm gap upper).mpr (h κ hs hm gap upper)

end OMA.R_mo_411865_R2
