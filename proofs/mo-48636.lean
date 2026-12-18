import OMAStatements.S_mo_48636
import Mathlib

open OMA.S_mo_48636
namespace SmithProof
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

lemma central {c : k} (M : SmithMod k c V) (v : V) :
    casimir M (M.actH v) = M.actH (casimir M v) ∧
    casimir M (M.actE v) = M.actE (casimir M v) ∧
    casimir M (M.actF v) = M.actF (casimir M v) := by
  have fe (x : V) : M.actF (M.actE x) = M.actE (M.actF x) -
      (-((3:k) • M.actH (M.actH x)) - (3:k) • M.actH x + c • x) := by
    rw [← M.comm_EF, sub_sub_cancel]
  have lin (f : V → V) (ha : ∀ x y, f (x+y) = f x + f y) :
      ∀ x y, f (x-y) = f x - f y :=
    fun x y => eq_sub_iff_add_eq.mpr (by rw [← ha, sub_add_cancel])
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [casimir, lin _ M.actH_add, lin _ M.actE_add, lin _ M.actF_add,
      M.actH_add, M.actE_add, M.actH_smul, M.actE_smul, M.actF_smul,
      M.comm_HE, M.comm_HF, fe, show ∀ x, M.actE (-x) = -M.actE x from fun x => by rw [← neg_one_smul k, M.actE_smul, neg_one_smul]] <;> module

lemma cz (h : FieldCharZero k) : CharZero k := by
  have aux (m n : ℕ) (lt : m < n) (e : (m:k) = n) : False := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_lt lt
    apply h i
    push_cast at e ⊢
    exact add_left_cancel (a := (m:k)) (by linear_combination -e)
  exact ⟨fun m n e => le_antisymm (le_of_not_gt fun t => aux n m t e.symm)
    (le_of_not_gt fun t => aux m n t e)⟩

lemma fd (h : IsFiniteDim k V) : Module.Finite k V := by
  obtain ⟨n,b,hb⟩ := h
  classical
  refine ⟨⟨Finset.univ.image b, eq_top_iff.mpr ?_⟩⟩
  intro v ht
  obtain ⟨a,rfl⟩ := hb v
  generalize hs : Submodule.span k (↑(Finset.univ.image b) : Set V) = S
  have hm (i) : b i ∈ S := by
    rw [← hs]
    exact Submodule.subset_span (by simp)
  clear hb hs ht
  induction n with
  | zero => exact S.zero_mem
  | succ n ih =>
    exact S.add_mem (S.smul_mem _ (hm 0))
      (ih (fun i => b i.succ) (fun i => a i.succ) (fun i => hm i.succ))

variable [CharZero k]

lemma endpoint (M : SmithMod k 0 V) [Module.Finite k V] (T : V → V)
    (d : k) (hd : d ≠ 0)
    (step : ∀ (x : k) (v : V), M.actH v = x • v → M.actH (T v) = (x+d) • T v)
    {x : k} {v : V} (hv : v ≠ 0) (hx : M.actH v = x • v) :
    ∃ (n : ℕ) (u : V), u ≠ 0 ∧ M.actH u = (x + n*d) • u ∧ T u = 0 := by
  let H : Module.End k V := { toFun := M.actH, map_add' := M.actH_add, map_smul' := M.actH_smul }
  by_contra! h
  have all (n : ℕ) : ∃ u : V, u ≠ 0 ∧ M.actH u = (x + n*d) • u := by
    induction n with
    | zero => exact ⟨v,hv,by simpa using hx⟩
    | succ n ih =>
      obtain ⟨u,hu,he⟩ := ih
      exact ⟨T u,h n u hu he,by simpa [add_mul,add_assoc] using step _ _ he⟩
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => x + (n:k)*d) (by
    intro m n e
    exact Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel e))))
  apply H.finite_hasEigenvalue.subset
  rintro _ ⟨n,rfl⟩
  obtain ⟨u,hu,he⟩ := all n
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (x := u) ⟨Module.End.mem_eigenspace_iff.mpr he,hu⟩

omit [CharZero k] in
lemma ef (M : SmithMod k 0 V) (hc : HasTrivialCentralChar M)
    {x : k} {v : V} (hx : M.actH v = x • v) :
    M.actE (M.actF v) = ((x+1)*x*(x-1)) • v ∧
    M.actF (M.actE v) = ((x+2)*(x+1)*x) • v := by
  have h := sub_eq_zero.mp (hc v)
  simp only [hx,M.actH_smul] at h
  constructor
  · rw [h]; module
  · have e := M.comm_EF v
    rw [h,hx,M.actH_smul,hx] at e
    rw [← sub_sub_cancel (x • (x • (x • v)) - x • v - (0:k) • (x • v)) (M.actF (M.actE v)),e]
    module

omit [CharZero k] in
lemma lineIso (M : SmithMod k 0 V) (hi : IsIrreducible M)
    (N : SmithMod k 0 k) (x : k) (hn : ∀ a, N.actH a = x*a)
    (en : ∀ a, N.actE a = 0) (fn : ∀ a, N.actF a = 0)
    (v : V) (hv : v ≠ 0) (hh : M.actH v = x • v)
    (he : M.actE v = 0) (hf : M.actF v = 0) : IsIso M N := by
  let g : k → V := fun a => a • v
  have inj : Function.Injective g := fun a b e => smul_left_injective k hv e
  have sur : Function.Surjective g := by
    refine (hi.2 (fun u => ∃ a : k, g a = u) ?_).resolve_left
      (fun h => hv (h v ⟨1,one_smul k v⟩))
    refine ⟨⟨0,zero_smul _ _⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,add_smul _ _ _⟩
    · rintro a _ ⟨b,rfl⟩; exact ⟨a*b,mul_smul _ _ _⟩
    · rintro _ ⟨a,rfl⟩; exact ⟨a*x,by simp [g,M.actH_smul,hh,mul_smul]⟩
    · rintro _ ⟨a,rfl⟩; exact ⟨0,by simp [g,M.actE_smul,he]⟩
    · rintro _ ⟨a,rfl⟩; exact ⟨0,by simp [g,M.actF_smul,hf]⟩
  let e := Equiv.ofBijective g ⟨inj,sur⟩
  have rev (u : V) : e.symm u • v = u := e.apply_symm_apply u
  refine ⟨e.symm,g,e.apply_symm_apply,e.symm_apply_apply,?_,?_,?_,?_,?_⟩
  · intro u w; apply inj; simp [g,add_smul,rev]
  · intro a u; apply inj; simp [g,mul_smul,rev]
  · intro u; apply inj
    simp only [g,rev,hn,mul_smul]
    exact (congrArg M.actH (rev u)).symm.trans (by rw [M.actH_smul,hh,smul_comm,rev])
  · intro u; apply inj
    simp only [g,rev,en,zero_smul]
    exact (congrArg M.actE (rev u)).symm.trans (by rw [M.actE_smul,he,smul_zero])
  · intro u; apply inj
    simp only [g,rev,fn,zero_smul]
    exact (congrArg M.actF (rev u)).symm.trans (by rw [M.actF_smul,hf,smul_zero])

lemma classify (M : SmithMod k 0 V) (hc : HasTrivialCentralChar M)
    (hi : IsIrreducible M) (hf : IsFiniteDim k V) (hw : HasWeightVec M) :
    IsIso M (irrepNeg1 k) ∨ IsIso M (irrepZero k) := by
  let := fd hf
  have down (x : k) (v : V) (h : M.actH v = x • v) :
      M.actH (M.actF v) = (x + -1) • M.actF v := by
    rw [M.comm_HF,h,M.actF_smul]; module
  have ez : M.actE 0 = 0 := by simpa using M.actE_smul (0:k) 0
  have fz : M.actF 0 = 0 := by simpa using M.actF_smul (0:k) 0
  have low (v : V) (h : M.actH v = (-2:k) • v) : v = 0 := by
    by_contra hv
    obtain ⟨n,u,hu,hh,ht⟩ := endpoint M _ _ (neg_ne_zero.mpr one_ne_zero) down hv h
    have e := (ef M hc hh).1.symm
    rw [ht,ez,smul_eq_zero] at e
    have bad (i : ℕ) : (n:k) + (i:k) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (n+i)
    rcases mul_eq_zero.mp (e.resolve_right hu) with e|e
    · rcases mul_eq_zero.mp e with e|e
      · apply bad 0; push_cast; linear_combination -e
      · apply bad 1; push_cast; linear_combination -e
    · apply bad 2; push_cast; linear_combination -e
  have neg (v : V) (hv : v ≠ 0) (hh : M.actH v = (-1:k) • v)
      (he : M.actE v = 0) : IsIso M (irrepNeg1 k) := by
    refine lineIso M hi _ (-1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) v hv hh he (low _ ?_)
    rw [down _ _ hh]; module
  obtain ⟨x,v,hv,hx⟩ := hw
  obtain ⟨n,u,hu,hh,he⟩ := endpoint M M.actE 1 one_ne_zero (by
    intro a w h; rw [M.comm_HE,h,M.actE_smul,add_smul,one_smul]) hv hx
  have e := (ef M hc hh).2.symm
  rw [he,fz,smul_eq_zero] at e
  rcases mul_eq_zero.mp (e.resolve_right hu) with e|e
  · rcases mul_eq_zero.mp e with e|e
    · rw [eq_neg_of_add_eq_zero_left e] at hh
      exact (hu (low _ hh)).elim
    · rw [eq_neg_of_add_eq_zero_left e] at hh
      exact Or.inl (neg u hu hh he)
  · have eu := (ef M hc hh).1
    rw [e] at hh eu
    by_cases h : M.actF u = 0
    · exact Or.inr (lineIso M hi _ 0 (fun a => (zero_mul a).symm)
        (fun _ => rfl) (fun _ => rfl) u hu hh he h)
    · exact Or.inl (neg _ h (by simpa using down _ _ hh) (by simpa using eu))

def unitSeq (k : Type) [Field k] : FinSeq k :=
  ⟨fun i => if i = 0 then 1 else 0,1,fun i hi => if_neg (by omega)⟩

omit [CharZero k] in
lemma unit_ne : unitSeq k ≠ 0 := by
  intro e
  exact one_ne_zero (show (1:k) = 0 from congrArg (fun u : FinSeq k => u.val 0) e)

omit [CharZero k] in
lemma shiftIrred (M : SmithMod k 0 (FinSeq k)) (D R : FinSeq k → FinSeq k)
    (hd : ∀ u i, (D u).val i = 0 ↔ u.val (i+1) = 0)
    (hr : ∀ u i, (R u).val (i+1) = u.val i)
    (hz : ∀ u, (R u).val 0 = 0)
    (stable : ∀ S, IsSubmod M S → (∀ u, S u → S (D u)) ∧ (∀ u, S u → S (R u))) :
    IsIrreducible M := by
  refine ⟨⟨_,unit_ne⟩,?_⟩
  intro S hs
  obtain ⟨sd,sr⟩ := stable S hs
  by_cases h : ∀ v, S v → v = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨v,hv,hn⟩ := h
  have base : S (unitSeq k) := by
    obtain ⟨n,b⟩ := v.property
    induction n generalizing v with
    | zero => exact (hn (Subtype.ext (funext fun i => b i (Nat.zero_le i)))).elim
    | succ n ih =>
      by_cases e : D v = 0
      · have tail (i : ℕ) : v.val (i+1) = 0 := (hd v i).mp (by rw [e]; rfl)
        have nz : v.val 0 ≠ 0 := by
          intro h0
          apply hn
          refine Subtype.ext (funext fun i => ?_)
          cases i with
          | zero => exact h0
          | succ i => exact tail i
        have eq : (v.val 0)⁻¹ • v = unitSeq k := by
          refine Subtype.ext (funext fun i => ?_)
          change (v.val 0)⁻¹ * v.val i = if i = 0 then 1 else 0
          cases i <;> simp [nz,tail]
        rw [← eq]
        exact hs.2.2.1 _ _ hv
      · exact ih _ (sd _ hv) e (fun i hi => (hd v i).mpr (b _ (by omega)))
  intro u
  obtain ⟨n,b⟩ := u.property
  induction n generalizing u with
  | zero =>
    rw [show u = 0 from Subtype.ext (funext fun i => b i (Nat.zero_le i))]
    exact hs.1
  | succ n ih =>
    let w : FinSeq k := ⟨fun i => u.val (i+1),n,fun i hi => b _ (by omega)⟩
    have eq : u = u.val 0 • unitSeq k + R w := by
      refine Subtype.ext (funext fun i => ?_)
      change u.val i = u.val 0 * (if i = 0 then 1 else 0) + (R w).val i
      cases i <;> simp [hz,hr,w]
    exact eq.symm ▸ (show S (u.val 0 • unitSeq k + R w) from
      hs.2.1 _ _ (hs.2.2.1 _ _ base) (sr _ (ih w (fun i hi => b _ (by omega)))))

lemma qnz (i : ℕ) : cubicQ ((i+2:ℕ):k) ≠ 0 ∧ cubicQ (-((i+2:ℕ):k)) ≠ 0 := by
  let a := ((i+1:ℕ):k) * ((i+2:ℕ):k) * ((i+3:ℕ):k)
  have ha : a ≠ 0 := by
    unfold a
    exact_mod_cast (show (i+1)*(i+2)*(i+3) ≠ 0 by positivity)
  have e : cubicQ ((i+2:ℕ):k) = a := by unfold cubicQ a; push_cast; ring
  have f : cubicQ (-((i+2:ℕ):k)) = -a := by unfold cubicQ a; push_cast; ring
  rw [e,f]
  exact ⟨ha,neg_ne_zero.mpr ha⟩

omit [CharZero k] in
lemma up (u : FinSeq k) (i : ℕ) :
    ((lowestPos1 k).actE u).val (i+1) = u.val i := rfl

lemma infiniteSeq : ¬ IsFiniteDim k (FinSeq k) := by
  intro h
  let := fd h
  let M := lowestPos1 k
  have hh : M.actH (unitSeq k) = (1:k) • unitSeq k := by
    refine Subtype.ext (funext fun i => ?_)
    change ((i+1:ℕ):k) * (unitSeq k).val i = 1 * (unitSeq k).val i
    cases i <;> simp [unitSeq]
  obtain ⟨n,u,hu,_,he⟩ := endpoint M M.actE 1 one_ne_zero (by
    intro a w hw; rw [M.comm_HE,hw,M.actE_smul,add_smul,one_smul]) unit_ne hh
  apply hu
  refine Subtype.ext (funext fun i => ?_)
  rw [← up]
  change (M.actE u).val (i+1) = 0
  rw [he]; rfl

omit [CharZero k] in
lemma simple (M : SmithMod k 0 k) : IsIrreducible M := by
  refine ⟨⟨1,one_ne_zero⟩,?_⟩
  intro S hs
  by_cases h : ∀ v, S v → v = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨v,hv,hn⟩ := h
  exact Or.inr fun w => by simpa [hn] using hs.2.2.1 (w/v) v hv

omit [CharZero k] in
lemma negChar : HasTrivialCentralChar (vermaNeg2 k) := by
  intro u
  refine Subtype.ext (funext fun i => ?_)
  let a := -((i+2:ℕ):k)
  change cubicQ a * u.val i - (a * (a * (a * u.val i)) - a * u.val i - 0 * (a * u.val i)) = 0
  unfold cubicQ
  ring

omit [CharZero k] in
lemma posChar : HasTrivialCentralChar (lowestPos1 k) := by
  intro u
  refine Subtype.ext (funext fun i => ?_)
  cases i with
  | zero =>
    let a := ((1:ℕ):k)
    change (0:k) - (a * (a * (a * u.val 0)) - a * u.val 0 - 0 * (a * u.val 0)) = 0
    simp [a]
  | succ i =>
    let a := ((i+2:ℕ):k)
    change cubicQ a * u.val (i+1) -
      (a * (a * (a * u.val (i+1))) - a * u.val (i+1) - 0 * (a * u.val (i+1))) = 0
    unfold cubicQ
    ring

end SmithProof
open SmithProof

theorem OMA.solution : type_of% @OMA.S_mo_48636.main := by
  refine ⟨fun _ _ _ _ _ _ M v => central M v, ?_, ?_, ?_⟩
  · intro k _ h
    let := cz h
    refine ⟨?_,?_,simple _,simple _,?_,?_,fun _ _ _ M => classify M⟩
    · intro v; simp [casimir,irrepNeg1]
    · intro v; simp [casimir,irrepZero]
    · exact ⟨1,fun _ => 1,fun v => ⟨fun _ => v,by simp [finSum]⟩⟩
    · rintro ⟨f,g,hg,_,_,_,hh,_⟩
      have inj : Function.Injective f := Function.LeftInverse.injective hg
      have e := inj ((hh 1).trans (hh 0).symm)
      simp [irrepNeg1] at e
  · refine ⟨(0,1,2),(0,2,1),?_⟩
    unfold IsSYT21
    decide
  · intro k _ h
    let := cz h
    let A := vermaNeg2 k
    let B := lowestPos1 k
    refine ⟨negChar,posChar,shiftIrred A A.actE A.actF ?_ (fun _ _ => rfl)
      (fun _ => rfl) (fun _ s => s.2.2.2.2),
      shiftIrred B B.actF B.actE ?_ up (fun _ => rfl) (fun _ s => s.2.2.2.2.symm),
      infiniteSeq,?_⟩
    · intro u i
      change cubicQ (-((i+2:ℕ):k)) * u.val (i+1) = 0 ↔ _
      simp only [mul_eq_zero, false_or, (qnz (k := k) i).2]
    · intro u i
      change cubicQ ((i+2:ℕ):k) * u.val (i+1) = 0 ↔ _
      simp only [mul_eq_zero, false_or, (qnz (k := k) i).1]
    · rintro ⟨f,g,hg,_,_,hs,_,he,_⟩
      have inj : Function.Injective f := Function.LeftInverse.injective hg
      have z : f 0 = 0 := by simpa using hs (0:k) 0
      have a : (vermaNeg2 k).actE (unitSeq k) = 0 := by
        refine Subtype.ext (funext fun i => ?_)
        change cubicQ (-((i+2:ℕ):k)) * (unitSeq k).val (i+1) = 0
        simp [unitSeq]
      have e := he (unitSeq k)
      rw [a,z] at e
      apply unit_ne (k := k)
      apply inj
      rw [z]
      refine Subtype.ext (funext fun i => ?_)
      rw [← up,← e]
      rfl
