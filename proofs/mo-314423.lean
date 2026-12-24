import OMAStatements.S_mo_314423
import Mathlib

open OMA.S_mo_314423 Equiv
namespace Cyc
variable {n m : ℕ}

lemma step (c : Perm (Fin (n+1))) (k : ℕ) (x : Fin (n+1)) :
    (c ^ (k+1)) x = c ((c ^ k) x) := by rw [pow_succ']; rfl

lemma std (k : Fin (n+1)) : (stdCycle n ^ k.val) 0 = k := by
  obtain ⟨k,h⟩ := k
  induction k with
  | zero => simp
  | succ k ih =>
    change (stdCycle n ^ (k+1)) 0 = _
    rw [step, ih (by omega)]
    simp [stdCycle, rot, show k ≠ n by omega]

lemma ez (s : Perm (Fin n)) : extendPerm s 0 = 0 := rfl
lemma es (s : Perm (Fin n)) (x : Fin n) :
    extendPerm s x.succ = (s x).succ := by simp [extendPerm]

lemma orbit (s : Perm (Fin n)) (k : Fin (n+1)) :
    (permToCycle s ^ k.val) 0 = extendPerm s k := by
  rw [permToCycle, conj_pow, Perm.mul_apply, Perm.mul_apply,
    show (extendPerm s)⁻¹ 0 = 0 from (extendPerm s).symm_apply_eq.mpr (ez s).symm, std]

lemma fromAny {c : Perm (Fin (n+1))} (h : IsFullCycle c) (x y : Fin (n+1)) :
    ∃ k : Fin (n+1), (c ^ k.val) x = y := by
  obtain ⟨a,rfl⟩ := h x
  obtain ⟨b,hb⟩ := h ((c ^ a.val).symm y)
  exact ⟨b, by rw [← Perm.mul_apply, ← pow_add, Nat.add_comm b.val, pow_add,
    Perm.mul_apply, hb, Equiv.apply_symm_apply]⟩

lemma spread {c : Perm (Fin (n+1))} (h : IsFullCycle c)
    (P : Fin (n+1) → Prop) (x : Fin (n+1)) (hx : P x)
    (hs : ∀ a, P a → P (c a)) (y : Fin (n+1)) : P y := by
  obtain ⟨k,rfl⟩ := fromAny h x y
  suffices ∀ t : ℕ, P ((c ^ t) x) from this _
  intro t
  induction t with
  | zero => exact hx
  | succ t ih => rw [step]; exact hs _ ih

lemma bounded {c : Perm (Fin (n+1))} {y : Fin (n+1)}
    (h : ∃ t : ℕ, (c ^ t) 0 = y) : ∃ k : Fin (n+1), (c ^ k.val) 0 = y := by
  let t := Nat.find h
  have ht : (c ^ t) 0 = y := Nat.find_spec h
  let f := fun i : Fin (t+1) => (c ^ i.val) 0
  have aux (i j : Fin (t+1)) (e : f i = f j) : i.val ≤ j.val := by
    by_contra! hh
    apply Nat.find_min h (show j.val + (t-i.val) < t by omega)
    rw [Nat.add_comm j.val, pow_add, Perm.mul_apply, ← show (c ^ i.val) 0 = (c ^ j.val) 0 from e,
      ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega : i.val ≤ t), ht]
  have hi : Function.Injective f := fun i j e => Fin.ext (le_antisymm (aux i j e) (aux j i e.symm))
  have := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin] at this
  exact ⟨⟨t,by omega⟩,ht⟩

lemma onto {c : Perm (Fin (n+1))} (h : IsFullCycle c) :
    ∃ s : Perm (Fin n), permToCycle s = c := by
  let e := Equiv.ofBijective (fun i : Fin (n+1) => (c ^ i.val) 0)
    ⟨Finite.injective_iff_surjective.mpr h,h⟩
  have e0 : e 0 = 0 := rfl
  have hn (i : Fin n) : e i.succ ≠ 0 :=
    fun he => Fin.succ_ne_zero i (e.injective (he.trans e0.symm))
  let f := fun i : Fin n => (e i.succ).pred (hn i)
  have hf (i : Fin n) : (f i).succ = e i.succ := Fin.succ_pred _ _
  have hi : Function.Injective f := by
    intro i j hij
    apply Fin.succ_injective
    apply e.injective
    rw [← hf, ← hf, hij]
  let s := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  have he (k : Fin (n+1)) : (permToCycle s ^ k.val) 0 = e k := by
    rw [orbit]
    cases k using Fin.cases with
    | zero => rfl
    | succ i => rw [es]; exact hf i
  have he' (i : Fin n) : permToCycle s (e i.castSucc) = c (e i.castSucc) := by
    have hh := he i.succ
    rw [Fin.val_succ, step] at hh
    rw [← he, Fin.val_castSucc, hh, show (permToCycle s ^ i.val) 0 = e i.castSucc from he i.castSucc]
    exact step c i.val 0
  refine ⟨s, ?_⟩
  ext x : 1
  obtain ⟨k,rfl⟩ := e.surjective x
  cases k using Fin.lastCases with
  | cast i => exact he' i
  | last =>
    obtain ⟨j,hj⟩ := e.surjective (c.symm (permToCycle s (e (Fin.last n))))
    have eq := (c.eq_symm_apply.mp hj)
    cases j using Fin.lastCases with
    | last => exact eq.symm
    | cast i =>
      rw [← he'] at eq
      exact False.elim (Fin.castSucc_ne_last i (e.injective ((permToCycle s).injective eq)))

lemma period (n : ℕ) : rot n ^ (n+1) = 1 := by
  have hz : (stdCycle n ^ (n+1)) 0 = 0 := by
    rw [step, show (stdCycle n ^ n) 0 = Fin.last n from std (Fin.last n)]
    simp [stdCycle,rot]
  have hp : stdCycle n ^ (n+1) = 1 := by
    ext x : 1
    change _ = x
    calc
      _ = (stdCycle n ^ (n+1)) ((stdCycle n ^ x.val) 0) := by rw [std]
      _ = x := by rw [← Perm.mul_apply, ← pow_add, Nat.add_comm (n+1) x.val,
        pow_add, Perm.mul_apply, hz, std]
  change (rot n)⁻¹ ^ (n+1) = 1 at hp
  simpa using hp

def L (m : ℕ) (i : Fin (n+1)) (x : Fin (n+2)) : Fin (n+m+2) :=
  if h : x.val ≤ i.val then ⟨x.val,by omega⟩ else ⟨x.val+m,by omega⟩

def R (i : Fin (n+1)) (y : Fin (m+2)) : Fin (n+m+2) :=
  ⟨i.val+y.val,by omega⟩

lemma cover (i : Fin (n+1)) (P : Fin (n+m+2) → Prop)
    (hl : ∀ x, x ≠ i.succ → P (L m i x)) (hr : ∀ y, y ≠ 0 → P (R i y)) :
    ∀ z, P z := by
  intro z
  obtain ⟨x,rfl⟩ := (spliceEquiv n m i).surjective z
  cases x with
  | inl x => exact hl _ x.property
  | inr y => exact hr _ y.property

section
variable {c : Perm (Fin (n+2))} {d : Perm (Fin (m+2))} {i : Fin (n+1)}
    {u : c i.succ ≠ i.succ} {v : d 0 ≠ 0}

lemma left (x : Fin (n+2)) (hx : x ≠ i.succ) :
    cycleComp c d i u v (L m i x) =
    if c x = i.succ then R i (d 0) else L m i (c x) := by
  change spliceEquiv n m i (splicePerm c d i u v ((spliceEquiv n m i).symm
    (spliceEquiv n m i (.inl ⟨x,hx⟩)))) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : c x = i.succ
  · rw [if_pos h]; simp only [splicePerm, Equiv.coe_fn_mk, dif_pos h]; rfl
  · rw [if_neg h]; simp only [splicePerm, Equiv.coe_fn_mk, dif_neg h]; rfl

lemma right (y : Fin (m+2)) (hy : y ≠ 0) :
    cycleComp c d i u v (R i y) =
    if d y = 0 then L m i (c i.succ) else R i (d y) := by
  change spliceEquiv n m i (splicePerm c d i u v ((spliceEquiv n m i).symm
    (spliceEquiv n m i (.inr ⟨y,hy⟩)))) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : d y = 0
  · rw [if_pos h]; simp only [splicePerm, Equiv.coe_fn_mk, dif_pos h]; rfl
  · rw [if_neg h]; simp only [splicePerm, Equiv.coe_fn_mk, dif_neg h]; rfl

lemma full (hc : IsFullCycle c) (hd : IsFullCycle d) :
    IsFullCycle (cycleComp c d i u v) := by
  let D := cycleComp c d i u v
  let P := fun z => ∃ t : ℕ, (D ^ t) 0 = z
  have hs (z) (hz : P z) : P (D z) := by
    obtain ⟨t,rfl⟩ := hz
    exact ⟨t+1,step _ _ _⟩
  have inner (h : P (R i (d 0))) : ∀ y, y ≠ 0 → P (R i y) := by
    have H := spread hd (fun y => y ≠ 0 → P (R i y)) 0 (by simp) (by
      intro y hy hn
      by_cases e : y = 0
      · subst y; exact h
      · have t := hs _ (hy e)
        unfold D at t
        rwa [right y e, if_neg hn] at t)
    exact H
  let Q := fun x => P (if x = i.succ then R i (d 0) else L m i x)
  have H : ∀ x, Q x := by
    apply spread hc Q 0
    · simp [Q,L]; exact ⟨0,rfl⟩
    intro x hx
    unfold Q at *
    by_cases e : x = i.succ
    · subst x
      rw [if_pos rfl] at hx
      rw [if_neg u]
      have hn : d.symm 0 ≠ 0 := fun he => v (by simpa [he] using d.apply_symm_apply 0)
      have t := hs _ (inner hx _ hn)
      unfold D at t
      rwa [right _ hn, Equiv.apply_symm_apply, if_pos rfl] at t
    · rw [if_neg e] at hx
      exact (left (u := u) (v := v) x e) ▸ hs _ hx
  intro z
  apply bounded
  apply cover i P _ _ z
  · intro x hx; simpa only [Q, if_neg hx] using H x
  · apply inner; simpa [Q] using H i.succ
end

lemma lv (i : Fin (n+1)) (x : Fin (n+2)) :
    (L m i x).val = if x.val ≤ i.val then x.val else x.val+m := by
  unfold L; split <;> simp_all

lemma rv (x : Fin (n+1)) :
    (rot n x).val = if x.val = 0 then n else x.val-1 := by
  simp only [rot,Equiv.coe_fn_mk]; split <;> simp_all

def T (n m : ℕ) (z : Fin (n+m+2)) : Fin (m+n+2) :=
  ((rot (n+m+1)) z).cast (by omega)

lemma tl (x : Fin (n+2)) (h : x ≠ (0 : Fin (n+1)).succ) :
    T n m (L m 0 x) = R (Fin.last m) (rot (n+1) x) := by
  apply Fin.ext
  simp only [T,Fin.val_cast,lv,rv,R,Fin.val_last]
  have hn : x.val ≠ 1 := fun e => h (Fin.ext e)
  by_cases e : x.val = 0
  · simp [e]; omega
  · rw [if_neg (Nat.not_le.mpr (Nat.pos_of_ne_zero e) : ¬ x.val ≤ (0 : Fin (n+1)).val), if_neg (by omega : x.val+m ≠ 0), if_neg e]
    omega

lemma tr (y : Fin (m+2)) (_h : y ≠ 0) :
    T n m (R 0 y) = L n (Fin.last m) (rot (m+1) y) := by
  apply Fin.ext
  simp only [T,Fin.val_cast,lv,rv,R,Fin.val_last,Fin.val_zero]
  split_ifs <;> omega

lemma sl (j : Fin (n+1)) (x : Fin (n+3)) (_h : x ≠ j.succ.succ) :
    rot (n+1+m+1) (L m j.succ x) = L m j.castSucc (rot (n+2) x) := by
  apply Fin.ext
  simp only [lv,rv,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> omega

lemma sr (j : Fin (n+1)) (y : Fin (m+2)) (_h : y ≠ 0) :
    rot (n+1+m+1) (R j.succ y) = R j.castSucc y := by
  apply Fin.ext
  simp [R,rot]

lemma rz (n : ℕ) : rot (n+1) 0 = (Fin.last n).succ := rfl
lemma rs (i : Fin (n+1)) : rot (n+1) i.succ = i.castSucc := by
  apply Fin.ext; simp [rot]

lemma ca (p c : Perm (Fin (n+1))) (x : Fin (n+1)) :
    conjAct p c (p x) = p (c x) := by simp [conjAct]

lemma ef (f : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    extFrame f i.succ = f i := by simp [extFrame]

lemma act (p : Perm (Fin (n+2))) (f : Fin (n+1) → ℤ) (x : Fin (n+2)) :
    extFrame (frameAct p f) x = extFrame f (p.symm x) - extFrame f (p.symm 0) := by
  cases x using Fin.cases with
  | zero => simp [extFrame]
  | succ i => rw [ef]; rfl

lemma ar (f : Fin (n+1) → ℤ) (x : Fin (n+2)) :
    extFrame (frameAct (rot (n+1)) f) (rot (n+1) x) = extFrame f x - f 0 := by
  rw [act,Equiv.symm_apply_apply, show (rot (n+1)).symm 0 = (0 : Fin (n+1)).succ by
    apply (rot _).symm_apply_eq.mpr; rw [rs]; rfl, ef]

lemma fl (f : Fin (n+1) → ℤ) (g : Fin (m+1) → ℤ) (i : Fin (n+1))
    (x : Fin (n+2)) (h : x ≠ i.succ) :
    extFrame (frameComp f g i) (L m i x) = extFrame f x := by
  have E : (spliceEquiv n m i).symm (L m i x) = .inl ⟨x,h⟩ :=
    (spliceEquiv n m i).symm_apply_apply (.inl ⟨x,h⟩)
  generalize L m i x = z at *
  cases z using Fin.cases with
  | zero =>
    have H : (spliceEquiv n m i).symm 0 = .inl ⟨0,(Fin.succ_ne_zero i).symm⟩ := by
      apply (spliceEquiv n m i).symm_apply_eq.mpr
      change 0 = L m i 0
      simp [L]
    rw [H] at E
    have := congrArg Subtype.val (Sum.inl.inj E)
    rw [← show 0 = x from this]; rfl
  | succ j => rw [ef]; unfold frameComp; rw [E]

lemma fr (f : Fin (n+1) → ℤ) (g : Fin (m+1) → ℤ) (i : Fin (n+1))
    (y : Fin (m+2)) (h : y ≠ 0) :
    extFrame (frameComp f g i) (R i y) = f i + extFrame g y := by
  have E : (spliceEquiv n m i).symm (R i y) = .inr ⟨y,h⟩ :=
    (spliceEquiv n m i).symm_apply_apply (.inr ⟨y,h⟩)
  have hn : R i y ≠ 0 := by
    have hy : y.val ≠ 0 := fun e => h (Fin.ext e)
    intro he; have hh := congrArg Fin.val he; simp [R] at hh; omega
  generalize R i y = z at *
  cases z using Fin.cases with
  | zero => contradiction
  | succ j => rw [ef]; unfold frameComp; rw [E]

lemma l0 (i : Fin (n+1)) (x : Fin (n+2)) : L 0 i x = x := by
  apply Fin.ext; simp [lv]

lemma r1 (i : Fin (n+1)) : R i (0 : Fin 1).succ = i.succ := rfl

lemma zeroL (m : ℕ) (i : Fin (n+1)) : L m i 0 = 0 := by simp [L]

lemma castR (y : Fin (m+2)) : y.cast (show m+2 = 0+m+2 by omega) = R 0 y := by
  apply Fin.ext; simp [R]

lemma nz (x : Fin (n+2)) (h : x ≠ (0 : Fin (n+1)).succ) :
    rot (n+1) x ≠ 0 := by
  have E : rot (n+1) (0 : Fin (n+1)).succ = 0 := by rw [rs]; rfl
  exact fun e => h ((rot _).injective (e.trans E.symm))

lemma lastF (g : Fin (m+1) → ℤ) :
    frameAct (rot (m+1)) g (Fin.last m) = -g 0 := by
  rw [← ef (frameAct (rot (m+1)) g) (Fin.last m), ← rz, ar]; simp [extFrame]

lemma first (n : ℕ) : rot (n+1) (0 : Fin (n+1)).succ = 0 := by rw [rs]; rfl

lemma shift (j : Fin (n+1)) : rot (n+2) j.succ.succ = j.castSucc.succ := by
  rw [rs]; rfl

lemma injNe {α : Type} (p : Perm α) {x y z : α} (e : p y = z) (h : x ≠ y) :
    p x ≠ z := fun a => h (p.injective (a.trans e.symm))

lemma castS {a b : ℕ} (h : a+2 = b+2) (j : Fin (a+1)) :
    j.succ.cast h = (j.cast (show a+1 = b+1 by omega)).succ := rfl

end Cyc
open Cyc

theorem OMA.solution : type_of% @OMA.S_mo_314423.main := by
  refine ⟨?_, ?_, period, fun _ _ _ _ _ _ _ => full, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, fun _ => onto, ?_⟩
    · intro s y
      exact ⟨(extendPerm s).symm y, by rw [orbit, Equiv.apply_symm_apply]⟩
    · intro s t e
      ext i : 1
      apply Fin.succ_injective
      rw [← es, ← es, ← orbit, ← orbit, e]
    · intro p s
      have E : extendPerm (p*s) = extendPerm p * extendPerm s := by
        ext x : 1
        cases x using Fin.cases <;> simp [Perm.mul_apply,ez,es]
      simp [conjAct,permToCycle,E,mul_assoc]
  · intro n p c hc y
    obtain ⟨k,hk⟩ := fromAny hc (p.symm 0) (p.symm y)
    exact ⟨k,by rw [conjAct,conj_pow,Perm.mul_apply,Perm.mul_apply,show p⁻¹ 0 = p.symm 0 from rfl,hk,Equiv.apply_symm_apply]⟩
  · intro n c i u v
    ext z : 1
    by_cases h : z = i.succ
    · subst z
      have H := right (u := u) (v := v) (0 : Fin 1).succ (Fin.succ_ne_zero _)
      rw [r1,if_pos (by decide : stdCycle 1 (0 : Fin 1).succ = 0),l0] at H
      exact H
    · have H := left (u := u) (v := v) z h
      rw [l0,l0,show stdCycle 1 0 = (0 : Fin 1).succ by decide,r1] at H
      split at H <;> grind
  · intro m c u v z
    by_cases h : z = 0
    · subst z
      have H := left (u := u) (v := v) 0 (Fin.succ_ne_zero _).symm
      rw [zeroL,if_pos (by decide : stdCycle 1 0 = (0 : Fin 1).succ)] at H
      rw [Fin.cast_zero,H,← castR,Fin.val_cast]
    · rw [castR,right _ h]
      split
      · next e => rw [e,show stdCycle 1 (0 : Fin 1).succ = 0 by decide,zeroL]; rfl
      · rw [← castR,Fin.val_cast]
  · intro n m c d u v u' v' z
    obtain ⟨z,rfl⟩ := (rot (n+m+1)).surjective z
    rw [ca]
    suffices T n m (cycleComp c d 0 u v z) =
        cycleComp _ _ _ u' v' (T n m z) from congrArg Fin.val this
    revert z
    apply cover (0 : Fin (n+1)) (m := m)
    · intro x hx
      rw [left x hx,tl x hx,right _ (nz x hx),ca]
      by_cases h : c x = (0 : Fin (n+1)).succ
      · rw [if_pos h,h,first,if_pos rfl,tr _ v]
        exact congrArg (L n (Fin.last m)) (by rw [← rz, ca])
      · rw [if_neg h,if_neg (nz _ h),tl _ h]
    · intro y hy
      rw [right y hy,tr y hy,left _ (injNe _ (rz m) hy),ca]
      by_cases h : d y = 0
      · rw [if_pos h,h,rz,if_pos rfl,tl _ u]
        exact congrArg (R (Fin.last m) (m := n)) (by rw [← first n, ca])
      · rw [if_neg h,if_neg (injNe _ (rz m) h),tr _ h]
  · intro n m c d j u v u' z
    obtain ⟨z,rfl⟩ := (rot (n+1+m+1)).surjective z
    rw [ca]
    apply congrArg Fin.val
    revert z
    apply cover j.succ (m := m)
    · intro x hx
      rw [left x hx,sl j x hx,left _ (injNe _ (shift j) hx),ca]
      by_cases h : c x = j.succ.succ
      · rw [if_pos h,h,shift,if_pos rfl,sr j _ v]
      · rw [if_neg h,if_neg (injNe _ (shift j) h),sl j _ h]
    · intro y hy
      rw [right y hy,sr j y hy,right _ hy]
      by_cases h : d y = 0
      · rw [if_pos h,if_pos h,sl j _ u]
        exact congrArg (L m j.castSucc) (by rw [← shift j,ca])
      · rw [if_neg h,if_neg h,sr j _ h]
  · intro n p q f
    constructor
    · funext i
      change extFrame f i.succ - 0 = f i
      rw [ef,sub_zero]
    · funext i
      rw [frameAct,frameAct,act,act]
      change extFrame f (q.symm (p.symm i.succ)) - extFrame f (q.symm (p.symm 0)) = _
      omega
  · intro n p f j
    simp [frameAct,extendPerm,extFrame]
  · intro n f i
    funext j
    by_cases h : j = i
    · subst j
      have H := fr f (fun _ : Fin 1 => (0 : ℤ)) i (0 : Fin 1).succ (Fin.succ_ne_zero _)
      rw [r1,ef,ef,add_zero] at H
      exact H
    · have H := fl f (fun _ : Fin 1 => (0 : ℤ)) i j.succ (by simpa using h)
      rw [l0,ef,ef] at H
      exact H
  · intro m g j
    have H := fr (fun _ : Fin 1 => (0 : ℤ)) g 0 j.succ (Fin.succ_ne_zero _)
    rw [← castR,castS,ef,ef,zero_add (g j)] at H
    exact H
  · intro n m f g j
    have base : frameComp f g 0 0 = f 0 + g 0 := by
      have H := fr f g 0 (0 : Fin (m+1)).succ (Fin.succ_ne_zero _)
      rw [ef] at H
      exact H
    suffices ∀ z, extFrame (frameAct (rot (n+m+1)) (frameComp f g 0)) z =
        extFrame (frameComp (frameAct (rot (m+1)) g) (frameAct (rot (n+1)) f)
          (Fin.last m)) (z.cast (by omega)) by
      simpa only [castS,ef] using this j.succ
    intro z
    obtain ⟨z,rfl⟩ := (rot (n+m+1)).surjective z
    rw [ar,base]
    change _ = extFrame _ (T n m z)
    revert z
    apply cover (0 : Fin (n+1)) (m := m)
    · intro x hx
      rw [fl _ _ _ _ hx,tl _ hx,fr _ _ _ _ (nz _ hx),ar,lastF]
      omega
    · intro y hy
      rw [fr _ _ _ _ hy,tr _ hy,fl _ _ _ _ (injNe _ (rz m) hy),ar]
      omega
  · intro n m f g j k
    have h : (0 : Fin (n+2)).succ ≠ j.succ.succ := fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e.symm)
    have base : frameComp f g j.succ 0 = f 0 := by
      have H := fl f g j.succ _ h
      rw [show L m j.succ (0 : Fin (n+2)).succ = (0 : Fin (n+1+m+1)).succ by
        apply Fin.ext; simp [lv],ef,ef] at H
      exact H
    suffices ∀ z, extFrame (frameAct (rot (n+1+m+1)) (frameComp f g j.succ)) z =
        extFrame (frameComp (frameAct (rot (n+2)) f) g j.castSucc) z by
      simpa only [ef] using this k.succ
    intro z
    obtain ⟨z,rfl⟩ := (rot (n+1+m+1)).surjective z
    rw [ar,base]
    revert z
    apply cover j.succ (m := m)
    · intro x hx
      rw [fl _ _ _ _ hx,sl j _ hx,fl _ _ _ _ (injNe _ (shift j) hx),ar]
    · intro y hy
      have H := ar f j.succ.succ
      rw [shift,ef,ef] at H
      rw [fr _ _ _ _ hy,sr j _ hy,fr _ _ _ _ hy,H]
      omega
