import OMAStatements.S_mo_486520
import Mathlib

-- Problem: mo-486520
-- Upstream: https://mathoverflow.net/questions/486520
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_486520
namespace OMA.Aux_mo_486520
variable {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M)

def op (k : ℕ) : M →+ M :=
  AddMonoidHom.mk' (iterAct S k) (by
    intro x y
    unfold iterAct
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, S.map_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply'])

lemma ia (k : ℕ) (x y : M) :
    iterAct S k (x+y) = iterAct S k x + iterAct S k y :=
  map_add (op S k) x y

lemma iz (k : ℕ) : iterAct S k 0 = 0 := map_zero (op S k)

lemma joinSum (a b : ℕ) (x : M) :
    normSum S (a+b) x = normSum S a x + iterAct S a (normSum S b x) := by
  induction b with
  | zero => simp [normSum, iz]
  | succ b ih =>
    rw [← Nat.add_assoc, normSum, ih, normSum, ia, add_assoc]
    simp only [iterAct, Function.iterate_add_apply]

lemma wrap (a b : Fin d) (h : ¬ a.val + b.val < d) :
    (a.val+b.val)%d = a.val+b.val-d := by
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

def law (p : M) (f : Fin d → M) : Prop :=
  ∀ a b : Fin d, f a + iterAct S a.val (f b) =
    f ⟨(a.val+b.val)%d, Nat.mod_lt _ (Nat.zero_le a.val |>.trans_lt a.isLt)⟩ + kalethaCocycle p a b

lemma sums (x : M) : law S (normSum S d x) (fun a => normSum S a.val x) := by
  intro a b
  simp only [← joinSum, kalethaCocycle]
  split
  next h => rw [Nat.mod_eq_of_lt h, add_zero]
  next h =>
    rw [wrap a b h, add_comm _ (normSum S d x)]
    have e := joinSum S d (a.val+b.val-d) x
    rw [show d+(a.val+b.val-d) = a.val+b.val by omega] at e
    exact e.trans (congrArg (normSum S d x + ·) (S.iter_d _))

lemma recover (hd : 1 < d) (p : M) (f : Fin d → M) (h : law S p f) :
    normSum S d (f ⟨1,hd⟩) = p ∧ ∀ a, f a = normSum S a.val (f ⟨1,hd⟩) := by
  let z : Fin d := ⟨0, by omega⟩
  have hz : f z = 0 := by
    have e := h z z
    change f z + f z = f ⟨(0+0)%d,_⟩ + (if 0+0 < d then 0 else p) at e
    rw [if_pos (by omega), show (⟨(0+0)%d,_⟩ : Fin d) = z by ext; simp [z]] at e
    exact add_left_cancel e
  have allf (n : ℕ) (hn : n < d) : f ⟨n,hn⟩ = normSum S n (f ⟨1,hd⟩) := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      have e := h ⟨n, by omega⟩ ⟨1,hd⟩
      simp only [kalethaCocycle, Nat.mod_eq_of_lt hn, if_pos hn, add_zero] at e
      rw [normSum, ← ih (by omega)]
      exact e.symm
  refine ⟨?_, fun a => allf a.val a.isLt⟩
  have e := h ⟨d-1, by omega⟩ ⟨1,hd⟩
  have ed : d-1+1 = d := by omega
  simp only [kalethaCocycle, ed, Nat.mod_self, lt_self_iff_false, if_false] at e
  rw [allf, show f ⟨0,_⟩ = 0 from hz, zero_add, ← normSum, Nat.succ_eq_add_one, ed] at e
  exact e

lemma criterion (hd : 0 < d) (p : M) :
    IsCoboundary2 S (kalethaCocycle p) ↔ ∃ x, normSum S d x = p := by
  constructor
  · rintro ⟨f,h⟩
    by_cases h1 : 1 < d
    · refine ⟨f ⟨1,h1⟩, (recover S h1 p f ?_).1⟩
      intro a b
      rw [h a b]
      abel
    · refine ⟨p, ?_⟩
      have : d = 1 := by omega
      subst d
      exact zero_add _
  · rintro ⟨x,rfl⟩
    refine ⟨fun a => normSum S a.val x, ?_⟩
    intro a b
    have e := sums S x a b
    rw [← add_left_cancel_iff (a := normSum S ((a.val+b.val)%d) x)]
    exact e.symm.trans (by abel)

lemma fixed (p : M) (hp : S.act p = p) (n : ℕ) : iterAct S n p = p := by
  unfold iterAct
  exact Function.iterate_fixed hp n

lemma carry (p : M) (hp : S.act p = p) : IsCocycle2 S (kalethaCocycle p) := by
  intro a b c
  have em (i j : Fin d) : (i.val+j.val)%d =
      if i.val+j.val < d then i.val+j.val else i.val+j.val-d := by
    split
    next h => exact Nat.mod_eq_of_lt h
    next h => exact wrap i j h
  simp only [kalethaCocycle, em a b, em b c]
  split_ifs <;> first | omega | simp [iz, fixed S p hp]

lemma oneLaw (f : Fin d → M) : IsCocycle1 S f ↔ law S 0 f := by
  unfold IsCocycle1 law
  simp only [kalethaCocycle, ite_self, add_zero, eq_comm]

lemma mkOne (m : M) (hm : normSum S d m = 0) :
    IsCocycle1 S (fun a => normSum S a.val m) := by
  apply (oneLaw S _).mpr
  rw [← hm]
  exact sums S m

lemma telescope (x : M) (n : ℕ) :
    normSum S n (S.act x - x) = iterAct S n x - x := by
  induction n with
  | zero => exact (sub_self x).symm
  | succ n ih =>
    rw [normSum, ih, show iterAct S n (S.act x - x) =
      iterAct S (n+1) x - iterAct S n x from map_sub (op S n) (S.act x) x]
    abel

lemma firstSum (m : M) : normSum S 1 m = m := zero_add m

lemma additive (x y : M) (n : ℕ) :
    normSum S n (x+y) = normSum S n x + normSum S n y := by
  induction n with
  | zero => simp [normSum]
  | succ n ih => simp only [normSum, ih, ia]; abel

end OMA.Aux_mo_486520
open OMA.Aux_mo_486520

theorem OMA.solution : type_of% @OMA.S_mo_486520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd A _ S p hp
    exact ⟨carry S p hp, criterion S hd p⟩
  · intro d hd A _ S p v va vi vp h
    obtain ⟨x,hx⟩ := (criterion S (by omega) p).mp h
    have vit (n : ℕ) : v (iterAct S n x) = v x := by
      unfold iterAct
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', vi, ih]
    have vs (n : ℕ) : v (normSum S n x) = (n : ℤ) * v x := by
      induction n with
      | zero =>
        have e := va 0 0
        simp at e
        simpa [normSum] using e
      | succ n ih => rw [normSum, va, ih, vit, Nat.cast_succ, add_mul, one_mul]
    have e := vs d
    rw [hx, vp] at e
    have hu : (d : ℤ) ∣ 1 := ⟨v x,e⟩
    have hl := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hu
    omega
  · intro d _ M A T _ _ _ SM SA ST P p hp
    let F : M →+ T := AddMonoidHom.mk' (fun x => P.pair x p)
      (fun x y => P.map_add_left x y p)
    have equiv (x : M) : ST.act (F x) = F (SM.act x) := by
      change ST.act (P.pair x p) = P.pair (SM.act x) p
      rw [P.equivariant, hp]
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      have ei (n : ℕ) : iterAct ST n (F m) = F (iterAct SM n m) := by
        unfold iterAct
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih, equiv, Function.iterate_succ_apply']
      have es (n : ℕ) : normSum ST n (F m) = F (normSum SM n m) := by
        induction n with
        | zero => exact (map_zero F).symm
        | succ n ih => rw [normSum, ih, ei, normSum, map_add]
      apply mkOne ST (F m)
      rw [es, hm, map_zero]
    · intro x y a
      unfold explicitTN
      rw [P.map_add_left, additive]
    · intro x
      refine ⟨F x, fun a => ?_⟩
      change normSum ST a.val (F (SM.act x - x)) = _
      rw [map_sub, ← equiv, telescope]
  · intro d hd M _ S
    refine ⟨mkOne S, ?_, ?_⟩
    · intro c hc
      by_cases h : 1 < d
      · refine ⟨c ⟨1,h⟩, recover S h 0 c ((oneLaw S c).mp hc), ?_⟩
        intro y hy
        exact ((hy.2 ⟨1,h⟩).trans (firstSum S y)).symm
      · have : d = 1 := by omega
        subst d
        refine ⟨0, ⟨firstSum S 0, ?_⟩, fun y hy => (firstSum S y).symm.trans hy.1⟩
        intro a
        have e := hc a a
        have ha : a.val = 0 := by omega
        rw [show (⟨(a.val+a.val)%1,_⟩ : Fin 1) = a from Subsingleton.elim _ _, ha] at e
        change c a = c a + c a at e
        rw [ha]
        exact add_left_cancel (e.symm.trans (add_zero _).symm)
    · intro m hm
      constructor
      · rintro ⟨x,hx⟩
        by_cases h : 1 < d
        · exact ⟨x,(firstSum S m).symm.trans (hx ⟨1,h⟩)⟩
        · have : d = 1 := by omega
          subst d
          refine ⟨0, ?_⟩
          rw [show S.act 0 = 0 from iz S 1, sub_zero]
          exact (firstSum S m).symm.trans hm
      · rintro ⟨x,rfl⟩
        exact ⟨x, fun a => telescope S x a.val⟩
