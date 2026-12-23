import OMAStatements.S_mo_486520
import Mathlib

open OMA.S_mo_486520

namespace OMA.P_mo_486520

variable {d : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N]

lemma iter_add (S : CyclicMod d M) (a b : ℕ) (x : M) :
    iterAct S (a + b) x = iterAct S a (iterAct S b x) :=
  Function.iterate_add_apply S.act a b x

lemma iter_map (S : CyclicMod d M) (U : CyclicMod d N) (f : M → N)
    (hf : ∀ x, f (S.act x) = U.act (f x)) (k : ℕ) (x : M) :
    f (iterAct S k x) = iterAct U k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [iterAct, Function.iterate_succ_apply', hf] using (congrArg U.act ih)

lemma iter_fixed (S : CyclicMod d M) (x : M) (hx : S.act x = x) (k : ℕ) :
    iterAct S k x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterAct S k (S.act x) = x
    rw [hx, ih]

lemma norm_map (S : CyclicMod d M) (U : CyclicMod d N) (f : M → N)
    (ha : ∀ x y, f (x + y) = f x + f y)
    (hf : ∀ x, f (S.act x) = U.act (f x)) (k : ℕ) (x : M) :
    f (normSum S k x) = normSum U k (f x) := by
  induction k with
  | zero =>
    have hz := ha 0 0
    simp only [normSum, zero_add] at *
    exact (add_left_cancel (show f 0 + 0 = f 0 + f 0 by simpa only [add_zero] using hz)).symm
  | succ k ih => simp only [normSum, ha, ih, iter_map S U f hf]

lemma norm_add (S : CyclicMod d M) (a b : ℕ) (x : M) :
    normSum S (a + b) x = normSum S a x + normSum S b (iterAct S a x) := by
  induction b with
  | zero => simp [normSum]
  | succ b ih =>
    rw [Nat.add_succ, normSum, normSum, ih, ← add_assoc, ← iter_add, Nat.add_comm b a,
      add_assoc]

lemma splitNorm (S : CyclicMod d M) (a b : Fin d) (x : M) :
    normSum S a.val x + normSum S b.val (iterAct S a.val x) =
      normSum S ((a.val + b.val) % d) x +
        (if a.val + b.val < d then 0 else normSum S d x) := by
  rw [← norm_add]
  by_cases h : a.val + b.val < d
  · simp [h, Nat.mod_eq_of_lt h]
  · have ha := a.isLt
    have hb := b.isLt
    have hm : (a.val + b.val) % d + d = a.val + b.val := by
      rw [Nat.mod_eq_sub_mod (by omega : d ≤ a.val + b.val), Nat.mod_eq_of_lt (by omega)]
      omega
    conv_lhs => rw [← hm, Nat.add_comm, norm_add]
    simp [h, iterAct, S.iter_d, add_comm]

lemma iter_dist (S : CyclicMod d M) (k : ℕ) (x y : M) :
    iterAct S k (x + y) = iterAct S k x + iterAct S k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have unfoldSucc (z : M) : iterAct S (k + 1) z = S.act (iterAct S k z) :=
      Function.iterate_succ_apply' S.act k z
    simp only [unfoldSucc, ih, S.map_add]

lemma commuteAct (S : CyclicMod d M) (k : ℕ) (z : M) :
    iterAct S k (S.act z) = S.act (iterAct S k z) := by
  unfold iterAct
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

lemma oneCoc (S : CyclicMod d M) (x : M) (hx : normSum S d x = 0) :
    IsCocycle1 S (fun a => normSum S a.val x) := by
  have comm (k l : ℕ) : iterAct S k (normSum S l x) = normSum S l (iterAct S k x) :=
    norm_map S S _ (iter_dist S k) (commuteAct S k) l x
  intro a b
  simpa [comm a.val, hx] using (splitNorm S a b x).symm

lemma telescope (S : CyclicMod d M) (k : ℕ) (x : M) :
    normSum S k (S.act x - x) = iterAct S k x - x := by
  induction k with
  | zero => simp [normSum, iterAct]
  | succ k ih =>
    have hs : iterAct S k (S.act x - x) = iterAct S (k + 1) x - iterAct S k x := by
      have h := congrArg (iterAct S k) (sub_add_cancel (S.act x) x)
      rw [iter_dist, ← eq_sub_iff_add_eq] at h
      exact h
    rw [normSum, ih, hs]
    abel

lemma recover (S : CyclicMod d M) (hd : 0 < d) (c : Fin d → M) (u δ : M)
    (h0 : c ⟨0, hd⟩ = 0)
    (step : ∀ k (hk : k < d),
      c ⟨(k + 1) % d, Nat.mod_lt _ hd⟩ + (if k + 1 < d then 0 else δ) =
        c ⟨k, hk⟩ + iterAct S k u) :
    normSum S d u = δ ∧ ∀ a : Fin d, c a = normSum S a.val u := by
  have rep (k : ℕ) (hk : k < d) : c ⟨k, hk⟩ = normSum S k u := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      simpa only [Nat.mod_eq_of_lt hk, if_pos hk, add_zero, normSum, ih (by omega)] using
        step k (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have h := step k (Nat.lt_succ_self k)
  refine ⟨?_, fun a => rep a.val a.isLt⟩
  simp only [Nat.mod_self, lt_self_iff_false, if_false] at h
  change c ⟨0, hd⟩ + δ = c ⟨k, Nat.lt_succ_self k⟩ + iterAct S k u at h
  rw [h0, zero_add, rep] at h
  exact h.symm

lemma twoCoc (S : CyclicMod d M) (p : M) (hp : S.act p = p) :
    IsCocycle2 S (kalethaCocycle p) := by
  intro a b c
  have hzero : iterAct S a.val 0 = 0 := by
    apply iter_fixed
    have h := S.map_add 0 0
    exact (add_left_cancel (show S.act 0 + 0 = S.act 0 + S.act 0 by
      simpa only [zero_add, add_zero] using h)).symm
  have rem (x y : Fin d) : (x.val + y.val) % d =
      if x.val + y.val < d then x.val + y.val else x.val + y.val - d := by
    have hx := x.isLt
    have hy := y.isLt
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : d ≤ x.val + y.val), Nat.mod_eq_of_lt (by omega)]
  have hab := a.isLt
  have hbc := b.isLt
  have hcc := c.isLt
  simp only [kalethaCocycle, Fin.val_mk, rem a b, rem b c]
  split_ifs <;> simp only [hzero, iter_fixed S p hp, zero_add, add_zero] <;> omega

lemma twoBdy (S : CyclicMod d M) (hd : 0 < d) (p : M) :
    IsCoboundary2 S (kalethaCocycle p) ↔ ∃ u, normSum S d u = p := by
  constructor
  · rintro ⟨f, hf⟩
    by_cases h : 1 < d
    · have hz := hf ⟨0, hd⟩ ⟨0, hd⟩
      have h0 : f ⟨0, hd⟩ = 0 := by
        simpa [kalethaCocycle, hd, iterAct] using hz.symm
      refine ⟨f ⟨1, h⟩, (recover S hd f _ p h0 ?_).1⟩
      intro k hk
      have he := hf ⟨k, hk⟩ ⟨1, h⟩
      change (if k + 1 < d then 0 else p) =
        iterAct S k (f ⟨1, h⟩) - f ⟨(k + 1) % d, _⟩ + f ⟨k, hk⟩ at he
      rw [he]
      abel
    · have he : d = 1 := by omega
      subst d
      exact ⟨p, by simp [normSum, iterAct]⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun a => normSum S a.val u, fun a b => ?_⟩
    have hc := norm_map S S (iterAct S a.val) (iter_dist S a.val)
      (commuteAct S a.val) b.val u
    have he := splitNorm S a b u
    rw [← hc, hu] at he
    unfold kalethaCocycle
    calc
      _ = (normSum S a.val u + iterAct S a.val (normSum S b.val u)) -
          normSum S ((a.val + b.val) % d) u := by rw [he]; abel
      _ = _ := by abel

lemma representation (S : CyclicMod d M) (hd : 0 < d) (c : Fin d → M)
    (hc : IsCocycle1 S c) :
    ∃! m : M, normSum S d m = 0 ∧ ∀ a : Fin d, c a = normSum S a.val m := by
  have h0' := hc ⟨0, hd⟩ ⟨0, hd⟩
  have h0 : c ⟨0, hd⟩ = 0 := by
    simp only [Nat.zero_add, Nat.zero_mod, iterAct, Function.iterate_zero_apply] at h0'
    exact (add_left_cancel (show c ⟨0, hd⟩ + 0 = c ⟨0, hd⟩ + c ⟨0, hd⟩ by
      simpa only [add_zero] using h0')).symm
  by_cases h : 1 < d
  · refine ⟨c ⟨1, h⟩, recover S hd c _ 0 h0 ?_, fun m hm => ?_⟩
    · intro k hk
      simpa using hc ⟨k, hk⟩ ⟨1, h⟩
    · simpa [normSum, iterAct] using (hm.2 ⟨1, h⟩).symm
  · have he : d = 1 := by omega
    subst d
    refine ⟨0, ⟨by simp [normSum, iterAct], ?_⟩, fun m hm => ?_⟩
    · intro a
      have ha : a = ⟨0, hd⟩ := Subsingleton.elim _ _
      simpa [ha, normSum] using h0
    · simpa [normSum, iterAct] using hm.1

end OMA.P_mo_486520

open OMA.P_mo_486520

theorem OMA.solution : type_of% @OMA.S_mo_486520.main := by
  refine ⟨fun d hd A _ S p hp => ⟨twoCoc S p hp, twoBdy S hd p⟩, ?_, ?_, ?_⟩
  · intro d hd A _ S p v ha hv hp hc
    let U : CyclicMod d ℤ := ⟨id, fun _ _ => rfl, fun x => by simp⟩
    obtain ⟨u, hu⟩ := (twoBdy S (by omega) p).mp hc
    have h := norm_map S U v ha hv d u
    have hn (k : ℕ) : normSum U k (v u) = (k : ℤ) * v u := by
      induction k with
      | zero => simp [normSum]
      | succ k ih =>
        rw [normSum, ih, iter_fixed U (v u) rfl, Nat.cast_succ, add_mul, one_mul]
    rw [hu, hp, hn] at h
    have hd' : (2 : ℤ) ≤ d := by exact_mod_cast hd
    by_cases hu' : v u ≤ 0
    · have hn' := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ d by omega) hu'
      omega
    · have hn' : (d : ℤ) ≤ (d : ℤ) * v u := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ v u by omega)
          (show (0 : ℤ) ≤ d by omega)
      omega
  · intro d hd M A T _ _ _ SM SA ST P p hp
    have he (x : M) : P.pair (SM.act x) p = ST.act (P.pair x p) := by
      rw [P.equivariant, hp]
    have hz : P.pair 0 p = 0 := by
      have h := P.map_add_left 0 0 p
      exact (add_left_cancel (show P.pair 0 p + 0 = P.pair 0 p + P.pair 0 p by
        simpa only [zero_add, add_zero] using h)).symm
    refine ⟨fun m hm => oneCoc ST _ ?_, ?_, ?_⟩
    · simpa [hm, hz] using (norm_map SM ST (fun x => P.pair x p)
        (fun x y => P.map_add_left x y p) he d m).symm
    · intro x y a
      simp only [explicitTN, P.map_add_left]
      induction a.val with
      | zero => simp [normSum]
      | succ k ih => simp only [normSum, ih, iter_dist]; abel
    · intro x
      refine ⟨P.pair x p, fun a => ?_⟩
      have hs : P.pair (SM.act x - x) p = ST.act (P.pair x p) - P.pair x p := by
        rw [eq_sub_iff_add_eq, ← P.map_add_left, sub_add_cancel, he]
      simp only [explicitTN, hs, telescope]
  · intro d hd M _ S
    refine ⟨oneCoc S, representation S hd, fun m hm => ?_⟩
    constructor
    · rintro ⟨x, hx⟩
      have hnorm : normSum S d (S.act x - x) = 0 := by
        simp [telescope, iterAct, S.iter_d]
      obtain ⟨u, _, hu⟩ := representation S hd _ (oneCoc S m hm)
      exact ⟨x, (hu m ⟨hm, fun _ => rfl⟩).trans
        (hu _ ⟨hnorm, fun a => (hx a).trans (telescope S a.val x).symm⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, fun a => telescope S a.val x⟩
