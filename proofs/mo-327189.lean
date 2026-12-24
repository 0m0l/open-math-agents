import OMAStatements.S_mo_327189
import Mathlib.Init

namespace OMA.S_mo_327189

/-! ### Section 0: Basic Module, Linear Map, `signSmul`, and `finSum` Lemmas -/

private lemma mod_neg_add {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private lemma mod_add_left_cancel {R : CommRingData} (M : ModData R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, mod_neg_add, M.zero_add, M.zero_add] at h1
  exact h1

private lemma mod_neg_zero {R : CommRingData} (M : ModData R) : M.neg M.zero = M.zero :=
  mod_add_left_cancel M (by rw [M.add_neg, M.add_zero])

private lemma mod_neg_neg {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  mod_add_left_cancel M (by rw [M.add_neg, mod_neg_add])

private lemma mod_neg_add_distrib {R : CommRingData} (M : ModData R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) :=
  mod_add_left_cancel M (by
    rw [M.add_neg, M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
      M.add_neg, M.add_zero, M.add_neg])

private lemma mod_sub_eq_zero {R : CommRingData} (M : ModData R) {x y : M.Carrier}
    (h : M.sub x y = M.zero) : x = y := by
  have h1 := congrArg (fun z => M.add z y) h
  dsimp only [ModData.sub] at h1
  rw [M.add_assoc, mod_neg_add, M.add_zero, M.zero_add] at h1
  exact h1

private lemma linMap_map_zero {R : CommRingData} {M N : ModData R} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, N.add_zero]
  exact mod_add_left_cancel N h

private lemma linMap_map_neg {R : CommRingData} {M N : ModData R} (f : LinMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h : N.add (f.toFun x) (f.toFun (M.neg x)) = N.add (f.toFun x) (N.neg (f.toFun x)) := by
    rw [← f.map_add, M.add_neg, linMap_map_zero, N.add_neg]
  exact mod_add_left_cancel N h

private lemma linMap_map_sub {R : CommRingData} {M N : ModData R} (f : LinMap M N)
    (x y : M.Carrier) : f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  dsimp only [ModData.sub]
  rw [f.map_add, linMap_map_neg]

private lemma signSmul_zero {R : CommRingData} (M : ModData R) (n : Nat) :
    M.signSmul n M.zero = M.zero := by
  dsimp only [ModData.signSmul]; split
  · rfl
  · exact mod_neg_zero M

private lemma signSmul_add {R : CommRingData} (M : ModData R) (n : Nat) (x y : M.Carrier) :
    M.signSmul n (M.add x y) = M.add (M.signSmul n x) (M.signSmul n y) := by
  dsimp only [ModData.signSmul]; split
  · rfl
  · exact mod_neg_add_distrib M x y

private lemma signSmul_neg {R : CommRingData} (M : ModData R) (n : Nat) (x : M.Carrier) :
    M.signSmul n (M.neg x) = M.neg (M.signSmul n x) := by
  dsimp only [ModData.signSmul]; split <;> rfl

private lemma signSmul_succ {R : CommRingData} (M : ModData R) (n : Nat) (x : M.Carrier) :
    M.signSmul (n + 1) x = M.neg (M.signSmul n x) := by
  dsimp only [ModData.signSmul]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1, mod_neg_neg]

private lemma signSmul_signSmul_add {R : CommRingData} (M : ModData R) (a b : Nat) (x : M.Carrier) :
    M.signSmul a (M.signSmul b x) = M.signSmul (a + b) x := by
  dsimp only [ModData.signSmul]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, mod_neg_neg]

private lemma signSmul_signSmul {R : CommRingData} (M : ModData R) (n : Nat) (x : M.Carrier) :
    M.signSmul n (M.signSmul n x) = x := by
  dsimp only [ModData.signSmul]; split
  · rfl
  · exact mod_neg_neg M x

private lemma linMap_map_signSmul {R : CommRingData} {M N : ModData R} (f : LinMap M N)
    (n : Nat) (x : M.Carrier) :
    f.toFun (M.signSmul n x) = N.signSmul n (f.toFun x) := by
  dsimp only [ModData.signSmul]; split
  · rfl
  · exact linMap_map_neg f x

private lemma linMap_map_finSum {R : CommRingData} {M N : ModData R} (f : LinMap M N) :
    ∀ {n : Nat} (g : Fin n → M.Carrier),
      f.toFun (M.finSum g) = N.finSum (fun i => f.toFun (g i))
  | 0, _ => linMap_map_zero f
  | _ + 1, g => by
    dsimp only [ModData.finSum]
    rw [f.map_add, linMap_map_finSum f]

private lemma signSmul_finSum {R : CommRingData} (M : ModData R) (k : Nat) :
    ∀ {n : Nat} (g : Fin n → M.Carrier),
      M.signSmul k (M.finSum g) = M.finSum (fun i => M.signSmul k (g i))
  | 0, _ => signSmul_zero M k
  | _ + 1, g => by
    dsimp only [ModData.finSum]
    rw [signSmul_add, signSmul_finSum M k]

private lemma finSum_add {R : CommRingData} (M : ModData R) :
    ∀ {n : Nat} (f g : Fin n → M.Carrier),
      M.finSum (fun i => M.add (f i) (g i)) = M.add (M.finSum f) (M.finSum g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | m + 1, f, g => by
    dsimp only [ModData.finSum]
    rw [finSum_add M]
    rw [M.add_assoc, ← M.add_assoc (M.finSum (fun i : Fin m => g i.castSucc)),
      M.add_comm (M.finSum (fun i : Fin m => g i.castSucc)) (f (Fin.last m)),
      M.add_assoc (f (Fin.last m)), ← M.add_assoc]

private lemma finSum_neg {R : CommRingData} (M : ModData R) :
    ∀ {n : Nat} (f : Fin n → M.Carrier),
      M.finSum (fun i => M.neg (f i)) = M.neg (M.finSum f)
  | 0, _ => (mod_neg_zero M).symm
  | _ + 1, f => by
    dsimp only [ModData.finSum]
    rw [finSum_neg M, mod_neg_add_distrib]

private lemma finSum_zero {R : CommRingData} (M : ModData R) :
    ∀ {n : Nat}, M.finSum (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | _ + 1 => by dsimp only [ModData.finSum]; rw [finSum_zero M, M.zero_add]

private lemma finSum_succ_front {R : CommRingData} (M : ModData R) :
    ∀ {n : Nat} (f : Fin (n + 1) → M.Carrier),
      M.finSum f = M.add (f ⟨0, Nat.zero_lt_succ n⟩) (M.finSum (fun i : Fin n => f i.succ))
  | 0, f => by
    dsimp only [ModData.finSum]
    rw [M.zero_add, M.add_zero]
    rfl
  | n + 1, f => by
    rw [ModData.finSum, finSum_succ_front M (fun i : Fin (n + 1) => f i.castSucc), M.add_assoc]
    rfl

private lemma finSum_swap {R : CommRingData} (M : ModData R) :
    ∀ {m n : Nat} (f : Fin m → Fin n → M.Carrier),
      M.finSum (fun i => M.finSum (fun j => f i j)) =
      M.finSum (fun j => M.finSum (fun i => f i j))
  | 0, n, _ => by
    dsimp only [ModData.finSum]
    exact (finSum_zero M (n := n)).symm
  | _ + 1, _, f => by
    dsimp only [ModData.finSum]
    rw [finSum_swap M, ← finSum_add M]

private lemma castMod_zero {R : CommRingData} {M N : ModData R} (h : M = N) :
    castMod h M.zero = N.zero := by cases h; rfl

private lemma castMod_add {R : CommRingData} {M N : ModData R} (h : M = N) (x y : M.Carrier) :
    castMod h (M.add x y) = N.add (castMod h x) (castMod h y) := by cases h; rfl

private lemma castMod_neg {R : CommRingData} {M N : ModData R} (h : M = N) (x : M.Carrier) :
    castMod h (M.neg x) = N.neg (castMod h x) := by cases h; rfl

private lemma castMod_sub {R : CommRingData} {M N : ModData R} (h : M = N) (x y : M.Carrier) :
    castMod h (M.sub x y) = N.sub (castMod h x) (castMod h y) := by cases h; rfl

private lemma castMod_signSmul {R : CommRingData} {M N : ModData R} (h : M = N) (k : Nat) (x : M.Carrier) :
    castMod h (M.signSmul k x) = N.signSmul k (castMod h x) := by cases h; rfl

private lemma castMod_trans {R : CommRingData} {M N P : ModData R} (h1 : M = N) (h2 : N = P) (x : M.Carrier) :
    castMod h2 (castMod h1 x) = castMod (h1.trans h2) x := by cases h1; cases h2; rfl

/-! ### Section 1: Cosimplicial `d ∘ d = 0` and Split Augmented Exactness (Part 1) -/

private lemma cosimpDiff_comp {R : CommRingData} (X : CosimpMod R) (p : Nat) (x : (X.obj p).Carrier) :
    (cosimpDiff X (p + 1)).toFun ((cosimpDiff X p).toFun x) = (X.obj (p + 2)).zero := by
  let M := X.obj (p + 2)
  let F : Fin (p + 3) → Fin (p + 2) → M.Carrier := fun j i =>
    M.signSmul (j.val + i.val) ((X.coface (p + 1) j).toFun ((X.coface p i).toFun x))
  have h1 : (cosimpDiff X (p + 1)).toFun ((cosimpDiff X p).toFun x) =
      M.finSum (fun j : Fin (p + 3) => M.finSum (fun i : Fin (p + 2) => F j i)) := by
    dsimp only [cosimpDiff]
    congr 1; funext j
    rw [linMap_map_finSum, signSmul_finSum]
    congr 1; funext i
    rw [linMap_map_signSmul, signSmul_signSmul_add]
  rw [h1]
  let Glt : Fin (p + 3) → Fin (p + 2) → M.Carrier := fun j i => if i.val < j.val then F j i else M.zero
  let Gge : Fin (p + 3) → Fin (p + 2) → M.Carrier := fun j i => if i.val < j.val then M.zero else F j i
  have hsplit : (fun j => M.finSum (fun i => F j i)) =
      (fun j => M.add (M.finSum (fun i => Glt j i)) (M.finSum (fun i => Gge j i))) := by
    funext j
    rw [← finSum_add M]
    congr 1; funext i
    dsimp only [Glt, Gge]
    split
    · exact (M.add_zero _).symm
    · exact (M.zero_add _).symm
  rw [hsplit, finSum_add M]
  have hlt_eq : M.finSum (fun j : Fin (p + 3) => M.finSum (fun i : Fin (p + 2) => Glt j i)) =
      M.finSum (fun i : Fin (p + 2) => M.finSum (fun k : Fin (p + 2) => Glt k.succ i)) := by
    rw [finSum_succ_front M]
    have h0 : M.finSum (fun i : Fin (p + 2) => Glt ⟨0, Nat.zero_lt_succ (p + 2)⟩ i) = M.zero := by
      have : (fun i : Fin (p + 2) => Glt ⟨0, Nat.zero_lt_succ (p + 2)⟩ i) = fun _ => M.zero := by
        funext i; dsimp only [Glt]; simp [Nat.not_lt_zero]
      rw [this, finSum_zero M]
    rw [h0, M.zero_add, finSum_swap M]
  have hge_eq : M.finSum (fun j : Fin (p + 3) => M.finSum (fun i : Fin (p + 2) => Gge j i)) =
      M.finSum (fun i : Fin (p + 2) => M.finSum (fun k : Fin (p + 2) => Gge i.castSucc k)) := by
    rw [ModData.finSum]
    have hlast : M.finSum (fun k : Fin (p + 2) => Gge (Fin.last (p + 2)) k) = M.zero := by
      have : (fun k : Fin (p + 2) => Gge (Fin.last (p + 2)) k) = fun _ => M.zero := by
        funext k; dsimp only [Gge, Fin.last]; simp [k.isLt]
      rw [this, finSum_zero M]
    rw [hlast, M.add_zero]
  rw [hlt_eq, hge_eq]
  have hneg : (fun i : Fin (p + 2) => M.finSum (fun k : Fin (p + 2) => Glt k.succ i)) =
      (fun i : Fin (p + 2) => M.neg (M.finSum (fun k : Fin (p + 2) => Gge i.castSucc k))) := by
    funext i
    rw [← finSum_neg M]
    congr 1; funext k
    dsimp only [Glt, Gge]
    have hsucc_val : k.succ.val = k.val + 1 := Fin.val_succ k
    have hcast_val : (i.castSucc : Fin (p + 3)).val = i.val := rfl
    by_cases h : i.val ≤ k.val
    · have h1 : i.val < k.succ.val := by rw [hsucc_val]; omega
      have h2 : ¬ k.val < (i.castSucc : Fin (p + 3)).val := by rw [hcast_val]; omega
      simp only [h1, h2, ↓reduceIte]
      dsimp only [F]
      have hcf := X.coface_coface p i k.succ x h1
      have hk : (⟨k.succ.val - 1, by omega⟩ : Fin (p + 2)) = k :=
        Fin.ext (by show k.succ.val - 1 = k.val; rw [hsucc_val]; omega)
      rw [hk] at hcf
      rw [hcf]
      have hsum : k.succ.val + i.val = ((i.castSucc : Fin (p + 3)).val + k.val) + 1 := by
        rw [hsucc_val, hcast_val]; omega
      rw [hsum, signSmul_succ]
    · have h1 : ¬ i.val < k.succ.val := by rw [hsucc_val]; omega
      have h2 : k.val < (i.castSucc : Fin (p + 3)).val := by rw [hcast_val]; omega
      simp only [h1, h2, ↓reduceIte]
      exact (mod_neg_zero M).symm
  rw [hneg, finSum_neg M, mod_neg_add]

private lemma aug_cosimpDiff0 {R : CommRingData} (X : AugCosimpMod R) (x : X.augObj.Carrier) :
    (cosimpDiff X.cosimp 0).toFun (X.aug.toFun x) = (X.cosimp.obj 1).zero := by
  dsimp only [cosimpDiff, ModData.finSum, ModData.signSmul, Fin.last, Fin.castSucc, Fin.castAdd]
  rw [(X.cosimp.obj 1).zero_add]
  have h0 : (0 : Nat) % 2 = 0 := rfl
  have h1 : (1 : Nat) % 2 ≠ 0 := by decide
  change (X.cosimp.obj 1).add ((X.cosimp.coface 0 ⟨0, by omega⟩).toFun (X.aug.toFun x))
      ((X.cosimp.obj 1).neg ((X.cosimp.coface 0 ⟨1, by omega⟩).toFun (X.aug.toFun x))) =
    (X.cosimp.obj 1).zero
  rw [X.aug_eq x, (X.cosimp.obj 1).add_neg]

private lemma part1 (R : CommRingData) (X : AugCosimpMod R)
    (hsp : Nonempty (SplitAugCosimpMod X)) :
    IsExactAt (zeroLinMap (zeroMod R) X.augObj) X.aug ∧
    IsExactAt X.aug (cosimpDiff X.cosimp 0) ∧
    ∀ p : Nat, IsExactAt (cosimpDiff X.cosimp p) (cosimpDiff X.cosimp (p + 1)) := by
  obtain ⟨sp⟩ := hsp
  refine ⟨?_, ?_, ?_⟩
  · -- Exact at augObj
    refine ⟨fun _ => linMap_map_zero X.aug, fun y hy => ⟨PUnit.unit, ?_⟩⟩
    have h1 := congrArg sp.sNeg.toFun hy
    rw [sp.sNeg_aug, linMap_map_zero] at h1
    exact h1.symm
  · -- Exact at obj 0
    refine ⟨aug_cosimpDiff0 X, fun y hy => ⟨sp.sNeg.toFun y, ?_⟩⟩
    have h1 := congrArg (sp.sExtra 0).toFun hy
    rw [linMap_map_zero] at h1
    change (sp.sExtra 0).toFun ((X.cosimp.obj 1).add ((X.cosimp.obj 1).add (X.cosimp.obj 1).zero
        ((X.cosimp.coface 0 ⟨0, by omega⟩).toFun y))
        ((X.cosimp.obj 1).neg ((X.cosimp.coface 0 ⟨1, by omega⟩).toFun y))) = (X.cosimp.obj 0).zero at h1
    rw [(X.cosimp.obj 1).zero_add, (sp.sExtra 0).map_add, linMap_map_neg,
      sp.sExtra_zero_coface0, sp.sExtra_zero_coface1] at h1
    exact mod_sub_eq_zero (X.cosimp.obj 0) h1
  · -- Exact at obj (p + 1)
    intro p
    refine ⟨cosimpDiff_comp X.cosimp p, fun y hy => ⟨(sp.sExtra p).toFun y, ?_⟩⟩
    have h1 := congrArg (sp.sExtra (p + 1)).toFun hy
    rw [linMap_map_zero] at h1
    dsimp only [cosimpDiff] at h1 ⊢
    rw [finSum_succ_front (X.cosimp.obj (p + 2)), (sp.sExtra (p + 1)).map_add,
      linMap_map_finSum] at h1
    have hfront : (sp.sExtra (p + 1)).toFun
        ((X.cosimp.obj (p + 2)).signSmul 0 ((X.cosimp.coface (p + 1) ⟨0, Nat.zero_lt_succ (p + 2)⟩).toFun y)) = y := by
      dsimp only [ModData.signSmul]; exact sp.sExtra_coface0 p y
    rw [hfront] at h1
    have hrest : (X.cosimp.obj (p + 1)).finSum
        (fun i : Fin (p + 2) => (sp.sExtra (p + 1)).toFun
          ((X.cosimp.obj (p + 2)).signSmul i.succ.val ((X.cosimp.coface (p + 1) i.succ).toFun y))) =
        (X.cosimp.obj (p + 1)).neg ((X.cosimp.obj (p + 1)).finSum
          (fun i : Fin (p + 2) => (X.cosimp.obj (p + 1)).signSmul i.val
            ((X.cosimp.coface p i).toFun ((sp.sExtra p).toFun y)))) := by
      rw [← finSum_neg (X.cosimp.obj (p + 1))]
      congr 1; funext i
      rw [linMap_map_signSmul, sp.sExtra_coface_succ, Fin.val_succ, signSmul_succ]
    rw [hrest] at h1
    exact (mod_sub_eq_zero (X.cosimp.obj (p + 1)) h1).symm

/-! ### Section 2: Faithfully Flat Descent for Cosimplicial Modules (Part 2) -/

private lemma baseChangeMap_cosimpDiff {R S : CommRingData} (f : RingHomData R S)
    (X : AugCosimpMod R) (p : Nat) :
    baseChangeMap f (cosimpDiff X.cosimp p) = cosimpDiff (baseChangeAugCosimp f X).cosimp p := by
  have hfun : (baseChangeMap f (cosimpDiff X.cosimp p)).toFun =
      (cosimpDiff (baseChangeAugCosimp f X).cosimp p).toFun := by
    funext qx
    induction qx using Quot.ind with | _ x =>
    induction x with
    | zero =>
      exact (linMap_map_zero _).trans (linMap_map_zero _).symm
    | pure m s =>
      let M := X.cosimp.obj (p + 1)
      have hpure_finSum : ∀ {n : Nat} (g : Fin n → M.Carrier),
          Quot.mk (TensorRel f M) (TensorExpr.pure (M.finSum g) s) =
          (baseChange f M).finSum (fun i => Quot.mk (TensorRel f M) (TensorExpr.pure (g i) s)) := by
        intro n g
        induction n with
        | zero =>
          dsimp only [ModData.finSum]
          have h0 : (baseChange f M).add (Quot.mk (TensorRel f M) (.pure M.zero s))
              (Quot.mk (TensorRel f M) (.pure M.zero s)) =
              (baseChange f M).add (Quot.mk (TensorRel f M) (.pure M.zero s)) (baseChange f M).zero := by
            have hadd : TensorRel f M (.pure (M.add M.zero M.zero) s)
                (.add (.pure M.zero s) (.pure M.zero s)) := .pure_add_left M.zero M.zero s
            rw [M.zero_add] at hadd
            exact (Quot.sound hadd).symm.trans ((baseChange f M).add_zero _).symm
          exact mod_add_left_cancel (baseChange f M) h0
        | succ m ih =>
          dsimp only [ModData.finSum]
          have h1 : Quot.mk (TensorRel f M) (.pure (M.add (M.finSum (fun i : Fin m => g i.castSucc)) (g (Fin.last m))) s) =
              (baseChange f M).add (Quot.mk (TensorRel f M) (.pure (M.finSum (fun i : Fin m => g i.castSucc)) s))
                (Quot.mk (TensorRel f M) (.pure (g (Fin.last m)) s)) :=
            Quot.sound (.pure_add_left _ _ s)
          exact h1.trans (congrArg (fun u => (baseChange f M).add u _) (ih _))
      have hpure_sign : ∀ (k : Nat) (u : M.Carrier),
          Quot.mk (TensorRel f M) (TensorExpr.pure (M.signSmul k u) s) =
          (baseChange f M).signSmul k (Quot.mk (TensorRel f M) (TensorExpr.pure u s)) := by
        intro k u
        dsimp only [ModData.signSmul]
        by_cases hk : k % 2 = 0
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte]
          have h0 : (baseChange f M).add (Quot.mk (TensorRel f M) (.pure u s))
              (Quot.mk (TensorRel f M) (.pure (M.neg u) s)) =
              (baseChange f M).add (Quot.mk (TensorRel f M) (.pure u s))
              ((baseChange f M).neg (Quot.mk (TensorRel f M) (.pure u s))) := by
            have hadd : TensorRel f M (.pure (M.add u (M.neg u)) s)
                (.add (.pure u s) (.pure (M.neg u) s)) := .pure_add_left u (M.neg u) s
            rw [M.add_neg] at hadd
            have hz : Quot.mk (TensorRel f M) (.pure M.zero s) = (baseChange f M).zero :=
              hpure_finSum (n := 0) (fun i => i.elim0)
            have hq : (baseChange f M).add (Quot.mk (TensorRel f M) (.pure u s))
                (Quot.mk (TensorRel f M) (.pure (M.neg u) s)) =
                Quot.mk (TensorRel f M) (.pure M.zero s) := (Quot.sound hadd).symm
            exact hq.trans (hz.trans ((baseChange f M).add_neg _).symm)
          exact mod_add_left_cancel (baseChange f M) h0
      change Quot.mk (TensorRel f M) (TensorExpr.pure (M.finSum _) s) =
        (baseChange f M).finSum _
      rw [hpure_finSum]
      congr 1; funext i
      exact hpure_sign i.val ((X.cosimp.coface p i).toFun m)
    | add u v ihu ihv =>
      have h1 := (baseChangeMap f (cosimpDiff X.cosimp p)).map_add (Quot.mk _ u) (Quot.mk _ v)
      have h2 := (cosimpDiff (baseChangeAugCosimp f X).cosimp p).map_add (Quot.mk _ u) (Quot.mk _ v)
      exact h1.trans ((congr (congrArg _ ihu) ihv).trans h2.symm)
    | neg u ihu =>
      have h1 := linMap_map_neg (baseChangeMap f (cosimpDiff X.cosimp p)) (Quot.mk _ u)
      have h2 := linMap_map_neg (cosimpDiff (baseChangeAugCosimp f X).cosimp p) (Quot.mk _ u)
      exact h1.trans ((congrArg _ ihu).trans h2.symm)
  cases h1 : baseChangeMap f (cosimpDiff X.cosimp p)
  cases h2 : cosimpDiff (baseChangeAugCosimp f X).cosimp p
  rw [h1, h2] at hfun
  dsimp only at hfun
  subst hfun
  rfl

private lemma baseChange_zeroMod_eq_zero_aux {R S : CommRingData} (f : RingHomData R S)
    (q : (baseChange f (zeroMod R)).Carrier) : q = (baseChange f (zeroMod R)).zero := by
  let B := baseChange f (zeroMod R)
  have hpure0 : ∀ s, Quot.mk (TensorRel f (zeroMod R)) (.pure PUnit.unit s) = B.zero := by
    intro s
    have h : B.add (Quot.mk _ (.pure PUnit.unit s)) (Quot.mk _ (.pure PUnit.unit s)) =
        B.add (Quot.mk _ (.pure PUnit.unit s)) B.zero := by
      have hadd : TensorRel f (zeroMod R) (.pure PUnit.unit s)
          (.add (.pure PUnit.unit s) (.pure PUnit.unit s)) :=
        TensorRel.pure_add_left (f := f) (M := zeroMod R) PUnit.unit PUnit.unit s
      have hq : B.add (Quot.mk (TensorRel f (zeroMod R)) (.pure PUnit.unit s))
          (Quot.mk (TensorRel f (zeroMod R)) (.pure PUnit.unit s)) =
          Quot.mk (TensorRel f (zeroMod R)) (.pure PUnit.unit s) := (Quot.sound hadd).symm
      exact hq.trans (B.add_zero _).symm
    exact mod_add_left_cancel B h
  induction q using Quot.ind with | _ x =>
  induction x with
  | zero => rfl
  | pure _ s => exact hpure0 s
  | add u v ihu ihv =>
    change B.add (Quot.mk _ u) (Quot.mk _ v) = B.zero
    rw [ihu, ihv, B.zero_add]
  | neg u ihu =>
    change B.neg (Quot.mk _ u) = B.zero
    rw [ihu, mod_neg_zero]

private lemma part2 (R S : CommRingData) (f : RingHomData R S) (ff : IsFaithfullyFlat f)
    (X : AugCosimpMod R) (hsp : Nonempty (SplitAugCosimpMod (baseChangeAugCosimp f X))) :
    IsExactAt (zeroLinMap (zeroMod R) X.augObj) X.aug ∧
    IsExactAt X.aug (cosimpDiff X.cosimp 0) ∧
    ∀ p : Nat, IsExactAt (cosimpDiff X.cosimp p) (cosimpDiff X.cosimp (p + 1)) := by
  have ⟨hex0, hex1, hexp⟩ := part1 S (baseChangeAugCosimp f X) hsp
  have hdiff : ∀ p, baseChangeMap f (cosimpDiff X.cosimp p) = cosimpDiff (baseChangeAugCosimp f X).cosimp p :=
    fun p => baseChangeMap_cosimpDiff f X p
  refine ⟨?_, ?_, ?_⟩
  · apply ff.faithful (zeroLinMap (zeroMod R) X.augObj) X.aug (fun _ => linMap_map_zero X.aug)
    refine ⟨fun x => by
      rw [baseChange_zeroMod_eq_zero_aux f x, linMap_map_zero, linMap_map_zero],
      fun y hy => by
        obtain ⟨_, h0⟩ := hex0.2 y hy
        exact ⟨(baseChange f (zeroMod R)).zero, (linMap_map_zero _).trans h0⟩⟩
  · apply ff.faithful X.aug (cosimpDiff X.cosimp 0) (aug_cosimpDiff0 X)
    rw [hdiff 0]
    exact hex1
  · intro p
    apply ff.faithful (cosimpDiff X.cosimp p) (cosimpDiff X.cosimp (p + 1)) (cosimpDiff_comp X.cosimp p)
    rw [hdiff p, hdiff (p + 1)]
    exact hexp p

/-! ### Section 3: Staircase Acyclicity & Augmented Descent for `Tot(C)` (Part 3) -/

private lemma dv_cast {R : CommRingData} (C : Bicomplex R) (p : Nat) {q1 q2 : Int} (hq : q1 = q2)
    (x : (C.obj p (q1 + 1)).Carrier) :
    castMod (congrArg (C.obj p) hq) ((C.dv p q1).toFun x) =
      (C.dv p q2).toFun (castMod (congrArg (C.obj p) (by rw [hq])) x) := by
  cases hq; rfl

private lemma dh_cast {R : CommRingData} (C : Bicomplex R) (p : Nat) {q1 q2 : Int} (hq : q1 = q2)
    (x : (C.obj p q1).Carrier) :
    castMod (congrArg (C.obj (p + 1)) hq) ((C.dh p q1).toFun x) =
      (C.dh p q2).toFun (castMod (congrArg (C.obj p) hq) x) := by
  cases hq; rfl

private lemma dv_comp_cast {R : CommRingData} (C : Bicomplex R) (p : Nat) {q1 q2 : Int}
    (hq : q1 = q2 + 1) (x : (C.obj p (q1 + 1)).Carrier) :
    (C.dv p q2).toFun (castMod (congrArg (C.obj p) hq) ((C.dv p q1).toFun x)) =
      (C.obj p q2).zero := by
  cases hq; exact C.dv_comp p q2 x

private lemma dh_comp_cast {R : CommRingData} (C : Bicomplex R) (p : Nat) {q1 q2 : Int}
    (hq : q1 = q2) (x : (C.obj p q1).Carrier) :
    (C.dh (p + 1) q2).toFun (castMod (congrArg (C.obj (p + 1)) hq) ((C.dh p q1).toFun x)) =
      (C.obj (p + 2) q2).zero := by
  cases hq; exact C.dh_comp p q1 x

private lemma comm_cast {R : CommRingData} (C : Bicomplex R) (p : Nat) {q1 q2 : Int}
    (hq : q1 = q2 + 1) (x : (C.obj p q1).Carrier) :
    (C.dv (p + 1) q2).toFun (castMod (congrArg (C.obj (p + 1)) hq) ((C.dh p q1).toFun x)) =
      (C.dh p q2).toFun ((C.dv p q2).toFun (castMod (congrArg (C.obj p) hq) x)) := by
  cases hq; exact C.comm p q2 x

private lemma eq_rec_eq_castMod {R : CommRingData} (F : Int → ModData R) {q1 q2 : Int} (h : q1 = q2)
    (x : (F q1).Carrier) : (h ▸ x : (F q2).Carrier) = castMod (congrArg F h) x := by
  cases h; rfl

private lemma totDiffFun_zero {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C (k + 1)).Carrier) :
    totDiffFun C k x 0 =
      (C.dv 0 (k + ((0 : Nat) : Int))).toFun
        (castMod (congrArg (C.obj 0) (by omega : (k + 1) + ((0 : Nat) : Int) = (k + ((0 : Nat) : Int)) + 1)) (x 0)) := by
  dsimp only [totDiffFun, ModData.signSmul]
  rw [eq_rec_eq_castMod (C.obj 0)]
  rfl

private lemma totDiffFun_succ {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C (k + 1)).Carrier) (p : Nat) :
    totDiffFun C k x (p + 1) =
      (C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).add
        ((C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul (p + 1)
          ((C.dv (p + 1) (k + ((p + 1 : Nat) : Int))).toFun
            (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = (k + ((p + 1 : Nat) : Int)) + 1)) (x (p + 1)))))
        (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = k + ((p + 1 : Nat) : Int)))
          ((C.dh p ((k + 1) + (p : Int))).toFun (x p))) := by
  dsimp only [totDiffFun]
  rw [eq_rec_eq_castMod (C.obj (p + 1)), eq_rec_eq_castMod (C.obj (p + 1))]

private lemma totMod_sub_add {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C k).Carrier) (p : Nat) :
    (by rw [Int.sub_add_cancel]; exact x : (totMod C ((k - 1) + 1)).Carrier) p =
      castMod (congrArg (C.obj p) (by omega : k + (p : Int) = ((k - 1) + 1) + (p : Int))) (x p) := by
  have hsub : ∀ (k1 k2 : Int) (h : k1 = k2) (z : (totMod C k2).Carrier),
      (by rw [h]; exact z : (totMod C k1).Carrier) p =
      castMod (congrArg (C.obj p) (by rw [h])) (z p) := by
    intro k1 k2 h z; cases h; rfl
  exact hsub ((k - 1) + 1) k (Int.sub_add_cancel k 1) x

private lemma totDiffFun_eq_zero_p0 {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C k).Carrier)
    (hx : totDiffFun C (k - 1) (by rw [Int.sub_add_cancel]; exact x) 0 = (C.obj 0 ((k - 1) + (0 : Int))).zero) :
    (chainPrevDiff (C.col 0) (k + (0 : Int))).toFun (x 0) = (C.obj 0 ((k + (0 : Int)) - 1)).zero := by
  have hx' := (totDiffFun_zero C (k - 1) (by rw [Int.sub_add_cancel]; exact x)).symm.trans hx
  rw [totMod_sub_add, castMod_trans] at hx'
  have h1 := congrArg (castMod (congrArg (C.obj 0) (by omega : (k - 1) + ((0 : Nat) : Int) = (k + (0 : Int)) - 1))) hx'
  erw [dv_cast C 0 (by omega : (k - 1) + ((0 : Nat) : Int) = (k + (0 : Int)) - 1), castMod_zero, castMod_trans] at h1
  exact h1

private lemma staircase_step {R : CommRingData} (C : Bicomplex R) (k : Int)
    (x : (totMod C k).Carrier)
    (hcyc : ∀ p, totDiffFun C (k - 1) (by rw [Int.sub_add_cancel]; exact x) p =
      (C.obj p ((k - 1) + (p : Int))).zero)
    (hex : ∀ (p : Nat) (z : (C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).Carrier),
      (chainPrevDiff (C.col (p + 1)) (k + ((p + 1 : Nat) : Int))).toFun z =
        (C.obj (p + 1) ((k + ((p + 1 : Nat) : Int)) - 1)).zero →
      (∃ w : (C.obj (p + 2) ((k + ((p + 1 : Nat) : Int)) + 1)).Carrier,
        (C.dv (p + 2) (k + ((p + 1 : Nat) : Int))).toFun w =
          (C.dh (p + 1) (k + ((p + 1 : Nat) : Int))).toFun z) →
      ∃ (u : (C.obj p (k + ((p + 1 : Nat) : Int))).Carrier)
        (b : (C.obj (p + 1) ((k + ((p + 1 : Nat) : Int)) + 1)).Carrier),
        (chainPrevDiff (C.col p) (k + ((p + 1 : Nat) : Int))).toFun u =
          (C.obj p ((k + ((p + 1 : Nat) : Int)) - 1)).zero ∧
        (C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).sub z ((C.dh p (k + ((p + 1 : Nat) : Int))).toFun u) =
          (C.dv (p + 1) (k + ((p + 1 : Nat) : Int))).toFun b)
    (y0 : (C.obj 0 ((k + 1) + (0 : Int))).Carrier)
    (hy0 : totDiffFun C k (fun p => match p with | 0 => y0 | _ + 1 => (C.obj _ _).zero) 0 = x 0) :
    ∃ y : (totMod C (k + 1)).Carrier, ∀ p, totDiffFun C k y p = x p := by
  -- Helper: from hcyc (p + 1), extract dv (x (p + 1)) = signSmul p (dh (x p))
  have hcyc_succ : ∀ p : Nat,
      (C.dv (p + 1) ((k - 1) + ((p + 1 : Nat) : Int))).toFun
        (castMod (congrArg (C.obj (p + 1)) (by omega : k + ((p + 1 : Nat) : Int) = ((k - 1) + ((p + 1 : Nat) : Int)) + 1)) (x (p + 1))) =
      (C.obj (p + 1) ((k - 1) + ((p + 1 : Nat) : Int))).signSmul p
        (castMod (congrArg (C.obj (p + 1)) (by omega : k + (p : Int) = (k - 1) + ((p + 1 : Nat) : Int)))
          ((C.dh p (k + (p : Int))).toFun (x p))) := by
    intro p
    have hp := (totDiffFun_succ C (k - 1) (by rw [Int.sub_add_cancel]; exact x) p).symm.trans (hcyc (p + 1))
    rw [totMod_sub_add, totMod_sub_add, castMod_trans,
      ← dh_cast C p (by omega : k + (p : Int) = ((k - 1) + 1) + (p : Int)), castMod_trans,
      signSmul_succ] at hp
    have hneg_eq := mod_sub_eq_zero _ ((C.obj (p + 1) ((k - 1) + ((p + 1 : Nat) : Int))).add_comm _ _ ▸ hp)
    have hres := congrArg ((C.obj (p + 1) ((k - 1) + ((p + 1 : Nat) : Int))).signSmul p) hneg_eq.symm
    rw [signSmul_signSmul] at hres
    exact hres
  -- Define by recursion on p:
  -- State p = (y_init : C^{p, k+1+p}, u_prev : Option ...)
  -- Actually, simpler: State p gives:
  --   yInit : C^{p, (k+1)+p}
  --   h_eq : if p = 0 then dv(yInit) = x 0 else (-1)^p dv(yInit) + dh(yFinal(p-1)) = x p
  -- Wait: yFinal(p-1) = yInit(p-1) + u(p-1), where u(p-1) is produced AT step p!
  -- So at step p, we only need yInit(p) and the invariant that:
  --   dh(x p) = (-1)^p dh(dv(yInit p))   [which is automatic from (-1)^p dv(yInit p) + dh(...) = x p!]
  -- Let's make the recursive type:
  --   StepData 0 = { yInit : C^{0, k+1+0} // dv(yInit) = x 0 }
  --   StepData (p+1) = { (yInit, uPrev) // dv(uPrev) = 0 ∧ (-1)^{p+1} dv(yInit) + dh(yInit_p + uPrev) = x (p+1) }
  -- Then y p = yInit p + uPrev(p+1)!!
  let P0 : Type := { z : (C.obj 0 ((k + 1) + (0 : Int))).Carrier //
    totDiffFun C k (fun q => match q with | 0 => z | _ + 1 => (C.obj _ _).zero) 0 = x 0 }
  let nextStep (p : Nat) (yPrev : (C.obj p ((k + 1) + (p : Int))).Carrier)
      (hPrev : (C.dh p (k + (p : Int))).toFun (x p) =
        (C.obj (p + 1) (k + (p : Int))).signSmul p
          ((C.dh p (k + (p : Int))).toFun
            ((C.dv p (k + (p : Int))).toFun
              (castMod (congrArg (C.obj p) (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1)) yPrev)))) :
      { pair : (C.obj (p + 1) ((k + 1) + ((p + 1 : Nat) : Int))).Carrier ×
               (C.obj p ((k + 1) + (p : Int))).Carrier //
        (C.dv p (k + (p : Int))).toFun
          (castMod (congrArg (C.obj p) (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1)) pair.2) =
          (C.obj p (k + (p : Int))).zero ∧
        (C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).add
          ((C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).signSmul (p + 1)
            ((C.dv (p + 1) (k + ((p + 1 : Nat) : Int))).toFun
              (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = (k + ((p + 1 : Nat) : Int)) + 1)) pair.1)))
          (castMod (congrArg (C.obj (p + 1)) (by omega : (k + 1) + (p : Int) = k + ((p + 1 : Nat) : Int)))
            ((C.dh p ((k + 1) + (p : Int))).toFun ((C.obj p ((k + 1) + (p : Int))).add yPrev pair.2))) =
        x (p + 1) } := by
    let q := k + ((p + 1 : Nat) : Int)
    have hq_prev : q - 1 = k + (p : Int) := by omega
    have hq_eq : (k + 1) + (p : Int) = q := by omega
    let z : (C.obj (p + 1) q).Carrier :=
      (C.obj (p + 1) q).sub (x (p + 1))
        (castMod (congrArg (C.obj (p + 1)) hq_eq) ((C.dh p ((k + 1) + (p : Int))).toFun yPrev))
    have hz_v : (chainPrevDiff (C.col (p + 1)) q).toFun z = (C.obj (p + 1) (q - 1)).zero := by
      dsimp only [chainPrevDiff, Bicomplex.col, z]
      rw [castMod_sub, linMap_map_sub]
      have h1 : (C.dv (p + 1) (q - 1)).toFun
          (castMod (congrArg (C.obj (p + 1)) (Int.sub_add_cancel q 1).symm) (x (p + 1))) =
          (C.obj (p + 1) (q - 1)).signSmul p
            (castMod (congrArg (C.obj (p + 1)) hq_prev.symm) ((C.dh p (k + (p : Int))).toFun (x p))) := by
        have hc := congrArg (castMod (congrArg (C.obj (p + 1)) (by omega : (k - 1) + ((p + 1 : Nat) : Int) = q - 1))) (hcyc_succ p)
        rw [dv_cast C (p + 1) (by omega : (k - 1) + ((p + 1 : Nat) : Int) = q - 1),
          castMod_trans, castMod_signSmul, castMod_trans] at hc
        exact hc
      have h2 : (C.dv (p + 1) (q - 1)).toFun
          (castMod (congrArg (C.obj (p + 1)) (Int.sub_add_cancel q 1).symm)
            (castMod (congrArg (C.obj (p + 1)) hq_eq) ((C.dh p ((k + 1) + (p : Int))).toFun yPrev))) =
          castMod (congrArg (C.obj (p + 1)) hq_prev.symm)
            ((C.dh p (k + (p : Int))).toFun
              ((C.dv p (k + (p : Int))).toFun
                (castMod (congrArg (C.obj p) (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1)) yPrev))) := by
        rw [castMod_trans, comm_cast C p (by omega : (k + 1) + (p : Int) = (q - 1) + 1) yPrev,
          dh_cast C p hq_prev.symm, dv_cast C p hq_prev.symm, castMod_trans]
      rw [h1, h2, hPrev, castMod_signSmul, signSmul_signSmul]
      exact (C.obj (p + 1) (q - 1)).add_neg _
    have hz_h : ∃ w : (C.obj (p + 2) (q + 1)).Carrier,
        (C.dv (p + 2) q).toFun w = (C.dh (p + 1) q).toFun z := by
      have hc := congrArg (castMod (congrArg (C.obj (p + 2)) (by omega : (k - 1) + ((p + 1 + 1 : Nat) : Int) = q))) (hcyc_succ (p + 1))
      rw [dv_cast C (p + 2) (by omega : (k - 1) + ((p + 1 + 1 : Nat) : Int) = q),
        castMod_trans, castMod_signSmul, castMod_trans] at hc
      refine ⟨(C.obj (p + 2) (q + 1)).signSmul (p + 1)
        (castMod (congrArg (C.obj (p + 2)) (by omega : k + ((p + 2 : Nat) : Int) = q + 1)) (x (p + 2))), ?_⟩
      rw [linMap_map_signSmul, hc, signSmul_signSmul]
      dsimp only [z]
      rw [linMap_map_sub, dh_comp_cast C p hq_eq yPrev]
      dsimp only [ModData.sub]
      rw [mod_neg_zero, (C.obj (p + 2) q).add_zero]
      rfl
    have hex_res := hex p z hz_v hz_h
    let u0 := Classical.choose hex_res
    let hb_ex := Classical.choose_spec hex_res
    let b0 := Classical.choose hb_ex
    have ⟨hu_v, hub⟩ := Classical.choose_spec hb_ex
    refine ⟨((C.obj (p + 1) ((k + 1) + ((p + 1 : Nat) : Int))).signSmul (p + 1)
        (castMod (congrArg (C.obj (p + 1)) (by omega : q + 1 = (k + 1) + ((p + 1 : Nat) : Int))) b0),
        castMod (congrArg (C.obj p) hq_eq.symm) u0), ?_, ?_⟩
    · have hu_v' := congrArg (castMod (congrArg (C.obj p) hq_prev)) hu_v
      dsimp only [chainPrevDiff, Bicomplex.col] at hu_v'
      rw [dv_cast C p hq_prev, castMod_zero, castMod_trans] at hu_v'
      rw [castMod_trans]
      exact hu_v'
    · rw [castMod_signSmul, linMap_map_signSmul, signSmul_signSmul, castMod_trans]
      have htrb : (C.dv (p + 1) q).toFun (castMod rfl b0) = (C.dv (p + 1) q).toFun b0 := rfl
      rw [htrb, ← hub]
      dsimp only [z, ModData.sub]
      rw [(C.dh p ((k + 1) + (p : Int))).map_add, castMod_add,
        dh_cast C p hq_eq (castMod (congrArg (C.obj p) hq_eq.symm) u0), castMod_trans]
      let M := C.obj (p + 1) q
      let A := castMod (congrArg (C.obj (p + 1)) hq_eq) ((C.dh p ((k + 1) + (p : Int))).toFun yPrev)
      let B := (C.dh p q).toFun u0
      change M.add (M.add (M.add (x (p + 1)) (M.neg A)) (M.neg B)) (M.add A B) = x (p + 1)
      rw [M.add_assoc (M.add (x (p + 1)) (M.neg A)), M.add_comm A B, ← M.add_assoc (M.neg B),
        mod_neg_add, M.zero_add, M.add_assoc, mod_neg_add, M.add_zero]
  -- Build the sequence of elements recursively on p using Nat.rec
  let build : (p : Nat) →
      { s : (C.obj p ((k + 1) + (p : Int))).Carrier //
        (C.dh p (k + (p : Int))).toFun (x p) =
          (C.obj (p + 1) (k + (p : Int))).signSmul p
            ((C.dh p (k + (p : Int))).toFun
              ((C.dv p (k + (p : Int))).toFun
                (castMod (congrArg (C.obj p) (by omega : (k + 1) + (p : Int) = (k + (p : Int)) + 1)) s))) } :=
    Nat.rec
      ⟨y0, by
        have hy0' := (totDiffFun_zero C k (fun p => match p with | 0 => y0 | _ + 1 => (C.obj _ _).zero)).symm.trans hy0
        exact congrArg (C.dh 0 (k + (0 : Int))).toFun hy0'.symm⟩
      (fun p prev =>
        let step := nextStep p prev.1 prev.2
        ⟨step.1.1, by
          have heq := step.2.2
          have hdh := congrArg (C.dh (p + 1) (k + ((p + 1 : Nat) : Int))).toFun heq.symm
          rw [(C.dh (p + 1) _).map_add, linMap_map_signSmul,
            dh_comp_cast C p (by omega : (k + 1) + (p : Int) = k + ((p + 1 : Nat) : Int)),
            (C.obj (p + 2) _).add_zero] at hdh
          exact hdh⟩)
  let uAt (p : Nat) : (C.obj p ((k + 1) + (p : Int))).Carrier :=
    (nextStep p (build p).1 (build p).2).1.2
  let y : (totMod C (k + 1)).Carrier := fun p =>
    (C.obj p ((k + 1) + (p : Int))).add (build p).1 (uAt p)
  refine ⟨y, fun p => ?_⟩
  cases p with
  | zero =>
    rw [totDiffFun_zero]
    dsimp only [y]
    rw [castMod_add, (C.dv 0 (k + ((0 : Nat) : Int))).map_add]
    have hu0 := (nextStep 0 (build 0).1 (build 0).2).2.1
    erw [hu0, (C.obj 0 (k + ((0 : Nat) : Int))).add_zero]
    exact (totDiffFun_zero C k (fun p => match p with | 0 => y0 | _ + 1 => (C.obj _ _).zero)).symm.trans hy0
  | succ p =>
    rw [totDiffFun_succ]
    dsimp only [y]
    rw [castMod_add, (C.dv (p + 1) (k + ((p + 1 : Nat) : Int))).map_add]
    have hup1 := (nextStep (p + 1) (build (p + 1)).1 (build (p + 1)).2).2.1
    rw [hup1, (C.obj (p + 1) (k + ((p + 1 : Nat) : Int))).add_zero]
    exact (nextStep p (build p).1 (build p).2).2.2

private lemma part3a (R : CommRingData) (C : Bicomplex R)
    (hex : ∀ q : Int, HasExactHorizHomology C q) (k : Int) :
    TotHasZeroHomology C k := by
  intro x hcyc
  have hx0_v : (chainPrevDiff (C.col 0) (k + (0 : Int))).toFun (x 0) =
      (C.obj 0 ((k + (0 : Int)) - 1)).zero := totDiffFun_eq_zero_p0 C k x (hcyc 0)
  have hx0_h : ∃ w : (C.obj 1 ((k + (0 : Int)) + 1)).Carrier,
      (C.dv 1 (k + (0 : Int))).toFun w = (C.dh 0 (k + (0 : Int))).toFun (x 0) := by
    have hp1 := (totDiffFun_succ C (k - 1) (by rw [Int.sub_add_cancel]; exact x) 0).symm.trans (hcyc 1)
    rw [totMod_sub_add, totMod_sub_add, castMod_trans,
      ← dh_cast C 0 (by omega : k + ((0 : Nat) : Int) = ((k - 1) + 1) + ((0 : Nat) : Int)), castMod_trans] at hp1
    have hp1' := congrArg (castMod (congrArg (C.obj 1) (by omega : (k - 1) + ((1 : Nat) : Int) = k + (0 : Int)))) hp1
    rw [castMod_add, castMod_zero, castMod_signSmul,
      dv_cast C 1 (by omega : (k - 1) + ((1 : Nat) : Int) = k + (0 : Int)),
      castMod_trans, castMod_trans] at hp1'
    have h1 : ∀ z, (C.obj 1 (k + (0 : Int))).signSmul 1 z = (C.obj 1 (k + (0 : Int))).neg z := fun _ => rfl
    rw [h1, (C.obj 1 _).add_comm] at hp1'
    exact ⟨castMod (congrArg (C.obj 1) (by omega : k + ((1 : Nat) : Int) = (k + (0 : Int)) + 1)) (x 1),
      (mod_sub_eq_zero _ hp1').symm⟩
  obtain ⟨y0', hy0'⟩ := (hex (k + (0 : Int))).1 (x 0) hx0_v hx0_h
  let y0 : (C.obj 0 ((k + 1) + (0 : Int))).Carrier :=
    castMod (congrArg (C.obj 0) (by omega : (k + (0 : Int)) + 1 = (k + 1) + (0 : Int))) y0'
  have hy0 : totDiffFun C k (fun p => match p with | 0 => y0 | _ + 1 => (C.obj _ _).zero) 0 = x 0 := by
    refine (totDiffFun_zero C k _).trans ?_
    dsimp only [y0]
    rw [castMod_trans]
    exact hy0'
  exact staircase_step C k x hcyc (fun p => (hex (k + ((p + 1 : Nat) : Int))).2 p) y0 hy0

private lemma eta_cast {R : CommRingData} (X : AugBicomplex R) {q1 q2 : Int} (h : q1 = q2)
    (a : (X.aug.obj q1).Carrier) :
    castMod (congrArg (X.bi.obj 0) h) ((X.eta.f q1).toFun a) =
      (X.eta.f q2).toFun (castMod (congrArg X.aug.obj h) a) := by
  cases h; rfl

private lemma chainPrevDiff_cast {R : CommRingData} (A : ChainComplex R) {q1 q2 : Int} (h : q1 = q2)
    (a : (A.obj q1).Carrier) :
    castMod (congrArg A.obj (by omega : q1 - 1 = q2 - 1)) ((chainPrevDiff A q1).toFun a) =
      (chainPrevDiff A q2).toFun (castMod (congrArg A.obj h) a) := by
  cases h; rfl

private lemma part3b (R : CommRingData) (X : AugBicomplex R)
    (hex : ∀ q : Int, HasExactAugHorizHomology X q) (k : Int) :
    AugTotQuasiIsoAt X k := by
  constructor
  · -- Injectivity on H_k
    intro a ha ⟨y, hy0, _⟩
    apply (hex k).1 a ha
    refine ⟨castMod (congrArg (X.bi.obj 0) (by omega : (k + 1) + (0 : Int) = k + 1)) (y 0), ?_⟩
    have hy0' := (totDiffFun_zero X.bi k y).symm.trans hy0
    have htr := congrArg (castMod (congrArg (X.bi.obj 0) (by omega : k + ((0 : Nat) : Int) = k))) hy0'
    erw [dv_cast X.bi 0 (by omega : k + ((0 : Nat) : Int) = k), castMod_trans, castMod_trans] at htr
    exact htr
  · -- Surjectivity on H_k
    intro x hcyc
    have hx0_v : (chainPrevDiff (X.bi.col 0) (k + (0 : Int))).toFun (x 0) =
        (X.bi.obj 0 ((k + (0 : Int)) - 1)).zero := totDiffFun_eq_zero_p0 X.bi k x (hcyc 0)
    have hx0_h : ∃ w : (X.bi.obj 1 ((k + (0 : Int)) + 1)).Carrier,
        (X.bi.dv 1 (k + (0 : Int))).toFun w = (X.bi.dh 0 (k + (0 : Int))).toFun (x 0) := by
      have hp1 := (totDiffFun_succ X.bi (k - 1) (by rw [Int.sub_add_cancel]; exact x) 0).symm.trans (hcyc 1)
      rw [totMod_sub_add, totMod_sub_add, castMod_trans,
        ← dh_cast X.bi 0 (by omega : k + ((0 : Nat) : Int) = ((k - 1) + 1) + ((0 : Nat) : Int)), castMod_trans] at hp1
      have hp1' := congrArg (castMod (congrArg (X.bi.obj 1) (by omega : (k - 1) + ((1 : Nat) : Int) = k + (0 : Int)))) hp1
      rw [castMod_add, castMod_zero, castMod_signSmul,
        dv_cast X.bi 1 (by omega : (k - 1) + ((1 : Nat) : Int) = k + (0 : Int)),
        castMod_trans, castMod_trans] at hp1'
      have h1 : ∀ z, (X.bi.obj 1 (k + (0 : Int))).signSmul 1 z = (X.bi.obj 1 (k + (0 : Int))).neg z := fun _ => rfl
      rw [h1, (X.bi.obj 1 _).add_comm] at hp1'
      exact ⟨castMod (congrArg (X.bi.obj 1) (by omega : k + ((1 : Nat) : Int) = (k + (0 : Int)) + 1)) (x 1),
        (mod_sub_eq_zero _ hp1').symm⟩
    obtain ⟨a', b0', ha', hab⟩ := (hex (k + (0 : Int))).2.1 (x 0) hx0_v hx0_h
    have heq0 : k + (0 : Int) = k := Int.add_zero k
    let a : (X.aug.obj k).Carrier := castMod (congrArg X.aug.obj heq0) a'
    have ha : (chainPrevDiff X.aug k).toFun a = (X.aug.obj (k - 1)).zero := by
      dsimp only [a]
      rw [← chainPrevDiff_cast X.aug heq0 a', ha', castMod_zero]
    -- Define x' : Tot_k with x' 0 = η(a) - x 0 and x' (p+1) = -(x (p+1))
    let x' : (totMod X.bi k).Carrier := fun p =>
      match p with
      | 0 => (X.bi.obj 0 (k + (0 : Int))).sub
          (castMod (congrArg (X.bi.obj 0) heq0.symm) ((X.eta.f k).toFun a)) (x 0)
      | p + 1 => (X.bi.obj (p + 1) (k + ((p + 1 : Nat) : Int))).neg (x (p + 1))
    have hcyc' : ∀ p, totDiffFun X.bi (k - 1) (by rw [Int.sub_add_cancel]; exact x') p =
        (X.bi.obj p ((k - 1) + (p : Int))).zero := by
      intro p
      cases p with
      | zero =>
        have hp := (totDiffFun_zero X.bi (k - 1) (by rw [Int.sub_add_cancel]; exact x)).symm.trans (hcyc 0)
        refine (totDiffFun_zero X.bi (k - 1) (by rw [Int.sub_add_cancel]; exact x')).trans ?_
        rw [totMod_sub_add, castMod_trans] at hp ⊢
        dsimp only [x']
        erw [castMod_sub, linMap_map_sub, hp]
        dsimp only [ModData.sub]
        erw [mod_neg_zero, (X.bi.obj 0 _).add_zero]
        have heta_v : (X.bi.dv 0 ((k - 1) + ((0 : Nat) : Int))).toFun
            (castMod (congrArg (X.bi.obj 0) (by omega : k + ((0 : Nat) : Int) = ((k - 1) + ((0 : Nat) : Int)) + 1))
              (castMod (congrArg (X.bi.obj 0) heq0.symm) ((X.eta.f k).toFun a))) =
            (X.bi.obj 0 ((k - 1) + ((0 : Nat) : Int))).zero := by
          erw [castMod_trans, eta_cast X (by omega : k = ((k - 1) + ((0 : Nat) : Int)) + 1) a]
          have hcomm := X.eta.comm ((k - 1) + ((0 : Nat) : Int)) (castMod (congrArg X.aug.obj (by omega : k = ((k - 1) + ((0 : Nat) : Int)) + 1)) a)
          refine hcomm.trans ?_
          have hha := congrArg (castMod (congrArg X.aug.obj (by omega : k - 1 = (k - 1) + ((0 : Nat) : Int)))) ha
          dsimp only [chainPrevDiff] at hha
          have hda : (X.aug.d ((k - 1) + ((0 : Nat) : Int))).toFun
              (castMod (congrArg X.aug.obj (by omega : k = ((k - 1) + ((0 : Nat) : Int)) + 1)) a) =
              (X.aug.obj ((k - 1) + ((0 : Nat) : Int))).zero := by
            have hd_cast : ∀ {q1 q2 : Int} (h : q1 = q2) (z : (X.aug.obj (q1 + 1)).Carrier),
                castMod (congrArg X.aug.obj h) ((X.aug.d q1).toFun z) =
                  (X.aug.d q2).toFun (castMod (congrArg X.aug.obj (by omega : q1 + 1 = q2 + 1)) z) := by
              intro q1 q2 h z; cases h; rfl
            rw [hd_cast (by omega : k - 1 = (k - 1) + ((0 : Nat) : Int)), castMod_zero, castMod_trans] at hha
            exact hha
          rw [hda, linMap_map_zero]
          rfl
        exact heta_v
      | succ p =>
        have hp := (totDiffFun_succ X.bi (k - 1) (by rw [Int.sub_add_cancel]; exact x) p).symm.trans (hcyc (p + 1))
        refine (totDiffFun_succ X.bi (k - 1) (by rw [Int.sub_add_cancel]; exact x') p).trans ?_
        rw [totMod_sub_add, totMod_sub_add, castMod_trans] at hp ⊢
        cases p with
        | zero =>
          dsimp only [x']
          erw [castMod_neg, linMap_map_neg, signSmul_neg, castMod_sub, linMap_map_sub, castMod_sub]
          have hdh_eta : (X.bi.dh 0 (((k - 1) + 1) + ((0 : Nat) : Int))).toFun
              (castMod (congrArg (X.bi.obj 0) (by omega : k + ((0 : Nat) : Int) = ((k - 1) + 1) + ((0 : Nat) : Int)))
                (castMod (congrArg (X.bi.obj 0) heq0.symm) ((X.eta.f k).toFun a))) =
              (X.bi.obj 1 (((k - 1) + 1) + ((0 : Nat) : Int))).zero := by
            erw [castMod_trans, eta_cast X (by omega : k = ((k - 1) + 1) + ((0 : Nat) : Int)) a]
            exact X.eta_dh (((k - 1) + 1) + ((0 : Nat) : Int)) _
          erw [hdh_eta, castMod_zero]
          dsimp only [ModData.sub]
          erw [(X.bi.obj 1 _).zero_add, ← mod_neg_add_distrib, hp, mod_neg_zero]
        | succ p =>
          dsimp only [x']
          rw [castMod_neg, linMap_map_neg, signSmul_neg, castMod_neg, linMap_map_neg, castMod_neg,
            ← mod_neg_add_distrib, hp, mod_neg_zero]
    let y0 : (X.bi.obj 0 ((k + 1) + (0 : Int))).Carrier :=
      (X.bi.obj 0 ((k + 1) + (0 : Int))).neg
        (castMod (congrArg (X.bi.obj 0) (by omega : (k + (0 : Int)) + 1 = (k + 1) + (0 : Int))) b0')
    have hy0 : totDiffFun X.bi k (fun p => match p with | 0 => y0 | _ + 1 => (X.bi.obj _ _).zero) 0 = x' 0 := by
      refine (totDiffFun_zero X.bi k _).trans ?_
      dsimp only [y0, x']
      erw [castMod_neg, linMap_map_neg, castMod_trans]
      have htrb : (X.bi.dv 0 (k + (0 : Int))).toFun (castMod rfl b0') = (X.bi.dv 0 (k + (0 : Int))).toFun b0' := rfl
      erw [htrb, ← hab]
      have hneg_sub : ∀ (M : ModData R) (u v : M.Carrier), M.neg (M.sub u v) = M.sub v u := by
        intro M u v; dsimp only [ModData.sub]; rw [mod_neg_add_distrib, mod_neg_neg, M.add_comm]
      erw [hneg_sub, eta_cast X heq0.symm a]
      dsimp only [a]
      erw [castMod_trans]
      rfl
    obtain ⟨y, hy⟩ := staircase_step X.bi k x' hcyc' (fun p => (hex (k + ((p + 1 : Nat) : Int))).2.2 p) y0 hy0
    refine ⟨a, y, ha, (hy 0).symm, fun p => (hy (p + 1)).symm⟩

/-! ### Section 4: Transitivity Filtration Descent for `Λ^i L_{(-)/R}` (Part 4) -/

private lemma totDiffFun_ses_iota {R : CommRingData} {X Y Z : Bicomplex R}
    (S : BicomplexSES X Y Z) (k : Int) (u : (totMod X (k + 1)).Carrier) (p : Nat) :
    totDiffFun Y k (fun q => (S.ι q ((k + 1) + (q : Int))).toFun (u q)) p =
      (S.ι p (k + (p : Int))).toFun (totDiffFun X k u p) := by
  have hcast_ι : ∀ (r : Nat) {q1 q2 : Int} (hq : q1 = q2) (v : (X.obj r q1).Carrier),
      castMod (congrArg (Y.obj r) hq) ((S.ι r q1).toFun v) =
        (S.ι r q2).toFun (castMod (congrArg (X.obj r) hq) v) := by
    intro r _ _ hq v; cases hq; rfl
  cases p with
  | zero =>
    rw [totDiffFun_zero X k u, totDiffFun_zero Y k (fun q => (S.ι q ((k + 1) + (q : Int))).toFun (u q)),
      hcast_ι 0 (by omega) (u 0), S.ι_dv]
  | succ p =>
    rw [totDiffFun_succ X k u p, totDiffFun_succ Y k (fun q => (S.ι q ((k + 1) + (q : Int))).toFun (u q)) p,
      hcast_ι (p + 1) (by omega) (u (p + 1)), S.ι_dv, ← linMap_map_signSmul, S.ι_dh,
      hcast_ι (p + 1) (by omega), ← (S.ι (p + 1) _).map_add]

private lemma totDiffFun_ses_pi {R : CommRingData} {X Y Z : Bicomplex R}
    (S : BicomplexSES X Y Z) (k : Int) (u : (totMod Y (k + 1)).Carrier) (p : Nat) :
    totDiffFun Z k (fun q => (S.π q ((k + 1) + (q : Int))).toFun (u q)) p =
      (S.π p (k + (p : Int))).toFun (totDiffFun Y k u p) := by
  have hcast_π : ∀ (r : Nat) {q1 q2 : Int} (hq : q1 = q2) (v : (Y.obj r q1).Carrier),
      castMod (congrArg (Z.obj r) hq) ((S.π r q1).toFun v) =
        (S.π r q2).toFun (castMod (congrArg (Y.obj r) hq) v) := by
    intro r _ _ hq v; cases hq; rfl
  cases p with
  | zero =>
    rw [totDiffFun_zero Y k u, totDiffFun_zero Z k (fun q => (S.π q ((k + 1) + (q : Int))).toFun (u q)),
      hcast_π 0 (by omega) (u 0), S.π_dv]
  | succ p =>
    rw [totDiffFun_succ Y k u p, totDiffFun_succ Z k (fun q => (S.π q ((k + 1) + (q : Int))).toFun (u q)) p,
      hcast_π (p + 1) (by omega) (u (p + 1)), S.π_dv, ← linMap_map_signSmul, S.π_dh,
      hcast_π (p + 1) (by omega), ← (S.π (p + 1) _).map_add]

private lemma totDiffFun_sub {R : CommRingData} (C : Bicomplex R) (k : Int)
    (u v : (totMod C (k + 1)).Carrier) (p : Nat) :
    totDiffFun C k (fun q => (C.obj q ((k + 1) + (q : Int))).sub (u q) (v q)) p =
      (C.obj p (k + (p : Int))).sub (totDiffFun C k u p) (totDiffFun C k v p) := by
  cases p with
  | zero =>
    rw [totDiffFun_zero C k u, totDiffFun_zero C k v,
      totDiffFun_zero C k (fun q => (C.obj q ((k + 1) + (q : Int))).sub (u q) (v q)), castMod_sub, linMap_map_sub]
  | succ p =>
    rw [totDiffFun_succ C k u p, totDiffFun_succ C k v p,
      totDiffFun_succ C k (fun q => (C.obj q ((k + 1) + (q : Int))).sub (u q) (v q)) p,
      castMod_sub, linMap_map_sub, ModData.sub, signSmul_add, signSmul_neg,
      linMap_map_sub, castMod_sub]
    let M := C.obj (p + 1) (k + ((p + 1 : Nat) : Int))
    dsimp only [ModData.sub]
    rw [mod_neg_add_distrib, M.add_assoc, ← M.add_assoc (M.neg _),
      M.add_comm (M.neg _), M.add_assoc, ← M.add_assoc]

private lemma totDiffFun_comp_zero {R : CommRingData} (C : Bicomplex R) (k : Int)
    (w : (totMod C ((k + 1) + 1)).Carrier) (p : Nat) :
    totDiffFun C k (totDiffFun C (k + 1) w) p = (C.obj p (k + (p : Int))).zero := by
  cases p with
  | zero =>
    rw [totDiffFun_zero C k (totDiffFun C (k + 1) w), totDiffFun_zero C (k + 1) w,
      dv_comp_cast C 0 (by omega : (k + 1) + ((0 : Nat) : Int) = (k + ((0 : Nat) : Int)) + 1)]
  | succ p =>
    cases p with
    | zero =>
      rw [totDiffFun_succ C k (totDiffFun C (k + 1) w) 0, totDiffFun_succ C (k + 1) w 0, totDiffFun_zero C (k + 1) w,
        castMod_add, (C.dv 1 _).map_add, castMod_signSmul, linMap_map_signSmul,
        dv_comp_cast C 1 (by omega : (k + 1) + ((1 : Nat) : Int) = (k + ((1 : Nat) : Int)) + 1),
        signSmul_zero, (C.obj 1 _).zero_add,
        castMod_trans, comm_cast C 0 (by omega : ((k + 1) + 1) + ((0 : Nat) : Int) = (k + ((1 : Nat) : Int)) + 1) (w 0),
        dh_cast C 0 (by omega : (k + 1) + ((0 : Nat) : Int) = k + ((1 : Nat) : Int)),
        dv_cast C 0 (by omega : (k + 1) + ((0 : Nat) : Int) = k + ((1 : Nat) : Int)),
        castMod_trans]
      have h1 : ∀ z, (C.obj 1 (k + ((1 : Nat) : Int))).signSmul 1 z = (C.obj 1 (k + ((1 : Nat) : Int))).neg z := fun _ => rfl
      rw [h1, mod_neg_add]
    | succ p =>
      rw [totDiffFun_succ C k (totDiffFun C (k + 1) w) (p + 1),
        totDiffFun_succ C (k + 1) w (p + 1), totDiffFun_succ C (k + 1) w p,
        castMod_add, (C.dv (p + 2) _).map_add, castMod_signSmul, linMap_map_signSmul,
        dv_comp_cast C (p + 2) (by omega : (k + 1) + ((p + 2 : Nat) : Int) = (k + ((p + 2 : Nat) : Int)) + 1),
        signSmul_zero, (C.obj (p + 2) _).zero_add,
        (C.dh (p + 1) _).map_add, castMod_add, linMap_map_signSmul, castMod_signSmul,
        dh_comp_cast C p (by omega : ((k + 1) + 1) + (p : Int) = (k + 1) + ((p + 1 : Nat) : Int)),
        castMod_zero, (C.obj (p + 2) _).add_zero,
        castMod_trans, comm_cast C (p + 1) (by omega : ((k + 1) + 1) + ((p + 1 : Nat) : Int) = (k + ((p + 2 : Nat) : Int)) + 1) (w (p + 1)),
        dh_cast C (p + 1) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = k + ((p + 2 : Nat) : Int)),
        dv_cast C (p + 1) (by omega : (k + 1) + ((p + 1 : Nat) : Int) = k + ((p + 2 : Nat) : Int)),
        castMod_trans, signSmul_succ, mod_neg_add]

private lemma totDiffFun_cast {R : CommRingData} (C : Bicomplex R) {k1 k2 : Int} (h : k1 = k2)
    (x : (totMod C (k1 + 1)).Carrier) (p : Nat) :
    castMod (congrArg (C.obj p) (by omega : k1 + (p : Int) = k2 + (p : Int))) (totDiffFun C k1 x p) =
      totDiffFun C k2 (castMod (congrArg (totMod C) (by omega : k1 + 1 = k2 + 1)) x) p := by
  cases h; rfl

private lemma ses_transfer_augTotQuasiIso {R : CommRingData}
    (A : ChainComplex R) (X Y Z : Bicomplex R)
    (S : BicomplexSES X Y Z)
    (etaX : ChainMap A (X.col 0))
    (etaX_dh : ∀ q a, (X.dh 0 q).toFun ((etaX.f q).toFun a) = (X.obj 1 q).zero)
    (etaY : ChainMap A (Y.col 0))
    (etaY_dh : ∀ q a, (Y.dh 0 q).toFun ((etaY.f q).toFun a) = (Y.obj 1 q).zero)
    (hcompat : ∀ q a, (S.ι 0 q).toFun ((etaX.f q).toFun a) = (etaY.f q).toFun a)
    (hZ : ∀ k : Int, TotHasZeroHomology Z k)
    (hX : ∀ k : Int, AugTotQuasiIsoAt ⟨A, X, etaX, etaX_dh⟩ k) :
    ∀ k : Int, AugTotQuasiIsoAt ⟨A, Y, etaY, etaY_dh⟩ k := by
  intro k
  constructor
  · -- Injectivity on H_k
    intro a ha ⟨y, hy0, hy_succ⟩
    have hπy_cyc : ∀ p, totDiffFun Z k (fun q => (S.π q ((k + 1) + (q : Int))).toFun (y q)) p =
        (Z.obj p (k + (p : Int))).zero := by
      intro p
      have h1 := totDiffFun_ses_pi S k y p
      cases p with
      | zero =>
        rw [h1, hy0]
        have hcast : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (Y.obj 0 q1).Carrier),
            (S.π 0 q2).toFun (castMod (congrArg (Y.obj 0) hq) v) =
              castMod (congrArg (Z.obj 0) hq) ((S.π 0 q1).toFun v) := by
          intro q1 q2 hq v; cases hq; rfl
        erw [hcast k (k + ((0 : Nat) : Int)) (by omega) ((etaY.f k).toFun a), ← hcompat k a, (S.exact 0 k).1, castMod_zero]
      | succ p =>
        rw [h1, hy_succ p, linMap_map_zero]
    have hπy_cyc' : ∀ p, totDiffFun Z ((k + 1) - 1)
        (by rw [Int.sub_add_cancel]; exact (fun q => (S.π q ((k + 1) + (q : Int))).toFun (y q))) p =
        (Z.obj p (((k + 1) - 1) + (p : Int))).zero := by
      intro p
      have h1 := congrArg (castMod (congrArg (Z.obj p) (by omega : k + (p : Int) = ((k + 1) - 1) + (p : Int)))) (hπy_cyc p)
      rw [totDiffFun_cast Z (by omega : k = (k + 1) - 1) (fun q => (S.π q ((k + 1) + (q : Int))).toFun (y q)) p, castMod_zero] at h1
      rw [← h1]
      congr 1
      have htr : ∀ (k1 k2 : Int) (hk : k1 = k2) (z : (totMod Z k2).Carrier),
          (by rw [hk]; exact z : (totMod Z k1).Carrier) = castMod (congrArg (totMod Z) hk.symm) z := by
        intro _ _ hk z; cases hk; rfl
      exact htr (((k + 1) - 1) + 1) (k + 1) (Int.sub_add_cancel (k + 1) 1) _
    obtain ⟨w, hw⟩ := hZ (k + 1) (fun q => (S.π q ((k + 1) + (q : Int))).toFun (y q)) hπy_cyc'
    let wY : (totMod Y (k + 1 + 1)).Carrier := fun q =>
      Classical.choose (S.π_surj q ((k + 1 + 1) + (q : Int)) (w q))
    have hwY : ∀ q, (S.π q ((k + 1 + 1) + (q : Int))).toFun (wY q) = w q := fun q =>
      Classical.choose_spec (S.π_surj q ((k + 1 + 1) + (q : Int)) (w q))
    let y' : (totMod Y (k + 1)).Carrier := fun q =>
      (Y.obj q ((k + 1) + (q : Int))).sub (y q) (totDiffFun Y (k + 1) wY q)
    have hπy' : ∀ q, (S.π q ((k + 1) + (q : Int))).toFun (y' q) = (Z.obj q ((k + 1) + (q : Int))).zero := by
      intro q
      dsimp only [y']
      rw [linMap_map_sub, ← totDiffFun_ses_pi S (k + 1) wY q]
      have hfun : (fun r => (S.π r ((k + 1 + 1) + (r : Int))).toFun (wY r)) = w := funext hwY
      rw [hfun, hw q]
      exact (Z.obj q _).add_neg _
    let yX : (totMod X (k + 1)).Carrier := fun q =>
      Classical.choose ((S.exact q ((k + 1) + (q : Int))).2 (y' q) (hπy' q))
    have hyX : ∀ q, (S.ι q ((k + 1) + (q : Int))).toFun (yX q) = y' q := fun q =>
      Classical.choose_spec ((S.exact q ((k + 1) + (q : Int))).2 (y' q) (hπy' q))
    apply (hX k).1 a ha
    refine ⟨yX, ?_, ?_⟩
    · apply S.ι_inj 0 (k + (0 : Int))
      dsimp only
      erw [← totDiffFun_ses_iota S k yX 0]
      have hfun : (fun q => (S.ι q ((k + 1) + (q : Int))).toFun (yX q)) = y' := funext hyX
      rw [hfun]
      dsimp only [y']
      erw [totDiffFun_sub, totDiffFun_comp_zero Y k wY 0, ModData.sub, mod_neg_zero, (Y.obj 0 _).add_zero, hy0]
      have hcast : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (X.obj 0 q1).Carrier),
          (S.ι 0 q2).toFun (castMod (congrArg (X.obj 0) hq) v) =
            castMod (congrArg (Y.obj 0) hq) ((S.ι 0 q1).toFun v) := by
        intro q1 q2 hq v; cases hq; rfl
      erw [hcast k (k + ((0 : Nat) : Int)) (by omega) ((etaX.f k).toFun a), hcompat k a]
    · intro p
      apply S.ι_inj (p + 1) (k + ((p + 1 : Nat) : Int))
      dsimp only
      rw [← totDiffFun_ses_iota S k yX (p + 1), linMap_map_zero]
      have hfun : (fun q => (S.ι q ((k + 1) + (q : Int))).toFun (yX q)) = y' := funext hyX
      rw [hfun]
      dsimp only [y']
      erw [totDiffFun_sub, totDiffFun_comp_zero Y k wY (p + 1), ModData.sub, mod_neg_zero, (Y.obj (p + 1) _).add_zero, hy_succ p]
  · -- Surjectivity on H_k
    intro x hcyc
    dsimp only at hcyc
    have hπx_cyc : ∀ p, totDiffFun Z (k - 1)
        (by rw [Int.sub_add_cancel]; exact (fun q => (S.π q (k + (q : Int))).toFun (x q))) p =
        (Z.obj p ((k - 1) + (p : Int))).zero := by
      intro p
      have h1 := totDiffFun_ses_pi S (k - 1) (by rw [Int.sub_add_cancel]; exact x) p
      erw [hcyc p, linMap_map_zero] at h1
      have hfun : (fun q => (S.π q (((k - 1) + 1) + (q : Int))).toFun
          ((by rw [Int.sub_add_cancel]; exact x : (totMod Y ((k - 1) + 1)).Carrier) q)) =
          (by rw [Int.sub_add_cancel]; exact (fun q => (S.π q (k + (q : Int))).toFun (x q))) := by
        funext q
        erw [totMod_sub_add Y k x q, totMod_sub_add Z k (fun q => (S.π q (k + (q : Int))).toFun (x q)) q]
        have hcast : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (Y.obj q q1).Carrier),
            (S.π q q2).toFun (castMod (congrArg (Y.obj q) hq) v) =
              castMod (congrArg (Z.obj q) hq) ((S.π q q1).toFun v) := by
          intro q1 q2 hq v; cases hq; rfl
        exact hcast _ _ (by omega) (x q)
      rw [← hfun]; exact h1
    obtain ⟨w, hw⟩ := hZ k (fun q => (S.π q (k + (q : Int))).toFun (x q)) hπx_cyc
    let wY : (totMod Y (k + 1)).Carrier := fun q =>
      Classical.choose (S.π_surj q ((k + 1) + (q : Int)) (w q))
    have hwY : ∀ q, (S.π q ((k + 1) + (q : Int))).toFun (wY q) = w q := fun q =>
      Classical.choose_spec (S.π_surj q ((k + 1) + (q : Int)) (w q))
    let x' : (totMod Y k).Carrier := fun q =>
      (Y.obj q (k + (q : Int))).sub (x q) (totDiffFun Y k wY q)
    have hπx' : ∀ q, (S.π q (k + (q : Int))).toFun (x' q) = (Z.obj q (k + (q : Int))).zero := by
      intro q
      dsimp only [x']
      rw [linMap_map_sub, ← totDiffFun_ses_pi S k wY q]
      have hfun : (fun r => (S.π r ((k + 1) + (r : Int))).toFun (wY r)) = w := funext hwY
      rw [hfun, hw q]
      exact (Z.obj q _).add_neg _
    let xX : (totMod X k).Carrier := fun q =>
      Classical.choose ((S.exact q (k + (q : Int))).2 (x' q) (hπx' q))
    have hxX : ∀ q, (S.ι q (k + (q : Int))).toFun (xX q) = x' q := fun q =>
      Classical.choose_spec ((S.exact q (k + (q : Int))).2 (x' q) (hπx' q))
    have hDD : ∀ p, totDiffFun Y (k - 1) (by rw [Int.sub_add_cancel]; exact totDiffFun Y k wY) p =
        (Y.obj p ((k - 1) + (p : Int))).zero := by
      intro p
      have htr : (by rw [Int.sub_add_cancel]; exact totDiffFun Y k wY : (totMod Y ((k - 1) + 1)).Carrier) =
          totDiffFun Y ((k - 1) + 1) (castMod (congrArg (totMod Y) (by omega : k + 1 = ((k - 1) + 1) + 1)) wY) := by
        funext q
        rw [totMod_sub_add Y k (totDiffFun Y k wY) q, totDiffFun_cast Y (by omega : k = (k - 1) + 1) wY q]
      erw [htr]
      exact totDiffFun_comp_zero Y (k - 1) _ p
    have hxX_cyc : ∀ p, totDiffFun X (k - 1) (by rw [Int.sub_add_cancel]; exact xX) p =
        (X.obj p ((k - 1) + (p : Int))).zero := by
      intro p
      apply S.ι_inj p ((k - 1) + (p : Int))
      refine (totDiffFun_ses_iota S (k - 1) (by rw [Int.sub_add_cancel]; exact xX) p).symm.trans ?_
      rw [linMap_map_zero]
      have hfun : (fun q => (S.ι q (((k - 1) + 1) + (q : Int))).toFun
          ((by rw [Int.sub_add_cancel]; exact xX : (totMod X ((k - 1) + 1)).Carrier) q)) =
          (by rw [Int.sub_add_cancel]; exact x') := by
        funext q
        erw [totMod_sub_add X k xX q, totMod_sub_add Y k x' q, ← hxX q]
        have hcast : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (X.obj q q1).Carrier),
            (S.ι q q2).toFun (castMod (congrArg (X.obj q) hq) v) =
              castMod (congrArg (Y.obj q) hq) ((S.ι q q1).toFun v) := by
          intro q1 q2 hq v; cases hq; rfl
        exact hcast _ _ (by omega) (xX q)
      rw [hfun]
      have hsub_eq : (by rw [Int.sub_add_cancel]; exact x' : (totMod Y ((k - 1) + 1)).Carrier) =
          fun q => (Y.obj q (((k - 1) + 1) + (q : Int))).sub
            ((by rw [Int.sub_add_cancel]; exact x : (totMod Y ((k - 1) + 1)).Carrier) q)
            ((by rw [Int.sub_add_cancel]; exact totDiffFun Y k wY : (totMod Y ((k - 1) + 1)).Carrier) q) := by
        funext q
        erw [totMod_sub_add Y k x' q, totMod_sub_add Y k x q, totMod_sub_add Y k (totDiffFun Y k wY) q]
        exact castMod_sub _ (x q) (totDiffFun Y k wY q)
      erw [hsub_eq, totDiffFun_sub, hcyc p, hDD p, ModData.sub, mod_neg_zero, (Y.obj p _).add_zero]
    obtain ⟨a, yX, ha, hy0, hy_succ⟩ := (hX k).2 xX hxX_cyc
    let y : (totMod Y (k + 1)).Carrier := fun q =>
      (Y.obj q ((k + 1) + (q : Int))).sub ((S.ι q ((k + 1) + (q : Int))).toFun (yX q)) (wY q)
    refine ⟨a, y, ha, ?_, ?_⟩
    · dsimp only [y]
      erw [totDiffFun_sub, totDiffFun_ses_iota S k yX 0, ← hy0, linMap_map_sub]
      have hcast : ∀ (q1 q2 : Int) (hq : q1 = q2) (v : (X.obj 0 q1).Carrier),
          (S.ι 0 q2).toFun (castMod (congrArg (X.obj 0) hq) v) =
            castMod (congrArg (Y.obj 0) hq) ((S.ι 0 q1).toFun v) := by
        intro q1 q2 hq v; cases hq; rfl
      erw [hcast k (k + ((0 : Nat) : Int)) (by omega) ((etaX.f k).toFun a), hcompat k a, hxX 0]
      dsimp only [x', ModData.sub]
      let M := Y.obj 0 (k + (0 : Int))
      let A := castMod (congrArg (Y.obj 0) (Int.add_zero k).symm) ((etaY.f k).toFun a)
      let W0 := totDiffFun Y k wY 0
      change M.add A (M.neg (x 0)) = M.add (M.add A (M.neg (M.add (x 0) (M.neg W0)))) (M.neg W0)
      rw [mod_neg_add_distrib, mod_neg_neg, M.add_assoc, M.add_assoc, M.add_neg, M.add_zero]
    · intro p
      dsimp only [y]
      erw [totDiffFun_sub, totDiffFun_ses_iota S k yX (p + 1), ← hy_succ p, linMap_map_neg, hxX (p + 1)]
      dsimp only [x', ModData.sub]
      let M := Y.obj (p + 1) (k + ((p + 1 : Nat) : Int))
      let Wp := totDiffFun Y k wY (p + 1)
      change M.neg (x (p + 1)) = M.add (M.neg (M.add (x (p + 1)) (M.neg Wp))) (M.neg Wp)
      rw [mod_neg_add_distrib, mod_neg_neg, M.add_assoc, M.add_neg, M.add_zero]

private lemma augTotQuasiIsoAt_of_eq {R : CommRingData}
    {A1 A2 : ChainComplex R} {B1 B2 : Bicomplex R}
    {e1 : ChainMap A1 (B1.col 0)} {e2 : ChainMap A2 (B2.col 0)}
    {hdh1 : ∀ q a, (B1.dh 0 q).toFun ((e1.f q).toFun a) = (B1.obj 1 q).zero}
    {hdh2 : ∀ q a, (B2.dh 0 q).toFun ((e2.f q).toFun a) = (B2.obj 1 q).zero}
    (hA : A1 = A2) (hB : B1 = B2)
    (he : ∀ q (a : (A1.obj q).Carrier),
      (hB ▸ (e1.f q).toFun a : (B2.obj 0 q).Carrier) = (e2.f q).toFun (hA ▸ a))
    {k : Int} (h : AugTotQuasiIsoAt ⟨A1, B1, e1, hdh1⟩ k) :
    AugTotQuasiIsoAt ⟨A2, B2, e2, hdh2⟩ k := by
  cases hA; cases hB
  refine ⟨fun a ha ⟨y, hy0, hys⟩ => h.1 a ha ⟨y, by dsimp only at hy0 ⊢; have hek := he k a; dsimp only at hek; rw [hek]; exact hy0, hys⟩,
    fun x hcyc => ?_⟩
  obtain ⟨a, y, ha, hy0, hys⟩ := h.2 x hcyc
  exact ⟨a, y, ha, by dsimp only at hy0 ⊢; have hek := he k a; dsimp only at hek; rw [← hek]; exact hy0, hys⟩

private lemma dh_zero_of_eq {R : CommRingData}
    {A1 A2 : ChainComplex R} {B1 B2 : Bicomplex R}
    {e1 : ChainMap A1 (B1.col 0)} {e2 : ChainMap A2 (B2.col 0)}
    (hA : A1 = A2) (hB : B1 = B2)
    (he : ∀ q (a : (A1.obj q).Carrier),
      (hB ▸ (e1.f q).toFun a : (B2.obj 0 q).Carrier) = (e2.f q).toFun (hA ▸ a))
    (hdh1 : ∀ q a, (B1.dh 0 q).toFun ((e1.f q).toFun a) = (B1.obj 1 q).zero) :
    ∀ q a, (B2.dh 0 q).toFun ((e2.f q).toFun a) = (B2.obj 1 q).zero := by
  cases hA; cases hB
  intro q a
  rw [← he q a]
  exact hdh1 q a

private lemma part4 (R A B : SimpRingStrict) (ff : FaithfullyFlatSCR R A B)
    (D : CotangentDescentData ff) :
    (∀ (j m : Nat) (hm : m ≥ 1) (k : Int), TotHasZeroHomology (D.relPiece j m) k) ∧
    (∀ (k : Int), AugTotQuasiIsoAt (D.augWedge 1) k) ∧
    (∀ (i : Nat) (k : Int), AugTotQuasiIsoAt (D.augWedge i) k) := by
  have hrel : ∀ (j m : Nat) (hm : m ≥ 1) (k : Int), TotHasZeroHomology (D.relPiece j m) k := by
    intro j m hm k
    apply part3a ff.pi0A (D.relPiece j m)
    intro q
    apply D.relH_exact_imp j m q hm
    have ⟨_, h1, hp⟩ := part2 ff.pi0A ff.pi0B ff.pi0Map ff.pi0Map_ff (D.relH j m q) (D.relH_split j m q hm)
    exact ⟨h1, hp⟩
  have hwedge : ∀ (i : Nat) (k : Int), AugTotQuasiIsoAt (D.augWedge i) k := by
    intro i
    have hflat : ∀ k : Int, AugTotQuasiIsoAt (D.flatPiece i) k := by
      intro k
      apply part3b ff.pi0A (D.flatPiece i)
      intro q
      apply D.flatH_exact_imp i q
      exact part2 ff.pi0A ff.pi0B ff.pi0Map ff.pi0Map_ff (D.flatH i q) (D.flatH_split i q)
    have hfilt_dh : ∀ (s : Nat) (hs : s ≤ i) (q : Int) (a : ((D.wedgeA i).obj q).Carrier),
        ((D.filt i s).dh 0 q).toFun (((D.filt_aug i s hs).f q).toFun a) = ((D.filt i s).obj 1 q).zero := by
      intro s hs q a
      induction s with
      | zero =>
        exact dh_zero_of_eq (D.augWedge_aug i) ((D.augWedge_bi i).trans (D.filt_zero i).symm)
          (fun q' a' => by
            have h := D.filt_aug_zero i q' (D.augWedge_aug i ▸ a')
            have htr : ∀ (A1 A2 : ChainComplex ff.pi0A) (B1 B2 B3 : Bicomplex ff.pi0A)
                (hA : A1 = A2) (hB1 : B1 = B2) (hB2 : B3 = B2)
                (f1 : (A1.obj q').Carrier → (B1.obj 0 q').Carrier)
                (f2 : (A2.obj q').Carrier → (B3.obj 0 q').Carrier)
                (a0 : (A1.obj q').Carrier),
                f2 (hA ▸ a0) = (hB2.symm ▸ (hB1 ▸ f1 (hA.symm ▸ (hA ▸ a0)))) →
                ((hB1.trans hB2.symm) ▸ f1 a0 : (B3.obj 0 q').Carrier) = f2 (hA ▸ a0) := by
              intro _ _ _ _ _ hA hB1 hB2 _ _ _ hxy; cases hA; cases hB1; cases hB2; exact hxy.symm
            exact htr _ _ _ _ _ (D.augWedge_aug i) (D.augWedge_bi i) (D.filt_zero i)
              ((D.augWedge i).eta.f q').toFun ((D.filt_aug i 0 (Nat.zero_le i)).f q').toFun a' h)
          (D.augWedge i).eta_dh q a
      | succ s ih =>
        have hlt : s < i := hs
        let hses := D.filt_ses i s hlt
        apply hses.ι_inj 1 q
        erw [← hses.ι_dh 0 q, D.filt_aug_compat i s hlt q a, linMap_map_zero]
        exact ih (Nat.le_of_lt hlt)
    have hdesc : ∀ (d : Nat) (hd : d ≤ i) (k : Int),
        AugTotQuasiIsoAt ⟨D.wedgeA i, D.filt i (i - d), D.filt_aug i (i - d) (Nat.sub_le i d),
          hfilt_dh (i - d) (Nat.sub_le i d)⟩ k := by
      intro d
      induction d with
      | zero =>
        intro _ k
        exact augTotQuasiIsoAt_of_eq (D.flatPiece_aug i) (D.filt_top i).symm
          (fun q a => by
            have h := D.filt_aug_top i q (D.flatPiece_aug i ▸ a)
            have htr : ∀ (A1 A2 : ChainComplex ff.pi0A) (B1 B2 : Bicomplex ff.pi0A)
                (hA : A1 = A2) (hB : B1 = B2)
                (f1 : (A1.obj q).Carrier → (B2.obj 0 q).Carrier)
                (f2 : (A2.obj q).Carrier → (B1.obj 0 q).Carrier)
                (a0 : (A1.obj q).Carrier),
                f2 (hA ▸ a0) = (hB.symm ▸ f1 (hA.symm ▸ (hA ▸ a0))) →
                (hB.symm ▸ f1 a0 : (B1.obj 0 q).Carrier) = f2 (hA ▸ a0) := by
              intro _ _ _ _ hA hB _ _ _ hxy; cases hA; cases hB; exact hxy.symm
            exact htr _ _ _ _ (D.flatPiece_aug i) (D.filt_top i)
              ((D.flatPiece i).eta.f q).toFun ((D.filt_aug i i (Nat.le_refl i)).f q).toFun a h)
          (hflat k)
      | succ d ih =>
        intro hd k
        have hlt : i - (d + 1) < i := by omega
        have hsucc : (i - (d + 1)) + 1 = i - d := by omega
        have hprev : ∀ k' : Int, AugTotQuasiIsoAt ⟨D.wedgeA i, D.filt i ((i - (d + 1)) + 1),
            D.filt_aug i ((i - (d + 1)) + 1) hlt, hfilt_dh ((i - (d + 1)) + 1) hlt⟩ k' := by
          intro k'
          exact augTotQuasiIsoAt_of_eq rfl (congrArg (D.filt i) hsucc.symm)
            (fun q a => by
              have htr : ∀ (s1 s2 : Nat) (hs1 : s1 ≤ i) (hs2 : s2 ≤ i) (hs : s1 = s2),
                  ((congrArg (D.filt i) hs) ▸ ((D.filt_aug i s1 hs1).f q).toFun a : ((D.filt i s2).obj 0 q).Carrier) =
                    ((D.filt_aug i s2 hs2).f q).toFun a := by
                intro s1 s2 hs1 hs2 hs; cases hs; rfl
              exact htr (i - d) ((i - (d + 1)) + 1) (Nat.sub_le i d) hlt hsucc.symm)
            (ih (by omega) k')
        exact ses_transfer_augTotQuasiIso (D.wedgeA i) (D.filt i ((i - (d + 1)) + 1))
          (D.filt i (i - (d + 1))) (D.relPiece (i - (d + 1)) (i - (i - (d + 1))))
          (D.filt_ses i (i - (d + 1)) hlt)
          (D.filt_aug i ((i - (d + 1)) + 1) hlt) (hfilt_dh ((i - (d + 1)) + 1) hlt)
          (D.filt_aug i (i - (d + 1)) (Nat.le_of_lt hlt)) (hfilt_dh (i - (d + 1)) (Nat.le_of_lt hlt))
          (D.filt_aug_compat i (i - (d + 1)) hlt)
          (fun k' => hrel (i - (d + 1)) (i - (i - (d + 1))) (by omega) k')
          hprev k
    intro k
    have h0 := hdesc i (Nat.le_refl i) k
    have h0' : AugTotQuasiIsoAt ⟨D.wedgeA i, D.filt i 0, D.filt_aug i 0 (Nat.zero_le i),
        hfilt_dh 0 (Nat.zero_le i)⟩ k :=
      augTotQuasiIsoAt_of_eq rfl (congrArg (D.filt i) (Nat.sub_self i))
        (fun q a => by
          have htr : ∀ (s1 s2 : Nat) (hs1 : s1 ≤ i) (hs2 : s2 ≤ i) (hs : s1 = s2),
              ((congrArg (D.filt i) hs) ▸ ((D.filt_aug i s1 hs1).f q).toFun a : ((D.filt i s2).obj 0 q).Carrier) =
                ((D.filt_aug i s2 hs2).f q).toFun a := by
            intro s1 s2 hs1 hs2 hs; cases hs; rfl
          exact htr (i - i) 0 (Nat.sub_le i i) (Nat.zero_le i) (Nat.sub_self i))
        h0
    exact augTotQuasiIsoAt_of_eq (D.augWedge_aug i).symm ((D.filt_zero i).trans (D.augWedge_bi i).symm)
      (fun q a => by
        have h := D.filt_aug_zero i q a
        have htr : ∀ (A1 A2 : ChainComplex ff.pi0A) (B1 B2 B3 : Bicomplex ff.pi0A)
            (hA : A1 = A2) (hB1 : B1 = B2) (hB2 : B3 = B2)
            (f1 : (A2.obj q).Carrier → (B1.obj 0 q).Carrier)
            (f2 : (A1.obj q).Carrier → (B3.obj 0 q).Carrier)
            (a0 : (A2.obj q).Carrier),
            f1 a0 = (hB1.symm ▸ (hB2 ▸ f2 (hA.symm ▸ a0))) →
            ((hB1.trans hB2.symm) ▸ f1 a0 : (B3.obj 0 q).Carrier) = f2 (hA.symm ▸ a0) := by
          intro _ _ _ _ _ hA hB1 hB2 _ _ _ hxy; cases hA; cases hB1; cases hB2; exact hxy
        exact htr _ _ _ _ _ (D.augWedge_aug i) (D.filt_zero i) (D.augWedge_bi i)
          ((D.filt_aug i 0 (Nat.zero_le i)).f q).toFun ((D.augWedge i).eta.f q).toFun a h)
      h0'
  exact ⟨hrel, hwedge 1, hwedge⟩

/-! ### Section 5: Non-Vacuity Witness (`ℤ → ℤ × ℤ`) (Part 5) -/

private def diagEval {M : ModData intRing} :
    TensorExpr M.Carrier (prodRing intRing intRing).Carrier → M.Carrier × M.Carrier
  | .zero => (M.zero, M.zero)
  | .pure m s => (M.smul s.1 m, M.smul s.2 m)
  | .add a b => (M.add (diagEval a).1 (diagEval b).1, M.add (diagEval a).2 (diagEval b).2)
  | .neg a => (M.neg (diagEval a).1, M.neg (diagEval a).2)

private def diagToProd (M : ModData intRing) :
    (baseChange (diagRingHom intRing) M).Carrier → M.Carrier × M.Carrier :=
  Quot.lift diagEval (fun _ _ h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_cong _ _ ih1 ih2 =>
      dsimp only [diagEval]; rw [ih1, ih2]
    | neg_cong _ ih =>
      dsimp only [diagEval]; rw [ih]
    | add_assoc _ _ _ =>
      dsimp only [diagEval]; exact Prod.ext (M.add_assoc _ _ _) (M.add_assoc _ _ _)
    | zero_add _ =>
      dsimp only [diagEval]; exact Prod.ext (M.zero_add _) (M.zero_add _)
    | add_zero _ =>
      dsimp only [diagEval]; exact Prod.ext (M.add_zero _) (M.add_zero _)
    | add_comm _ _ =>
      dsimp only [diagEval]; exact Prod.ext (M.add_comm _ _) (M.add_comm _ _)
    | add_neg _ =>
      dsimp only [diagEval]; exact Prod.ext (M.add_neg _) (M.add_neg _)
    | pure_add_left m1 m2 s =>
      dsimp only [diagEval]; exact Prod.ext (M.smul_add s.1 m1 m2) (M.smul_add s.2 m1 m2)
    | pure_add_right m s1 s2 =>
      dsimp only [diagEval]; exact Prod.ext (M.add_smul s1.1 s2.1 m) (M.add_smul s1.2 s2.2 m)
    | pure_smul_bal r m s =>
      rcases s with ⟨s1, s2⟩
      dsimp only [diagEval, diagRingHom, prodRing]
      exact Prod.ext (by dsimp only; rw [← M.mul_smul, intRing.mul_comm s1 r]) (by dsimp only; rw [← M.mul_smul, intRing.mul_comm s2 r]))

private def prodToDiag (M : ModData intRing) (p : M.Carrier × M.Carrier) :
    (baseChange (diagRingHom intRing) M).Carrier :=
  (baseChange (diagRingHom intRing) M).add
    (Quot.mk _ (.pure p.1 (intRing.one, intRing.zero)))
    (Quot.mk _ (.pure p.2 (intRing.zero, intRing.one)))

private lemma smul_zero_mod {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  have h : M.add (M.smul R.zero x) (M.smul R.zero x) = M.add (M.smul R.zero x) M.zero := by
    rw [← M.add_smul, R.zero_add, M.add_zero]
  exact mod_add_left_cancel M h

private lemma diagToProd_prodToDiag (M : ModData intRing) (p : M.Carrier × M.Carrier) :
    diagToProd M (prodToDiag M p) = p := by
  dsimp only [prodToDiag, diagToProd, diagEval]
  apply Prod.ext
  · change M.add (M.smul intRing.one p.1) (M.smul intRing.zero p.2) = p.1
    rw [M.one_smul, smul_zero_mod, M.add_zero]
  · change M.add (M.smul intRing.zero p.1) (M.smul intRing.one p.2) = p.2
    rw [smul_zero_mod, M.one_smul, M.zero_add]

private lemma prodToDiag_diagToProd (M : ModData intRing) (q : (baseChange (diagRingHom intRing) M).Carrier) :
    prodToDiag M (diagToProd M q) = q := by
  let B := baseChange (diagRingHom intRing) M
  have hpure0 : ∀ s, Quot.mk (TensorRel (diagRingHom intRing) M) (.pure M.zero s) = B.zero := by
    intro s
    have h : B.add (Quot.mk _ (.pure M.zero s)) (Quot.mk _ (.pure M.zero s)) =
        B.add (Quot.mk _ (.pure M.zero s)) B.zero := by
      have hadd : TensorRel (diagRingHom intRing) M (.pure (M.add M.zero M.zero) s)
          (.add (.pure M.zero s) (.pure M.zero s)) := .pure_add_left M.zero M.zero s
      rw [M.zero_add] at hadd
      exact (Quot.sound hadd).symm.trans (B.add_zero _).symm
    exact mod_add_left_cancel B h
  induction q using Quot.ind with | _ x =>
  induction x with
  | zero =>
    dsimp only [diagToProd, diagEval, prodToDiag]
    erw [hpure0, hpure0, B.zero_add]
    rfl
  | pure m s =>
    rcases s with ⟨s1, s2⟩
    dsimp only [diagToProd, diagEval, prodToDiag]
    have h1 : Quot.mk (TensorRel (diagRingHom intRing) M) (.pure (M.smul s1 m) (intRing.one, intRing.zero)) =
        Quot.mk _ (.pure m (s1, intRing.zero)) := by
      have hb := Quot.sound (TensorRel.pure_smul_bal (f := diagRingHom intRing) (M := M) s1 m (intRing.one, intRing.zero))
      have hmul1 : intRing.mul s1 intRing.one = s1 := Int.mul_one s1
      have hmul0 : intRing.mul s1 intRing.zero = intRing.zero := Int.mul_zero s1
      have hpair : (prodRing intRing intRing).mul ((diagRingHom intRing).toFun s1) (intRing.one, intRing.zero) =
          (s1, intRing.zero) := Prod.ext hmul1 hmul0
      rw [hpair] at hb
      exact hb
    have h2 : Quot.mk (TensorRel (diagRingHom intRing) M) (.pure (M.smul s2 m) (intRing.zero, intRing.one)) =
        Quot.mk _ (.pure m (intRing.zero, s2)) := by
      have hb := Quot.sound (TensorRel.pure_smul_bal (f := diagRingHom intRing) (M := M) s2 m (intRing.zero, intRing.one))
      have hmul0 : intRing.mul s2 intRing.zero = intRing.zero := Int.mul_zero s2
      have hmul1 : intRing.mul s2 intRing.one = s2 := Int.mul_one s2
      have hpair : (prodRing intRing intRing).mul ((diagRingHom intRing).toFun s2) (intRing.zero, intRing.one) =
          (intRing.zero, s2) := Prod.ext hmul0 hmul1
      rw [hpair] at hb
      exact hb
    erw [h1, h2]
    have hs : ((s1, s2) : (prodRing intRing intRing).Carrier) =
        (prodRing intRing intRing).add (s1, intRing.zero) (intRing.zero, s2) :=
      Prod.ext (Int.add_zero s1).symm (Int.zero_add s2).symm
    have hsp : Quot.mk (TensorRel (diagRingHom intRing) M) (.pure m (s1, s2)) =
        Quot.mk _ (.pure m ((prodRing intRing intRing).add (s1, intRing.zero) (intRing.zero, s2))) := by
      rw [← hs]
    exact (Quot.sound (TensorRel.pure_add_right (f := diagRingHom intRing) (M := M) m (s1, intRing.zero) (intRing.zero, s2))).symm.trans hsp.symm
  | add u v ihu ihv =>
    dsimp only [diagToProd, diagEval, prodToDiag] at ihu ihv ⊢
    let e1 : (prodRing intRing intRing).Carrier := (intRing.one, intRing.zero)
    let e2 : (prodRing intRing intRing).Carrier := (intRing.zero, intRing.one)
    erw [Quot.sound (TensorRel.pure_add_left (f := diagRingHom intRing) (M := M) (diagEval u).1 (diagEval v).1 e1),
      Quot.sound (TensorRel.pure_add_left (f := diagRingHom intRing) (M := M) (diagEval u).2 (diagEval v).2 e2)]
    let a1 : B.Carrier := Quot.mk _ (.pure (diagEval u).1 e1)
    let a2 : B.Carrier := Quot.mk _ (.pure (diagEval v).1 e1)
    let b1 : B.Carrier := Quot.mk _ (.pure (diagEval u).2 e2)
    let b2 : B.Carrier := Quot.mk _ (.pure (diagEval v).2 e2)
    have h4 : B.add (B.add a1 a2) (B.add b1 b2) = B.add (B.add a1 b1) (B.add a2 b2) := by
      rw [B.add_assoc, ← B.add_assoc a2, B.add_comm a2 b1, B.add_assoc, ← B.add_assoc]
    exact h4.trans (by erw [ihu, ihv]; rfl)
  | neg u ihu =>
    dsimp only [diagToProd, diagEval, prodToDiag] at ihu ⊢
    have hpure_neg : ∀ (m : M.Carrier) s,
        Quot.mk (TensorRel (diagRingHom intRing) M) (.pure (M.neg m) s) =
        B.neg (Quot.mk (TensorRel (diagRingHom intRing) M) (.pure m s)) := by
      intro m s
      have h : B.add (Quot.mk _ (.pure m s)) (Quot.mk _ (.pure (M.neg m) s)) =
          B.add (Quot.mk _ (.pure m s)) (B.neg (Quot.mk _ (.pure m s))) := by
        have hadd := Quot.sound (TensorRel.pure_add_left (f := diagRingHom intRing) (M := M) m (M.neg m) s)
        rw [M.add_neg] at hadd
        exact hadd.symm.trans ((hpure0 s).trans (B.add_neg _).symm)
      exact mod_add_left_cancel B h
    erw [hpure_neg, hpure_neg, ← mod_neg_add_distrib, ihu]; rfl

private lemma diagToProd_map {M N : ModData intRing} (g : LinMap M N)
    (q : (baseChange (diagRingHom intRing) M).Carrier) :
    diagToProd N ((baseChangeMap (diagRingHom intRing) g).toFun q) =
      (g.toFun (diagToProd M q).1, g.toFun (diagToProd M q).2) := by
  induction q using Quot.ind with | _ x =>
  induction x with
  | zero =>
    dsimp only [baseChangeMap, tensorExprMap, diagToProd, diagEval]
    exact Prod.ext (linMap_map_zero g).symm (linMap_map_zero g).symm
  | pure m s =>
    dsimp only [baseChangeMap, tensorExprMap, diagToProd, diagEval]
    exact Prod.ext (g.map_smul s.1 m).symm (g.map_smul s.2 m).symm
  | add u v ihu ihv =>
    dsimp only [baseChangeMap, tensorExprMap, diagToProd, diagEval] at ihu ihv ⊢
    have h1 := congrArg Prod.fst ihu; have h2 := congrArg Prod.fst ihv
    have h3 := congrArg Prod.snd ihu; have h4 := congrArg Prod.snd ihv
    exact Prod.ext (by rw [h1, h2, ← g.map_add]) (by rw [h3, h4, ← g.map_add])
  | neg u ihu =>
    dsimp only [baseChangeMap, tensorExprMap, diagToProd, diagEval] at ihu ⊢
    have h1 := congrArg Prod.fst ihu; have h2 := congrArg Prod.snd ihu
    exact Prod.ext (by rw [h1, ← linMap_map_neg]) (by rw [h2, ← linMap_map_neg])

private lemma diagInt_isFaithfullyFlat : IsFaithfullyFlat (diagRingHom intRing) where
  flat := fun {M N P} α β hex => by
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · rw [← prodToDiag_diagToProd P ((baseChangeMap (diagRingHom intRing) β).toFun ((baseChangeMap (diagRingHom intRing) α).toFun x)),
        diagToProd_map β, diagToProd_map α, hex.1, hex.1]
      exact prodToDiag_diagToProd P (baseChange (diagRingHom intRing) P).zero
    · have hy' := congrArg (diagToProd P) hy
      rw [diagToProd_map β] at hy'
      obtain ⟨x1, hx1⟩ := hex.2 (diagToProd N y).1 (congrArg Prod.fst hy')
      obtain ⟨x2, hx2⟩ := hex.2 (diagToProd N y).2 (congrArg Prod.snd hy')
      refine ⟨prodToDiag M (x1, x2), ?_⟩
      rw [← prodToDiag_diagToProd N ((baseChangeMap (diagRingHom intRing) α).toFun _),
        diagToProd_map α, diagToProd_prodToDiag, hx1, hx2, prodToDiag_diagToProd]
  faithful := fun {M N P} α β hcomp hex => by
    refine ⟨hcomp, fun y hy => ?_⟩
    have hy' : (baseChangeMap (diagRingHom intRing) β).toFun (prodToDiag N (y, N.zero)) =
        (baseChange (diagRingHom intRing) P).zero := by
      rw [← prodToDiag_diagToProd P ((baseChangeMap (diagRingHom intRing) β).toFun (prodToDiag N (y, N.zero))),
        diagToProd_map β, diagToProd_prodToDiag, hy, linMap_map_zero]
      exact prodToDiag_diagToProd P (baseChange (diagRingHom intRing) P).zero
    obtain ⟨x, hx⟩ := hex.2 (prodToDiag N (y, N.zero)) hy'
    have hx' := congrArg (fun z => (diagToProd N z).1) hx
    rw [diagToProd_map α, diagToProd_prodToDiag] at hx'
    exact ⟨(diagToProd M x).1, hx'⟩

private def zeroChainComplex (R : CommRingData) : ChainComplex R where
  obj := fun _ => zeroMod R
  d := fun _ => zeroLinMap (zeroMod R) (zeroMod R)
  d_comp := fun _ _ => rfl

private def zeroBicomplex (R : CommRingData) : Bicomplex R where
  obj := fun _ _ => zeroMod R
  dv := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
  dh := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
  dv_comp := fun _ _ _ => rfl
  dh_comp := fun _ _ _ => rfl
  comm := fun _ _ _ => rfl

private def zeroAugBicomplex (R : CommRingData) : AugBicomplex R where
  aug := zeroChainComplex R
  bi := zeroBicomplex R
  eta := { f := fun _ => zeroLinMap (zeroMod R) (zeroMod R), comm := fun _ _ => rfl }
  eta_dh := fun _ _ => rfl

private def zeroAugCosimp (R : CommRingData) : AugCosimpMod R where
  augObj := zeroMod R
  cosimp := {
    obj := fun _ => zeroMod R
    coface := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
    codeg := fun _ _ => zeroLinMap (zeroMod R) (zeroMod R)
    coface_coface := fun _ _ _ _ _ => rfl
  }
  aug := zeroLinMap (zeroMod R) (zeroMod R)
  aug_eq := fun _ => rfl

private lemma baseChange_zeroMod_eq_zero {R S : CommRingData} (f : RingHomData R S)
    (q : (baseChange f (zeroMod R)).Carrier) : q = (baseChange f (zeroMod R)).zero := by
  let B := baseChange f (zeroMod R)
  have hpure0 : ∀ s, Quot.mk (TensorRel f (zeroMod R)) (.pure PUnit.unit s) = B.zero := by
    intro s
    have h : B.add (Quot.mk _ (.pure PUnit.unit s)) (Quot.mk _ (.pure PUnit.unit s)) =
        B.add (Quot.mk _ (.pure PUnit.unit s)) B.zero := by
      have hadd : TensorRel f (zeroMod R) (.pure PUnit.unit s)
          (.add (.pure PUnit.unit s) (.pure PUnit.unit s)) :=
        TensorRel.pure_add_left (f := f) (M := zeroMod R) PUnit.unit PUnit.unit s
      have hq : B.add (Quot.mk (TensorRel f (zeroMod R)) (.pure PUnit.unit s))
          (Quot.mk (TensorRel f (zeroMod R)) (.pure PUnit.unit s)) =
          Quot.mk (TensorRel f (zeroMod R)) (.pure PUnit.unit s) := (Quot.sound hadd).symm
      exact hq.trans (B.add_zero _).symm
    exact mod_add_left_cancel B h
  induction q using Quot.ind with | _ x =>
  induction x with
  | zero => rfl
  | pure _ s => exact hpure0 s
  | add u v ihu ihv =>
    change B.add (Quot.mk _ u) (Quot.mk _ v) = B.zero
    rw [ihu, ihv, B.zero_add]
  | neg u ihu =>
    change B.neg (Quot.mk _ u) = B.zero
    rw [ihu, mod_neg_zero]

private def zeroSplitBaseChange {R S : CommRingData} (f : RingHomData R S) :
    SplitAugCosimpMod (baseChangeAugCosimp f (zeroAugCosimp R)) where
  sNeg := zeroLinMap _ _
  sExtra := fun _ => zeroLinMap _ _
  sNeg_aug := fun x => (baseChange_zeroMod_eq_zero f x).symm
  sExtra_zero_coface0 := fun _ => rfl
  sExtra_coface0 := fun _ x => (baseChange_zeroMod_eq_zero f x).symm
  sExtra_coface_succ := fun _ _ _ => (baseChange_zeroMod_eq_zero f _).symm
  sExtra_zero_coface1 := fun x => (baseChange_zeroMod_eq_zero f x).symm

private lemma part5 :
    ∃ (ff : FaithfullyFlatSCR (constSimpRing intRing) (constSimpRing intRing)
          (constSimpRing (prodRing intRing intRing))),
      (∀ n, ff.mapAB.level n = diagRingHom intRing) ∧
      ff.pi0A = intRing ∧ ff.pi0B = prodRing intRing intRing ∧
      Nonempty (CotangentDescentData ff) := by
  let ff : FaithfullyFlatSCR (constSimpRing intRing) (constSimpRing intRing)
      (constSimpRing (prodRing intRing intRing)) := {
    fromR_A := { level := fun _ => ringHomId intRing, comm_face := fun _ _ _ => rfl, comm_deg := fun _ _ _ => rfl }
    fromR_B := { level := fun _ => diagRingHom intRing, comm_face := fun _ _ _ => rfl, comm_deg := fun _ _ _ => rfl }
    mapAB := { level := fun _ => diagRingHom intRing, comm_face := fun _ _ _ => rfl, comm_deg := fun _ _ _ => rfl }
    compat := fun _ _ => rfl
    pi0A := intRing
    pi0B := prodRing intRing intRing
    pi0Map := diagRingHom intRing
    pi0Map_ff := diagInt_isFaithfullyFlat
  }
  refine ⟨ff, fun _ => rfl, rfl, rfl, ⟨{
    wedgeA := fun _ => zeroChainComplex intRing
    wedgeB := fun _ => zeroBicomplex intRing
    augWedge := fun _ => zeroAugBicomplex intRing
    augWedge_aug := fun _ => rfl
    augWedge_bi := fun _ => rfl
    flatPiece := fun _ => zeroAugBicomplex intRing
    flatPiece_aug := fun _ => rfl
    relPiece := fun _ _ => zeroBicomplex intRing
    filt := fun _ _ => zeroBicomplex intRing
    filt_zero := fun _ => rfl
    filt_top := fun _ => rfl
    filt_ses := fun _ _ _ => {
      ι := fun _ _ => zeroLinMap (zeroMod intRing) (zeroMod intRing)
      π := fun _ _ => zeroLinMap (zeroMod intRing) (zeroMod intRing)
      ι_dv := fun _ _ _ => rfl
      ι_dh := fun _ _ _ => rfl
      π_dv := fun _ _ _ => rfl
      π_dh := fun _ _ _ => rfl
      ι_inj := fun _ _ _ _ _ => rfl
      exact := fun _ _ => ⟨fun _ => rfl, fun _ _ => ⟨PUnit.unit, rfl⟩⟩
      π_surj := fun _ _ _ => ⟨PUnit.unit, rfl⟩
    }
    filt_aug := fun _ _ _ => { f := fun _ => zeroLinMap (zeroMod intRing) (zeroMod intRing), comm := fun _ _ => rfl }
    filt_aug_zero := fun _ _ _ => rfl
    filt_aug_top := fun _ _ _ => rfl
    filt_aug_compat := fun _ _ _ _ _ => rfl
    flatH := fun _ _ => zeroAugCosimp intRing
    flatH_split := fun _ _ => ⟨zeroSplitBaseChange (diagRingHom intRing)⟩
    flatH_exact_imp := fun _ _ _ =>
      ⟨fun _ _ _ => ⟨PUnit.unit, rfl⟩, fun _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩,
       fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩
    relH := fun _ _ _ => zeroAugCosimp intRing
    relH_aug_zero := fun _ _ _ => rfl
    relH_split := fun _ _ _ _ => ⟨zeroSplitBaseChange (diagRingHom intRing)⟩
    relH_exact_imp := fun _ _ _ _ _ =>
      ⟨fun _ _ _ => ⟨PUnit.unit, rfl⟩, fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩
  }⟩⟩

end OMA.S_mo_327189

theorem OMA.solution : type_of% @OMA.S_mo_327189.main :=
  ⟨OMA.S_mo_327189.part1,
   OMA.S_mo_327189.part2,
   OMA.S_mo_327189.part3a,
   OMA.S_mo_327189.part3b,
   OMA.S_mo_327189.part4,
   OMA.S_mo_327189.part5⟩
