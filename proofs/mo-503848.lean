import OMAStatements.S_mo_503848
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_503848

namespace OMA.X503848
theorem mzero_add {k : CommRingData} (M : ModData k) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem mzero_eq {k : CommRingData} (M : ModData k) (x : M.Carrier) (h : M.add x x = x) :
    x = M.zero := by
  have h1 := congrArg (fun t => M.add t (M.neg x)) h
  rw [M.add_assoc, M.add_neg, mzero_add] at h1
  exact h1

theorem msmul_zero {k : CommRingData} (M : ModData k) (r : k.Carrier) : M.smul r M.zero = M.zero :=
  mzero_eq M _ (by rw [← M.smul_add, M.zero_add])

theorem seq_zero_r {k : CommRingData} (A : LinearCat k) {x y z : A.Obj} (f : (A.hom x y).Carrier) :
    A.seq f (A.hom y z).zero = (A.hom x z).zero :=
  mzero_eq _ _ (by rw [← A.seq_add_right, (A.hom _ _).zero_add])

theorem seq_zero_l {k : CommRingData} (A : LinearCat k) {x y z : A.Obj} (g : (A.hom y z).Carrier) :
    A.seq (A.hom x y).zero g = (A.hom x z).zero :=
  mzero_eq _ _ (by rw [← A.seq_add_left, (A.hom _ _).zero_add])

theorem actR_zero_r {k : CommRingData} {A B : LinearCat k} (φ : Bimodule A B) {a b₁ b₂}
    (m : (φ.hom a b₁).Carrier) : φ.actR m (B.hom b₁ b₂).zero = (φ.hom a b₂).zero :=
  mzero_eq _ _ (by rw [← φ.actR_add_right, (B.hom _ _).zero_add])

theorem actL_zero_l {k : CommRingData} {A B : LinearCat k} (φ : Bimodule A B) {a₁ a₂ b}
    (m : (φ.hom a₂ b).Carrier) : φ.actL (A.hom a₁ a₂).zero m = (φ.hom a₁ b).zero :=
  mzero_eq _ _ (by rw [← φ.actL_add_left, (A.hom _ _).zero_add])

def zeroMapTo {k : CommRingData} (M N : ModData k) : LinMap M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add _).symm
  map_smul r _ := (msmul_zero N r).symm

def idMap {k : CommRingData} (M : ModData k) : LinMap M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def iotaMap {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    (x y : Sum A.Obj B.Obj) →
      LinMap ((extPhi A B φ).hom x y) ((diagBimodule (gluedCat A B φ)).hom x y)
  | Sum.inl _, Sum.inr _ => idMap _
  | Sum.inl _, Sum.inl _ => zeroMapTo _ _
  | Sum.inr _, Sum.inl _ => zeroMapTo _ _
  | Sum.inr _, Sum.inr _ => zeroMapTo _ _

def iotaHom {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    BimoduleHom (extPhi A B φ) (diagBimodule (gluedCat A B φ)) where
  toMap := iotaMap A B φ
  map_actL {x₁ x₂ y} f m := by
    cases x₁ <;> cases x₂ <;> cases y
    · exact (seq_zero_r A f).symm
    · rfl
    · rfl
    · exact (actR_zero_r φ f).symm
    · rfl
    · rfl
    · rfl
    · exact (seq_zero_r B f).symm
  map_actR {x y₁ y₂} m g := by
    cases x <;> cases y₁ <;> cases y₂
    · exact (seq_zero_l A g).symm
    · exact (actL_zero_l φ g).symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (seq_zero_l B g).symm


def piMap {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    (x y : Sum A.Obj B.Obj) →
      LinMap ((diagBimodule (gluedCat A B φ)).hom x y)
        ((prodBimodule (extDiagA A B φ) (extDiagB A B φ)).hom x y)
  | Sum.inl _, Sum.inl _ => ⟨fun v => (v, ()), fun _ _ => rfl, fun _ _ => rfl⟩
  | Sum.inr _, Sum.inr _ => ⟨fun v => ((), v), fun _ _ => rfl, fun _ _ => rfl⟩
  | Sum.inl _, Sum.inr _ => ⟨fun _ => ((), ()), fun _ _ => rfl, fun _ _ => rfl⟩
  | Sum.inr _, Sum.inl _ => ⟨fun _ => ((), ()), fun _ _ => rfl, fun _ _ => rfl⟩

def piHom {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    BimoduleHom (diagBimodule (gluedCat A B φ)) (prodBimodule (extDiagA A B φ) (extDiagB A B φ)) where
  toMap := piMap A B φ
  map_actL {x₁ x₂ y} f m := by
    cases x₁ <;> cases x₂ <;> cases y <;> rfl
  map_actR {x y₁ y₂} m g := by
    cases x <;> cases y₁ <;> cases y₂ <;> rfl

theorem part1 {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) :
    ∀ x y,
      (∀ u₁ u₂, ((iotaHom A B φ).toMap x y).toFun u₁ = ((iotaHom A B φ).toMap x y).toFun u₂ →
        u₁ = u₂) ∧
      (∀ w, ∃ v, ((piHom A B φ).toMap x y).toFun v = w) ∧
      IsExactAt ((iotaHom A B φ).toMap x y) ((piHom A B φ).toMap x y) := by
  intro x y
  cases x <;> cases y
  · refine ⟨fun _ _ _ => rfl, fun w => ⟨w.1, rfl⟩, fun _ => rfl, ?_⟩
    intro v hv
    exact ⟨(), (congrArg Prod.fst hv).symm⟩
  · refine ⟨fun _ _ h => h, fun w => ⟨(φ.hom _ _).zero, rfl⟩, fun _ => rfl, ?_⟩
    intro v _
    exact ⟨v, rfl⟩
  · exact ⟨fun _ _ _ => rfl, fun w => ⟨(), rfl⟩, fun _ => rfl, fun v _ => ⟨(), rfl⟩⟩
  · refine ⟨fun _ _ _ => rfl, fun w => ⟨w.2, rfl⟩, fun _ => rfl, ?_⟩
    intro v hv
    exact ⟨(), (congrArg Prod.snd hv).symm⟩


theorem msmul_zero_left {k : CommRingData} (M : ModData k) (v : M.Carrier) :
    M.smul k.zero v = M.zero :=
  mzero_eq M _ (by rw [← M.add_smul, k.zero_add])

theorem updateSlot_self {k : CommRingData} {C : LinearCat k} {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n) :
    updateSlot f j (f j) = f := by
  funext i
  unfold updateSlot
  split
  · rename_i h; subst h; rfl
  · rfl

theorem glued_unit {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)
    (s t : Sum A.Obj B.Obj) (hs : s.isRight = true) (ht : t.isLeft = true)
    (v : ((gluedCat A B φ).hom s t).Carrier) :
    ((gluedCat A B φ).hom s t).smul k.zero v = v := by
  cases s <;> cases t <;> simp at hs ht; rfl

theorem extPhi_unit {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)
    (s t : Sum A.Obj B.Obj) (h : ¬ (s.isLeft = true ∧ t.isRight = true))
    (v : ((extPhi A B φ).hom s t).Carrier) :
    ((extPhi A B φ).hom s t).smul k.zero v = v := by
  cases s <;> cases t <;> simp at h <;> rfl

theorem exists_switch {α β : Type} (n : Nat) (x : Fin (n + 1) → Sum α β)
    (h0 : (x 0).isRight = true) (hn : (x (Fin.last n)).isLeft = true) :
    ∃ i : Fin n, (x i.castSucc).isRight = true ∧ (x i.succ).isLeft = true := by
  by_contra hne
  push Not at hne
  have key : ∀ j (hj : j < n + 1), (x ⟨j, hj⟩).isRight = true := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hne ⟨j, by omega⟩ h1
      have e : (Fin.succ (⟨j, by omega⟩ : Fin n)) = ⟨j + 1, hj⟩ := rfl
      rw [e] at h2
      cases hx : x ⟨j + 1, hj⟩ <;> simp_all
  have := key n (by omega)
  have e : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [e] at this
  cases hx : x (Fin.last n) <;> simp_all

theorem chain_extPhi_zero {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B) (n : Nat)
    (c : (HHChain (gluedCat A B φ) (extPhi A B φ) n).Carrier) :
    c = (HHChain (gluedCat A B φ) (extPhi A B φ) n).zero := by
  revert c
  refine Quot.ind (β := fun c => c = (HHChain (gluedCat A B φ) (extPhi A B φ) n).zero) (fun e => ?_)
  let H := HHChain (gluedCat A B φ) (extPhi A B φ) n
  induction e with
  | zero => rfl
  | add a b iha ihb =>
    show H.add (Quot.mk _ a) (Quot.mk _ b) = H.zero
    rw [iha, ihb, H.zero_add]
  | neg a iha =>
    show H.neg (Quot.mk _ a) = H.zero
    rw [iha]
    have := H.add_neg H.zero
    rw [H.zero_add] at this
    exact this
  | smul r a iha =>
    show H.smul r (Quot.mk _ a) = H.zero
    rw [iha, msmul_zero]
  | gen x m f =>
    by_cases hm : (x (Fin.last n)).isLeft = true ∧ (x 0).isRight = true
    · obtain ⟨i, hi1, hi2⟩ := exists_switch n x hm.2 hm.1
      have hf : updateSlot f i (((gluedCat A B φ).hom _ _).smul k.zero (f i)) = f := by
        rw [glued_unit A B φ _ _ hi1 hi2, updateSlot_self]
      have := Quot.sound (ChainRel.gen_smul_f (C := gluedCat A B φ) (M := extPhi A B φ) x m f i k.zero (f i))
      rw [hf, updateSlot_self] at this
      rw [this]
      exact msmul_zero_left H (Quot.mk _ (ChainExpr.gen x m f))
    · have hm' : ((extPhi A B φ).hom _ _).smul k.zero m = m := extPhi_unit A B φ _ _ hm m
      have := Quot.sound (ChainRel.gen_smul_m (C := gluedCat A B φ) (M := extPhi A B φ) x k.zero m f)
      rw [hm'] at this
      rw [this]
      exact msmul_zero_left H (Quot.mk _ (ChainExpr.gen x m f))


theorem cochain0_extPhi_zero {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)
    (α : (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 0).Carrier) :
    α = (HHCochainMod (gluedCat A B φ) (extPhi A B φ) 0).zero := by
  obtain ⟨v, h1, h2⟩ := α
  have hv : v = fun (x : Fin 1 → Sum A.Obj B.Obj) _ =>
      ((extPhi A B φ).hom (x 0) (x (Fin.last 0))).zero := by
    funext x f
    have e : Fin.last 0 = 0 := rfl
    revert f
    show ∀ f, v x f = ((extPhi A B φ).hom (x 0) (x (Fin.last 0))).zero
    intro f
    generalize v x f = w
    revert w
    rw [e]
    cases x 0 <;> intro w <;> rfl
  subst hv
  rfl


-- Group structure

def grp {k : CommRingData} (M : ModData k) : AddCommGroup M.Carrier :=
  letI i1 : Zero M.Carrier := ⟨M.zero⟩
  letI i2 : Add M.Carrier := ⟨M.add⟩
  letI i3 : Neg M.Carrier := ⟨M.neg⟩
  { add := M.add
    zero := M.zero
    neg := M.neg
    sub := fun a b => M.add a (M.neg b)
    add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := mzero_add M
    add_comm := M.add_comm
    neg_add_cancel := fun x => (M.add_comm _ _).trans (M.add_neg x)
    sub_eq_add_neg := fun _ _ => rfl
    nsmul := nsmulRec
    zsmul := zsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

theorem gadd {k : CommRingData} (M : ModData k) (a b : M.Carrier) :
    M.add a b = (letI := grp M; a + b) := rfl
theorem gneg {k : CommRingData} (M : ModData k) (a : M.Carrier) :
    M.neg a = (letI := grp M; -a) := rfl
theorem gzero {k : CommRingData} (M : ModData k) :
    M.zero = (letI := grp M; (0 : M.Carrier)) := rfl
theorem gsub {k : CommRingData} (M : ModData k) (a b : M.Carrier) :
    M.sub a b = (letI := grp M; a - b) := by
  rfl

theorem finSum_eq {k : CommRingData} (M : ModData k) (n : Nat) (f : Fin n → M.Carrier) :
    M.finSum n f = (letI := grp M; ∑ i, f i) := by
  letI := grp M
  induction n with
  | zero => rfl
  | succ n ih =>
    show M.add (M.finSum n (fun i => f i.castSucc)) (f (Fin.last n)) = _
    rw [ih, Fin.sum_univ_castSucc]; rfl

theorem signSmul_eq {k : CommRingData} (M : ModData k) (n : Nat) (x : M.Carrier) :
    M.signSmul n x = (letI := grp M; ((-1 : ℤ) ^ n) • x) := by
  letI := grp M
  unfold ModData.signSmul
  split
  · rename_i h
    rw [Even.neg_one_pow (Nat.even_iff.mpr h), one_zsmul]
  · rename_i h
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_one_zsmul]; rfl

def linG {k : CommRingData} {M N : ModData k} (f : LinMap M N) :
    (letI := grp M; letI := grp N; M.Carrier →+ N.Carrier) :=
  letI := grp M; letI := grp N
  { toFun := f.toFun
    map_zero' := mzero_eq N _ (by rw [← f.map_add]; exact congrArg f.toFun (M.zero_add M.zero))
    map_add' := f.map_add }

-- Arrow normal forms

abbrev HF {k : CommRingData} (C : LinearCat k) : C.Obj → C.Obj → Type := fun a b => (C.hom a b).Carrier
abbrev MF {k : CommRingData} {C : LinearCat k} (M : Bimodule C C) : C.Obj → C.Obj → Type :=
  fun a b => (M.hom a b).Carrier

abbrev Ar {α : Type} (F : α → α → Type) := Σ a b : α, F a b

def ar {α : Type} (F : α → α → Type) {a b : α} (v : F a b) : Ar F := ⟨a, b, v⟩

theorem ar_castBi {α : Type} (F : α → α → Type) {x₁ x₂ y₁ y₂ : α} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (v : F x₁ y₁) : ar F (castBi F hx hy v) = ar F v := by
  subst hx; subst hy; rfl

theorem ar_inj {α : Type} {F : α → α → Type} {a b : α} {u v : F a b} (h : ar F u = ar F v) : u = v := by
  simp only [ar, Sigma.mk.injEq, heq_eq_eq, true_and] at h; exact h

noncomputable def seqA {k : CommRingData} (C : LinearCat k) (p q : Ar (HF C)) : Ar (HF C) := by
  classical
  exact if h : p.2.1 = q.1 then ⟨p.1, q.2.1, C.seq p.2.2 (castBi (HF C) h.symm rfl q.2.2)⟩ else p

noncomputable def actRA {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)
    (p : Ar (MF M)) (q : Ar (HF C)) : Ar (MF M) := by
  classical
  exact if h : p.2.1 = q.1 then ⟨p.1, q.2.1, M.actR p.2.2 (castBi (HF C) h.symm rfl q.2.2)⟩ else p

noncomputable def actLA {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)
    (q : Ar (HF C)) (p : Ar (MF M)) : Ar (MF M) := by
  classical
  exact if h : q.2.1 = p.1 then ⟨q.1, p.2.1, M.actL q.2.2 (castBi (MF M) h.symm rfl p.2.2)⟩ else p

section ArLemmas
variable {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)

theorem ar_seq {a b c : C.Obj} (u : (C.hom a b).Carrier) (v : (C.hom b c).Carrier) :
    ar (HF C) (C.seq u v) = seqA C (ar (HF C) u) (ar (HF C) v) := by
  simp [seqA, ar]; rfl

theorem ar_actR {a b c : C.Obj} (u : (M.hom a b).Carrier) (v : (C.hom b c).Carrier) :
    ar (MF M) (M.actR u v) = actRA M (ar (MF M) u) (ar (HF C) v) := by
  simp [actRA, ar]; rfl

theorem ar_actL {a b c : C.Obj} (u : (C.hom a b).Carrier) (v : (M.hom b c).Carrier) :
    ar (MF M) (M.actL u v) = actLA M (ar (HF C) u) (ar (MF M) v) := by
  simp [actLA, ar]; rfl

theorem seqA_assoc {a b b' c c' d : C.Obj} (u : (C.hom a b).Carrier) (v : (C.hom b' c).Carrier)
    (w : (C.hom c' d).Carrier) (hb : b = b') (hc : c = c') :
    seqA C (seqA C (ar (HF C) u) (ar (HF C) v)) (ar (HF C) w) =
      seqA C (ar (HF C) u) (seqA C (ar (HF C) v) (ar (HF C) w)) := by
  subst hb; subst hc
  simp only [← ar_seq, C.seq_assoc]

theorem actRA_assoc {a b b' c c' d : C.Obj} (u : (M.hom a b).Carrier) (v : (C.hom b' c).Carrier)
    (w : (C.hom c' d).Carrier) (hb : b = b') (hc : c = c') :
    actRA M (actRA M (ar (MF M) u) (ar (HF C) v)) (ar (HF C) w) =
      actRA M (ar (MF M) u) (seqA C (ar (HF C) v) (ar (HF C) w)) := by
  subst hb; subst hc
  simp only [← ar_seq, ← ar_actR, M.actR_seq]

theorem actLA_assoc {a b b' c c' d : C.Obj} (u : (C.hom a b).Carrier) (v : (C.hom b' c).Carrier)
    (w : (M.hom c' d).Carrier) (hb : b = b') (hc : c = c') :
    actLA M (ar (HF C) u) (actLA M (ar (HF C) v) (ar (MF M) w)) =
      actLA M (seqA C (ar (HF C) u) (ar (HF C) v)) (ar (MF M) w) := by
  subst hb; subst hc
  simp only [← ar_seq, ← ar_actL, M.actL_seq]

theorem actLRA_assoc {a b b' c c' d : C.Obj} (u : (C.hom a b).Carrier) (v : (M.hom b' c).Carrier)
    (w : (C.hom c' d).Carrier) (hb : b = b') (hc : c = c') :
    actLA M (ar (HF C) u) (actRA M (ar (MF M) v) (ar (HF C) w)) =
      actRA M (actLA M (ar (HF C) u) (ar (MF M) v)) (ar (HF C) w) := by
  subst hb; subst hc
  simp only [← ar_actR, ← ar_actL, M.actL_actR]

theorem ar_fidx {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) {p q : Fin n} (h : p.val = q.val) :
    ar (HF C) (f p) = ar (HF C) (f q) := by
  obtain rfl : p = q := Fin.ext h
  rfl

theorem ar_updateSlot {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n)
    (v : (C.hom (x j.castSucc) (x j.succ)).Carrier) (i : Fin n) :
    ar (HF C) (updateSlot f j v i) = if i = j then ar (HF C) v else ar (HF C) (f i) := by
  unfold updateSlot
  split
  · rename_i h; subst h; simp
  · rename_i h; simp

end ArLemmas

-- Raw generators and faces

def innerY {α : Type} {n : Nat} (x : Fin (n + 2) → α) (j : Fin n) : Fin (n + 1) → α :=
  dropObj x j.succ.castSucc

def innerF {k : CommRingData} (C : LinearCat k) {n : Nat} (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n) :
    (i : Fin n) → (C.hom (innerY x j i.castSucc) (innerY x j i.succ)).Carrier := fun i =>
    if hlt : i.val < j.val then
      have h1 : x i.castSucc.castSucc = innerY x j i.castSucc := by
        change x i.castSucc.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]
      have h2 : x i.castSucc.succ = innerY x j i.succ := by
        change x i.castSucc.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]; rfl
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (f i.castSucc)
    else if heq : i.val = j.val then
      have h1 : x j.castSucc.castSucc = innerY x j i.castSucc := by
        change x j.castSucc.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_pos (by omega)]
        congr 1; exact Fin.ext heq.symm
      have h2 : x j.succ.succ = innerY x j i.succ := by
        change x j.succ.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]
        congr 1; exact Fin.ext (by simp [heq])
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (C.seq (f j.castSucc) (f j.succ))
    else
      have h1 : x i.succ.castSucc = innerY x j i.castSucc := by
        change x i.succ.castSucc = x (finSuccAbove j.succ.castSucc i.castSucc)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]; rfl
      have h2 : x i.succ.succ = innerY x j i.succ := by
        change x i.succ.succ = x (finSuccAbove j.succ.castSucc i.succ)
        simp only [finSuccAbove, Fin.val_castSucc, Fin.val_succ]
        rw [if_neg (by omega)]
      castBi (fun a b => (C.hom a b).Carrier) h1 h2 (f i.succ)

theorem innerY0 {α : Type} {n : Nat} (x : Fin (n + 2) → α) (j : Fin n) : x 0 = innerY x j 0 := by
  change x 0 = x (finSuccAbove j.succ.castSucc 0)
  simp [finSuccAbove]

theorem innerYlast {α : Type} {n : Nat} (x : Fin (n + 2) → α) (j : Fin n) :
    x (Fin.last (n + 1)) = innerY x j (Fin.last n) := by
  change x (Fin.last (n + 1)) = x (finSuccAbove j.succ.castSucc (Fin.last n))
  simp only [finSuccAbove, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
  rw [if_neg (by omega)]
  rfl

theorem ar_innerF {k : CommRingData} (C : LinearCat k) {n : Nat} (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n) (i : Fin n) :
    ar (HF C) (innerF C x f j i) =
      if i.val < j.val then ar (HF C) (f i.castSucc)
      else if i.val = j.val then seqA C (ar (HF C) (f j.castSucc)) (ar (HF C) (f j.succ))
      else ar (HF C) (f i.succ) := by
  unfold innerF
  split_ifs <;> simp only [ar_castBi, ar_seq]

abbrev G {k : CommRingData} (C : LinearCat k) (M : Bimodule C C) (n : Nat) : Type :=
  Σ x : Fin (n + 1) → C.Obj,
    (M.hom (x (Fin.last n)) (x 0)).Carrier × ((i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier)

section Faces
variable {k : CommRingData} {C : LinearCat k} {M : Bimodule C C}

def mkG {n : Nat} (g : G C M n) : (HHChain C M n).Carrier :=
  Quot.mk _ (ChainExpr.gen g.1 g.2.1 g.2.2)

theorem drop0 {α : Type} {n : Nat} (x : Fin (n + 2) → α) (i : Fin (n + 1)) :
    x i.succ = dropObj x 0 i := by
  simp [dropObj, finSuccAbove]

theorem dropL {α : Type} {n : Nat} (x : Fin (n + 2) → α) (i : Fin (n + 1)) :
    x i.castSucc = dropObj x (Fin.last (n + 1)) i := by
  simp only [dropObj, finSuccAbove, Fin.val_last]
  rw [if_pos i.isLt]

def face0G {n : Nat} (g : G C M (n + 1)) : G C M n :=
  ⟨dropObj g.1 0, (castBi (MF M) (drop0 g.1 (Fin.last n)) (drop0 g.1 0) (M.actR g.2.1 (g.2.2 0)),
    fun i => castBi (HF C) (drop0 g.1 i.castSucc) (drop0 g.1 i.succ) (g.2.2 i.succ))⟩

def faceLastG {n : Nat} (g : G C M (n + 1)) : G C M n :=
  ⟨dropObj g.1 (Fin.last (n + 1)),
    (castBi (MF M) (dropL g.1 (Fin.last n)) (dropL g.1 0) (M.actL (g.2.2 (Fin.last n)) g.2.1),
    fun i => castBi (HF C) (dropL g.1 i.castSucc) (dropL g.1 i.succ) (g.2.2 i.castSucc))⟩

def faceInG {n : Nat} (j : Fin n) (g : G C M (n + 1)) : G C M n :=
  ⟨innerY g.1 j, (castBi (MF M) (innerYlast g.1 j) (innerY0 g.1 j) g.2.1, innerF C g.1 g.2.2 j)⟩

def faceG {n : Nat} (i : Fin (n + 2)) (g : G C M (n + 1)) : G C M n :=
  if _h0 : i.val = 0 then face0G g
  else if _h : i.val = n + 1 then faceLastG g
  else faceInG ⟨i.val - 1, by have := i.isLt; omega⟩ g

theorem G_ext {n : Nat} {x x' : Fin (n + 1) → C.Obj}
    {m : (M.hom (x (Fin.last n)) (x 0)).Carrier} {m' : (M.hom (x' (Fin.last n)) (x' 0)).Carrier}
    {f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier}
    {f' : (i : Fin n) → (C.hom (x' i.castSucc) (x' i.succ)).Carrier}
    (hx : x = x') (hm : ar (MF M) m = ar (MF M) m') (hf : ∀ i, ar (HF C) (f i) = ar (HF C) (f' i)) :
    (⟨x, (m, f)⟩ : G C M n) = ⟨x', (m', f')⟩ := by
  subst hx
  obtain rfl : m = m' := ar_inj hm
  obtain rfl : f = f' := funext fun i => ar_inj (hf i)
  rfl

end Faces

section Simplicial
variable {k : CommRingData} {C : LinearCat k} {M : Bimodule C C}

set_option maxHeartbeats 1000000 in
theorem face_simplicial {n : Nat} (g : G C M (n + 2)) (a b : Fin (n + 2)) (hab : a.val ≤ b.val) :
    faceG a (faceG b.succ g) = faceG b (faceG a.castSucc g) := by
  obtain ⟨x, m, f⟩ := g
  have ha := a.isLt
  have hb := b.isLt
  simp only [faceG, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> (try (exfalso; omega)) <;> (try contradiction) <;>
  · simp only [face0G, faceLastG, faceInG]
    refine G_ext ?_ ?_ ?_
    · funext i
      simp only [innerY, dropObj]
      (try congr 1)
      (try (apply Fin.ext; simp only [finSuccAbove]
            split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_zero, Fin.val_last] at *) <;> omega))
    · repeat (first | erw [ar_castBi] | erw [ar_actR] | erw [ar_actL] | erw [ar_seq] | erw [ar_innerF])
      all_goals ((try split_ifs) <;> (try simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_zero, Fin.val_last] at *) <;> (try (exfalso; omega)))
      all_goals (repeat (first | erw [actRA_assoc] | erw [actLA_assoc] | erw [actLRA_assoc] | erw [seqA_assoc]))
      all_goals (repeat (first
        | (apply ar_fidx; (try simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_zero, Fin.val_last]); omega)
        | refine congrArg₂ (seqA C) ?_ ?_
        | refine congrArg₂ (actRA M) ?_ ?_
        | refine congrArg₂ (actLA M) ?_ ?_
        | rfl
        | (congr 1; ext; (try simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_zero, Fin.val_last]); omega)))
    · intro i
      repeat (first | erw [ar_castBi] | erw [ar_actR] | erw [ar_actL] | erw [ar_seq] | erw [ar_innerF])
      all_goals ((try split_ifs) <;> (try simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_zero, Fin.val_last] at *) <;> (try (exfalso; omega)))
      all_goals (repeat (first | erw [seqA_assoc]))
      all_goals (repeat (first
        | (apply ar_fidx; (try simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_zero, Fin.val_last]); omega)
        | refine congrArg₂ (seqA C) ?_ ?_
        | rfl
        | (congr 1; ext; (try simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_mk, Fin.val_zero, Fin.val_last]); omega)))

end Simplicial

-- Combinatorial cancellation

theorem double_sum_zero {V : Type} [AddCommGroup V] (N : ℕ) (F : Fin (N + 2) → Fin (N + 1) → V)
    (h : ∀ a b : Fin (N + 1), a.val ≤ b.val → F b.succ a = F a.castSucc b) :
    ∑ i : Fin (N + 2), ∑ j : Fin (N + 1), ((-1 : ℤ) ^ (i.val + j.val)) • F i j = 0 := by
  have hs : ∀ (i : Fin (N + 2)) (j : Fin (N + 1)), ((-1 : ℤ) ^ (i.val + j.val)) • F i j =
      (if i.val ≤ j.val then ((-1 : ℤ) ^ (i.val + j.val)) • F i j else 0) +
      (if j.val < i.val then ((-1 : ℤ) ^ (i.val + j.val)) • F i j else 0) := by
    intro i j
    split_ifs <;> first | omega | simp
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hs i j))]
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i => ∑ j : Fin (N + 1),
      if i.val ≤ j.val then ((-1 : ℤ) ^ (i.val + j.val)) • F i j else 0)]
  rw [Fin.sum_univ_succ (fun i => ∑ j : Fin (N + 1),
      if j.val < i.val then ((-1 : ℤ) ^ (i.val + j.val)) • F i j else 0)]
  have e1 : (∑ j : Fin (N + 1), if (Fin.last (N + 1)).val ≤ j.val then
      ((-1 : ℤ) ^ ((Fin.last (N + 1)).val + j.val)) • F (Fin.last (N + 1)) j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    simp only [Fin.val_last]
    have := j.isLt
    omega
  have e2 : (∑ j : Fin (N + 1), if j.val < (0 : Fin (N + 2)).val then
      ((-1 : ℤ) ^ ((0 : Fin (N + 2)).val + j.val)) • F 0 j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    simp
  have e3 : ∀ b j : Fin (N + 1),
      (if j.val < b.succ.val then ((-1 : ℤ) ^ (b.succ.val + j.val)) • F b.succ j else 0) =
      -(if j.val ≤ b.val then ((-1 : ℤ) ^ (j.castSucc.val + b.val)) • F j.castSucc b else 0) := by
    intro b j
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2 h2
    · rw [h j b h2, ← neg_smul]
      congr 1
      rw [show b.val + 1 + j.val = (j.val + b.val) + 1 by omega, pow_succ]
      ring
    · omega
    · omega
    · simp
  rw [e1, e2, add_zero, zero_add]
  simp only [e3, Finset.sum_neg_distrib]
  rw [add_neg_eq_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Fin.val_castSucc]

-- updateSlot lemmas

section Upd
variable {k : CommRingData} {C : LinearCat k}

theorem upd_self {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n)
    (v : (C.hom (x j.castSucc) (x j.succ)).Carrier) : updateSlot f j v j = v := by
  simp [updateSlot]

theorem upd_ne {n : Nat} {x : Fin (n + 1) → C.Obj}
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n)
    (v : (C.hom (x j.castSucc) (x j.succ)).Carrier) (i : Fin n) (h : i ≠ j) : updateSlot f j v i = f i := by
  simp [updateSlot, h]

theorem upd_succ {n : Nat} {x : Fin (n + 2) → C.Obj}
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n)
    (v : (C.hom (x j.succ.castSucc) (x j.succ.succ)).Carrier) :
    (fun i : Fin n => updateSlot f j.succ v i.succ) = updateSlot (x := fun i => x i.succ) (fun i => f i.succ) j v := by
  funext i
  by_cases h : i = j
  · subst h; simp [updateSlot]
  · rw [upd_ne _ _ _ _ h, upd_ne _ _ _ _ (fun e => h (Fin.succ_injective _ e))]

theorem upd_succ0 {n : Nat} {x : Fin (n + 2) → C.Obj}
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (v : (C.hom (x (0 : Fin (n + 1)).castSucc) (x (0 : Fin (n + 1)).succ)).Carrier) :
    (fun i : Fin n => updateSlot f 0 v i.succ) = fun i : Fin n => f i.succ := by
  funext i
  exact upd_ne _ _ _ _ (Fin.succ_ne_zero i)

theorem upd_cs {n : Nat} {x : Fin (n + 2) → C.Obj}
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n)
    (v : (C.hom (x j.castSucc.castSucc) (x j.castSucc.succ)).Carrier) :
    (fun i : Fin n => updateSlot f j.castSucc v i.castSucc) = updateSlot (x := fun i => x i.castSucc) (fun i => f i.castSucc) j v := by
  funext i
  by_cases h : i = j
  · subst h; simp [updateSlot]
  · rw [upd_ne _ _ _ _ h, upd_ne _ _ _ _ (fun e => h (Fin.castSucc_injective _ e))]

theorem upd_cs_last {n : Nat} {x : Fin (n + 2) → C.Obj}
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (v : (C.hom (x (Fin.last n).castSucc) (x (Fin.last n).succ)).Carrier) :
    (fun i : Fin n => updateSlot f (Fin.last n) v i.castSucc) = fun i : Fin n => f i.castSucc := by
  funext i
  exact upd_ne _ _ _ _ (Fin.castSucc_ne_last i)

def castL {M N : C.Obj} {M' N' : C.Obj} (hx : M = M') (hy : N = N') :
    LinMap (C.hom M N) (C.hom M' N') where
  toFun := castBi (HF C) hx hy
  map_add := by subst hx; subst hy; intros; rfl
  map_smul := by subst hx; subst hy; intros; rfl

theorem innerY_eq {α : Type} {n : Nat} (x : Fin (n + 2) → α) (a : Fin n) (i : Fin (n + 1)) (p : Fin (n + 2))
    (h : p.val = if i.val < a.val + 1 then i.val else i.val + 1) : innerY x a i = x p := by
  simp only [innerY, dropObj, finSuccAbove]
  congr 1
  split_ifs at h ⊢ <;> ext <;> simp_all <;> omega

set_option maxHeartbeats 1000000 in
theorem innerF_upd {n : Nat} (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (a : Fin n) (j : Fin (n + 1)) :
    ∃ (q : Fin n) (L : LinMap (C.hom (x j.castSucc) (x j.succ)) (C.hom (innerY x a q.castSucc) (innerY x a q.succ))),
      ∀ w, innerF C x (updateSlot f j w) a = updateSlot (innerF C x f a) q (L.toFun w) := by
  rcases lt_trichotomy j.val a.val with h | h | h
  · refine ⟨⟨j.val, by omega⟩, castL (innerY_eq x a _ _ (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_mk]; split_ifs <;> omega)).symm
      (innerY_eq x a _ _ (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_mk]; split_ifs <;> omega)).symm, fun w => ?_⟩
    funext i
    apply ar_inj (F := HF C)
    erw [ar_innerF, ar_updateSlot, ar_updateSlot, ar_updateSlot, ar_updateSlot, ar_updateSlot]
    simp only [castL]
    erw [ar_castBi, ar_innerF]
    (try erw [ar_seq])
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_mk] at * <;>
      first | omega | rfl | (apply ar_fidx; simp; omega) | skip
  · obtain rfl : j = a.castSucc := Fin.ext h
    have h1 : x a.castSucc.castSucc = innerY x a a.castSucc := (innerY_eq x a _ _ (by simp)).symm
    have h2 : x a.succ.succ = innerY x a a.succ := (innerY_eq x a _ _ (by simp)).symm
    refine ⟨a, ⟨fun w => (castL h1 h2).toFun (C.seq w (f a.succ)), ?_, ?_⟩, fun w => ?_⟩
    · intro w1 w2; beta_reduce; rw [C.seq_add_left, (castL _ _).map_add]
    · intro r w; beta_reduce; rw [C.seq_smul_left, (castL _ _).map_smul]
    funext i
    apply ar_inj (F := HF C)
    erw [ar_innerF, ar_updateSlot, ar_updateSlot, ar_updateSlot, ar_updateSlot, ar_updateSlot]
    simp only [castL]
    erw [ar_castBi, ar_innerF]
    (try erw [ar_seq])
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_mk] at * <;>
      first | omega | rfl | (apply ar_fidx; simp; omega) | skip
  · rcases Nat.lt_or_ge (a.val + 1) j.val with h' | h'
    · refine ⟨⟨j.val - 1, by omega⟩, castL (innerY_eq x a _ _ (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_mk]; split_ifs <;> omega)).symm
        (innerY_eq x a _ _ (by simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_mk]; split_ifs <;> omega)).symm, fun w => ?_⟩
      funext i
      apply ar_inj (F := HF C)
      erw [ar_innerF, ar_updateSlot, ar_updateSlot, ar_updateSlot, ar_updateSlot, ar_updateSlot]
      simp only [castL]
      erw [ar_castBi, ar_innerF]
      (try erw [ar_seq])
      split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_mk] at * <;>
        first | omega | rfl | (apply ar_fidx; simp; omega) | skip
    · obtain rfl : j = a.succ := Fin.ext (by simp; omega)
      have h1 : x a.castSucc.castSucc = innerY x a a.castSucc := (innerY_eq x a _ _ (by simp)).symm
      have h2 : x a.succ.succ = innerY x a a.succ := (innerY_eq x a _ _ (by simp)).symm
      refine ⟨a, ⟨fun w => (castL h1 h2).toFun (C.seq (f a.castSucc) w), ?_, ?_⟩, fun w => ?_⟩
      · intro w1 w2; beta_reduce; erw [C.seq_add_right, (castL _ _).map_add]
      · intro r w; beta_reduce; erw [C.seq_smul_right, (castL _ _).map_smul]
      funext i
      apply ar_inj (F := HF C)
      erw [ar_innerF, ar_updateSlot, ar_updateSlot, ar_updateSlot, ar_updateSlot, ar_updateSlot]
      simp only [castL]
      erw [ar_castBi, ar_innerF]
      (try erw [ar_seq])
      split_ifs <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_mk] at * <;>
        first | omega | rfl | (apply ar_fidx; simp; omega) | skip

end Upd

-- Hochschild boundary

section ModLemmas
variable {k : CommRingData}

theorem msmul_neg (M : ModData k) (r : k.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  letI := grp M
  have h : M.add (M.smul r (M.neg x)) (M.smul r x) = M.zero := by
    rw [← M.smul_add, gadd M (M.neg x), gneg, neg_add_cancel, ← gzero, msmul_zero]
  rw [gadd, gzero] at h
  rw [gneg]
  exact eq_neg_of_add_eq_zero_left h

theorem smul_signSmul (M : ModData k) (r : k.Carrier) (n : Nat) (x : M.Carrier) :
    M.smul r (M.signSmul n x) = M.signSmul n (M.smul r x) := by
  unfold ModData.signSmul
  split
  · rfl
  · exact msmul_neg M r x

theorem smul_finSum (M : ModData k) (r : k.Carrier) (n : Nat) (f : Fin n → M.Carrier) :
    M.smul r (M.finSum n f) = M.finSum n (fun i => M.smul r (f i)) := by
  induction n with
  | zero => exact msmul_zero M r
  | succ n ih =>
    show M.smul r (M.add _ _) = M.add _ _
    rw [M.smul_add, ih]

end ModLemmas

section Bdry
variable {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)

def castLM {a b a' b' : C.Obj} (hx : a = a') (hy : b = b') : LinMap (M.hom a b) (M.hom a' b') where
  toFun := castBi (MF M) hx hy
  map_add := by subst hx; subst hy; intros; rfl
  map_smul := by subst hx; subst hy; intros; rfl

theorem genSlot_add {n : Nat} (y : Fin (n + 1) → C.Obj) (m : (M.hom (y (Fin.last n)) (y 0)).Carrier)
    (F : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier) (q : Fin n) {V : ModData k}
    (L : LinMap V (C.hom (y q.castSucc) (y q.succ))) (v₁ v₂ : V.Carrier) :
    (Quot.mk (ChainRel C M n) (ChainExpr.gen y m (updateSlot F q (L.toFun (V.add v₁ v₂)))) :
      (HHChain C M n).Carrier) =
    (HHChain C M n).add (Quot.mk _ (ChainExpr.gen y m (updateSlot F q (L.toFun v₁))))
      (Quot.mk _ (ChainExpr.gen y m (updateSlot F q (L.toFun v₂)))) := by
  rw [L.map_add]
  exact Quot.sound (ChainRel.gen_add_f _ _ _ _ _ _)

theorem genSlot_smul {n : Nat} (y : Fin (n + 1) → C.Obj) (m : (M.hom (y (Fin.last n)) (y 0)).Carrier)
    (F : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier) (q : Fin n) {V : ModData k}
    (L : LinMap V (C.hom (y q.castSucc) (y q.succ))) (r : k.Carrier) (v : V.Carrier) :
    (Quot.mk (ChainRel C M n) (ChainExpr.gen y m (updateSlot F q (L.toFun (V.smul r v)))) :
      (HHChain C M n).Carrier) =
    (HHChain C M n).smul r (Quot.mk _ (ChainExpr.gen y m (updateSlot F q (L.toFun v)))) := by
  rw [L.map_smul]
  exact Quot.sound (ChainRel.gen_smul_f _ _ _ _ _ _)

theorem genM_add {n : Nat} (y : Fin (n + 1) → C.Obj) {V : ModData k}
    (L : LinMap V (M.hom (y (Fin.last n)) (y 0)))
    (F : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier) (v₁ v₂ : V.Carrier) :
    (Quot.mk (ChainRel C M n) (ChainExpr.gen y (L.toFun (V.add v₁ v₂)) F) : (HHChain C M n).Carrier) =
    (HHChain C M n).add (Quot.mk _ (ChainExpr.gen y (L.toFun v₁) F))
      (Quot.mk _ (ChainExpr.gen y (L.toFun v₂) F)) := by
  rw [L.map_add]
  exact Quot.sound (ChainRel.gen_add_m _ _ _ _)

theorem genM_smul {n : Nat} (y : Fin (n + 1) → C.Obj) {V : ModData k}
    (L : LinMap V (M.hom (y (Fin.last n)) (y 0)))
    (F : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier) (r : k.Carrier) (v : V.Carrier) :
    (Quot.mk (ChainRel C M n) (ChainExpr.gen y (L.toFun (V.smul r v)) F) : (HHChain C M n).Carrier) =
    (HHChain C M n).smul r (Quot.mk _ (ChainExpr.gen y (L.toFun v) F)) := by
  rw [L.map_smul]
  exact Quot.sound (ChainRel.gen_smul_m _ _ _ _)

def actRL {a b c : C.Obj} (m : (M.hom a b).Carrier) : LinMap (C.hom b c) (M.hom a c) where
  toFun v := M.actR m v
  map_add := M.actR_add_right m
  map_smul r v := M.actR_smul_right r m v

def actRL' {a b c : C.Obj} (v : (C.hom b c).Carrier) : LinMap (M.hom a b) (M.hom a c) where
  toFun m := M.actR m v
  map_add m₁ m₂ := M.actR_add_left m₁ m₂ v
  map_smul r m := M.actR_smul_left r m v

def actLL {a b c : C.Obj} (m : (M.hom b c).Carrier) : LinMap (C.hom a b) (M.hom a c) where
  toFun v := M.actL v m
  map_add v₁ v₂ := M.actL_add_left v₁ v₂ m
  map_smul r v := M.actL_smul_left r v m

def actLL' {a b c : C.Obj} (v : (C.hom a b).Carrier) : LinMap (M.hom b c) (M.hom a c) where
  toFun m := M.actL v m
  map_add m₁ m₂ := M.actL_add_right v m₁ m₂
  map_smul r m := M.actL_smul_right r v m

def idL (V : ModData k) : LinMap V V := ⟨fun v => v, fun _ _ => rfl, fun _ _ => rfl⟩

theorem chainFaceInner_eq {n : Nat} (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n) :
    chainFaceInner C M n x m f j = Quot.mk _ (ChainExpr.gen (innerY x j)
      (castBi (MF M) (innerYlast x j) (innerY0 x j) m) (innerF C x f j)) := rfl

/-- linearity of each face in a slot -/
theorem face_slot {n : Nat} (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin (n + 1))
    (Φ : ((C.hom (x j.castSucc) (x j.succ)).Carrier) → (HHChain C M n).Carrier)
    (hΦ : Φ = (fun w => chainFace0 C M n x m (updateSlot f j w)) ∨
      Φ = (fun w => chainFaceLast C M n x m (updateSlot f j w)) ∨
      ∃ a, Φ = (fun w => chainFaceInner C M n x m (updateSlot f j w) a)) :
    (∀ v₁ v₂, Φ ((C.hom _ _).add v₁ v₂) = (HHChain C M n).add (Φ v₁) (Φ v₂)) ∧
    (∀ r v, Φ ((C.hom _ _).smul r v) = (HHChain C M n).smul r (Φ v)) := by
  rcases hΦ with rfl | rfl | ⟨a, rfl⟩
  · induction j using Fin.cases with
    | zero =>
      simp only [chainFace0, upd_self, upd_succ0]
      exact ⟨fun v₁ v₂ => genM_add M (fun i => x i.succ) (actRL M m) _ v₁ v₂,
        fun r v => genM_smul M (fun i => x i.succ) (actRL M m) _ r v⟩
    | succ j =>
      have h : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [chainFace0, upd_succ, upd_ne _ _ _ _ h]
      exact ⟨fun v₁ v₂ => genSlot_add M (fun i => x i.succ) _ _ _ (idL _) v₁ v₂,
        fun r v => genSlot_smul M (fun i => x i.succ) _ _ _ (idL _) r v⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [chainFaceLast, upd_self, upd_cs_last]
      exact ⟨fun v₁ v₂ => genM_add M (fun i => x i.castSucc) (actLL M m) _ v₁ v₂,
        fun r v => genM_smul M (fun i => x i.castSucc) (actLL M m) _ r v⟩
    | cast j =>
      have h : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp only [chainFaceLast, upd_cs, upd_ne _ _ _ _ h]
      exact ⟨fun v₁ v₂ => genSlot_add M (fun i => x i.castSucc) _ _ _ (idL _) v₁ v₂,
        fun r v => genSlot_smul M (fun i => x i.castSucc) _ _ _ (idL _) r v⟩
  · obtain ⟨q, L, hL⟩ := innerF_upd x f a j
    simp only [chainFaceInner_eq, hL]
    exact ⟨fun v₁ v₂ => genSlot_add M (innerY x a) _ _ _ L v₁ v₂,
      fun r v => genSlot_smul M (innerY x a) _ _ _ L r v⟩

theorem face_m {n : Nat} (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (Φ : ((M.hom (x (Fin.last (n + 1))) (x 0)).Carrier) → (HHChain C M n).Carrier)
    (hΦ : Φ = (fun m => chainFace0 C M n x m f) ∨
      Φ = (fun m => chainFaceLast C M n x m f) ∨
      ∃ a, Φ = (fun m => chainFaceInner C M n x m f a)) :
    (∀ v₁ v₂, Φ ((M.hom _ _).add v₁ v₂) = (HHChain C M n).add (Φ v₁) (Φ v₂)) ∧
    (∀ r v, Φ ((M.hom _ _).smul r v) = (HHChain C M n).smul r (Φ v)) := by
  rcases hΦ with rfl | rfl | ⟨a, rfl⟩
  · exact ⟨fun v₁ v₂ => genM_add M (fun i => x i.succ) (actRL' M (f 0)) _ v₁ v₂,
      fun r v => genM_smul M (fun i => x i.succ) (actRL' M (f 0)) _ r v⟩
  · exact ⟨fun v₁ v₂ => genM_add M (fun i => x i.castSucc) (actLL' M (f (Fin.last n))) _ v₁ v₂,
      fun r v => genM_smul M (fun i => x i.castSucc) (actLL' M (f (Fin.last n))) _ r v⟩
  · simp only [chainFaceInner_eq]
    exact ⟨fun v₁ v₂ => genM_add M (innerY x a) (castLM M (innerYlast x a) (innerY0 x a)) _ v₁ v₂,
      fun r v => genM_smul M (innerY x a) (castLM M (innerYlast x a) (innerY0 x a)) _ r v⟩

end Bdry

section Bdry2
variable {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)

theorem cbg_slot {n : Nat} (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin (n + 1)) :
    (∀ v₁ v₂, chainBoundaryGen C M n x m (updateSlot f j ((C.hom _ _).add v₁ v₂)) =
      (HHChain C M n).add (chainBoundaryGen C M n x m (updateSlot f j v₁))
        (chainBoundaryGen C M n x m (updateSlot f j v₂))) ∧
    (∀ r v, chainBoundaryGen C M n x m (updateSlot f j ((C.hom _ _).smul r v)) =
      (HHChain C M n).smul r (chainBoundaryGen C M n x m (updateSlot f j v))) := by
  have h0 := face_slot M x m f j _ (Or.inl rfl)
  have hL := face_slot M x m f j _ (Or.inr (Or.inl rfl))
  have hI := fun a => face_slot M x m f j _ (Or.inr (Or.inr ⟨a, rfl⟩))
  try simp only at h0 hL hI
  constructor
  · intro v₁ v₂
    simp only [chainBoundaryGen, h0.1, hL.1, fun a => (hI a).1]
    letI := grp (HHChain C M n)
    simp only [gadd, finSum_eq, signSmul_eq, smul_add, Finset.sum_add_distrib]
    abel
  · intro r v
    simp only [chainBoundaryGen, h0.2, hL.2, fun a => (hI a).2, ModData.smul_add, smul_finSum,
      smul_signSmul]

theorem cbg_m {n : Nat} (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    (∀ v₁ v₂, chainBoundaryGen C M n x ((M.hom _ _).add v₁ v₂) f =
      (HHChain C M n).add (chainBoundaryGen C M n x v₁ f) (chainBoundaryGen C M n x v₂ f)) ∧
    (∀ r v, chainBoundaryGen C M n x ((M.hom _ _).smul r v) f =
      (HHChain C M n).smul r (chainBoundaryGen C M n x v f)) := by
  have h0 := face_m M x f _ (Or.inl rfl)
  have hL := face_m M x f _ (Or.inr (Or.inl rfl))
  have hI := fun a => face_m M x f _ (Or.inr (Or.inr ⟨a, rfl⟩))
  try simp only at h0 hL hI
  constructor
  · intro v₁ v₂
    simp only [chainBoundaryGen, h0.1, hL.1, fun a => (hI a).1]
    letI := grp (HHChain C M n)
    simp only [gadd, finSum_eq, signSmul_eq, smul_add, Finset.sum_add_distrib]
    abel
  · intro r v
    simp only [chainBoundaryGen, h0.2, hL.2, fun a => (hI a).2, ModData.smul_add, smul_finSum,
      smul_signSmul]

def bdryE (n : Nat) : ChainExpr C M (n + 1) → (HHChain C M n).Carrier
  | .zero => (HHChain C M n).zero
  | .gen x m f => chainBoundaryGen C M n x m f
  | .add a b => (HHChain C M n).add (bdryE n a) (bdryE n b)
  | .neg a => (HHChain C M n).neg (bdryE n a)
  | .smul r a => (HHChain C M n).smul r (bdryE n a)

theorem bdryE_rel (n : Nat) {e₁ e₂ : ChainExpr C M (n + 1)} (h : ChainRel C M (n + 1) e₁ e₂) :
    bdryE M n e₁ = bdryE M n e₂ := by
  induction h with
  | add_assoc a b c => exact (HHChain C M n).add_assoc _ _ _
  | add_comm a b => exact (HHChain C M n).add_comm _ _
  | zero_add a => exact (HHChain C M n).zero_add _
  | add_neg a => exact (HHChain C M n).add_neg _
  | smul_add r a b => exact (HHChain C M n).smul_add _ _ _
  | add_smul r s a => exact (HHChain C M n).add_smul _ _ _
  | mul_smul r s a => exact (HHChain C M n).mul_smul _ _ _
  | one_smul a => exact (HHChain C M n).one_smul _
  | cong_add_left b _ ih => simp only [bdryE, ih]
  | cong_add_right a _ ih => simp only [bdryE, ih]
  | cong_neg _ ih => simp only [bdryE, ih]
  | cong_smul r _ ih => simp only [bdryE, ih]
  | gen_add_m x m₁ m₂ f => exact (cbg_m M x f).1 m₁ m₂
  | gen_smul_m x r m f => exact (cbg_m M x f).2 r m
  | gen_add_f x m f j v₁ v₂ => exact (cbg_slot M x m f j).1 v₁ v₂
  | gen_smul_f x m f j r v => exact (cbg_slot M x m f j).2 r v

def bmap (n : Nat) : LinMap (HHChain C M (n + 1)) (HHChain C M n) where
  toFun := Quot.lift (bdryE M n) (fun _ _ h => bdryE_rel M n h)
  map_add a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_smul r a := by
    induction a using Quot.ind
    rfl

theorem bmap_isB (n : Nat) : IsHochschildBoundary C M n (bmap M n) := fun _ _ _ => rfl

end Bdry2

theorem lmap_zero {k : CommRingData} {V W : ModData k} (f : LinMap V W) : f.toFun V.zero = W.zero :=
  mzero_eq W _ (by rw [← f.map_add]; exact congrArg f.toFun (V.zero_add V.zero))

theorem lmap_neg {k : CommRingData} {V W : ModData k} (f : LinMap V W) (x : V.Carrier) :
    f.toFun (V.neg x) = W.neg (f.toFun x) := by
  letI := grp V; letI := grp W
  have := map_neg (linG f) x
  exact this

section BB
variable {k : CommRingData} {C : LinearCat k} {M : Bimodule C C}

theorem faceG_zero {n : Nat} (g : G C M (n + 1)) : faceG 0 g = face0G g := by
  simp [faceG]

theorem faceG_inner {n : Nat} (g : G C M (n + 1)) (j : Fin n) : faceG j.castSucc.succ g = faceInG j g := by
  have h1 : ¬ (j.castSucc.succ).val = 0 := by simp
  have h2 : ¬ (j.castSucc.succ).val = n + 1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]; have := j.isLt; omega
  simp only [faceG, dif_neg h1, dif_neg h2]
  congr 1

theorem faceG_last {n : Nat} (g : G C M (n + 1)) : faceG (Fin.last (n + 1)) g = faceLastG g := by
  simp [faceG]

theorem mk_face0 {n : Nat} (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    mkG (face0G ⟨x, (m, f)⟩) = chainFace0 C M n x m f := by
  have : (face0G ⟨x, (m, f)⟩ : G C M n) = ⟨fun i => x i.succ, (M.actR m (f 0), fun i => f i.succ)⟩ := by
    refine G_ext ?_ ?_ ?_
    · funext i; exact (drop0 x i).symm
    · erw [ar_castBi]
    · intro i; erw [ar_castBi]
  rw [this]; rfl

theorem mk_faceLast {n : Nat} (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    mkG (faceLastG ⟨x, (m, f)⟩) = chainFaceLast C M n x m f := by
  have : (faceLastG ⟨x, (m, f)⟩ : G C M n) =
      ⟨fun i => x i.castSucc, (M.actL (f (Fin.last n)) m, fun i => f i.castSucc)⟩ := by
    refine G_ext ?_ ?_ ?_
    · funext i; exact (dropL x i).symm
    · erw [ar_castBi]
    · intro i; erw [ar_castBi]
  rw [this]; rfl

theorem cbg_eq {n : Nat} (x : Fin (n + 2) → C.Obj)
    (m : (M.hom (x (Fin.last (n + 1))) (x 0)).Carrier)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    chainBoundaryGen C M n x m f =
      (letI := grp (HHChain C M n); ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • mkG (faceG i ⟨x, (m, f)⟩)) := by
  letI := grp (HHChain C M n)
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]
  simp only [faceG_zero, faceG_inner, faceG_last, mk_face0, mk_faceLast]
  simp only [chainBoundaryGen, gadd, finSum_eq, signSmul_eq, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  rw [add_assoc]; rfl

theorem bb_zero (n : Nat) (c : (HHChain C M (n + 1 + 1)).Carrier) :
    (bmap M n).toFun ((bmap M (n + 1)).toFun c) = (HHChain C M n).zero := by
  induction c using Quot.ind with | _ e =>
  induction e with
  | zero => exact lmap_zero _
  | add a b iha ihb =>
    have e : (Quot.mk _ (ChainExpr.add a b) : (HHChain C M (n + 1 + 1)).Carrier) =
      (HHChain C M (n + 1 + 1)).add (Quot.mk _ a) (Quot.mk _ b) := rfl
    rw [e]
    erw [(bmap M (n + 1)).map_add, (bmap M n).map_add, iha, ihb, (HHChain C M n).zero_add]
  | neg a iha =>
    have e : (Quot.mk _ (ChainExpr.neg a) : (HHChain C M (n + 1 + 1)).Carrier) =
      (HHChain C M (n + 1 + 1)).neg (Quot.mk _ a) := rfl
    rw [e]
    erw [lmap_neg]
    erw [iha]
    letI := grp (HHChain C M n)
    rw [gneg, gzero, neg_zero]
  | smul r a iha =>
    have e : (Quot.mk _ (ChainExpr.smul r a) : (HHChain C M (n + 1 + 1)).Carrier) =
      (HHChain C M (n + 1 + 1)).smul r (Quot.mk _ a) := rfl
    rw [e]
    erw [(bmap M (n + 1)).map_smul, (bmap M n).map_smul, iha, msmul_zero]
  | gen x m f =>
    show (bmap M n).toFun (chainBoundaryGen C M (n + 1) x m f) = _
    rw [cbg_eq]
    letI := grp (HHChain C M n)
    letI := grp (HHChain C M (n + 1))
    show linG (bmap M n) _ = _
    rw [map_sum]
    simp only [map_zsmul]
    have e : ∀ g : G C M (n + 1), linG (bmap M n) (mkG g) =
        ∑ j : Fin (n + 2), ((-1 : ℤ) ^ j.val) • mkG (faceG j g) := by
      intro g
      obtain ⟨y, m', f'⟩ := g
      exact cbg_eq y m' f'
    simp only [e, Finset.smul_sum, smul_smul, ← pow_add]
    rw [gzero]
    exact double_sum_zero (n + 1) (fun i j => mkG (faceG j (faceG i ⟨x, (m, f)⟩)))
      (fun a b hab => congrArg mkG (face_simplicial _ a b hab))

end BB

-- Hochschild coboundary

section Cobdry
variable {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)

def IsLin {V W : ModData k} (Φ : V.Carrier → W.Carrier) : Prop :=
  (∀ v₁ v₂, Φ (V.add v₁ v₂) = W.add (Φ v₁) (Φ v₂)) ∧ (∀ r v, Φ (V.smul r v) = W.smul r (Φ v))

theorem isLin_comp {V W U : ModData k} (L : LinMap W U) {Φ : V.Carrier → W.Carrier} (h : IsLin Φ) :
    IsLin (V := V) (W := U) (fun v => L.toFun (Φ v)) :=
  ⟨fun v₁ v₂ => by simp only [h.1, L.map_add], fun r v => by simp only [h.2, L.map_smul]⟩

theorem isLin_L {V W : ModData k} (L : LinMap V W) : IsLin (V := V) (W := W) L.toFun :=
  ⟨L.map_add, L.map_smul⟩

theorem cochainFaceInner_eq {n : Nat} (α : HHCochain C M n) (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin n) :
    cochainFaceInner C M n α x f j =
      castBi (MF M) (innerY0 x j).symm (innerYlast x j).symm (α.val (innerY x j) (innerF C x f j)) := rfl

theorem alpha_slot {n : Nat} (α : HHCochain C M n) (y : Fin (n + 1) → C.Obj)
    (F : (i : Fin n) → (C.hom (y i.castSucc) (y i.succ)).Carrier) (q : Fin n) {V : ModData k}
    (L : LinMap V (C.hom (y q.castSucc) (y q.succ))) :
    IsLin (V := V) (W := M.hom (y 0) (y (Fin.last n))) (fun w => α.val y (updateSlot F q (L.toFun w))) :=
  ⟨fun v₁ v₂ => by simp only [L.map_add, α.map_add], fun r v => by simp only [L.map_smul, α.map_smul]⟩

theorem cbv_terms {n : Nat} (α : HHCochain C M n) (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin (n + 1)) :
    IsLin (V := C.hom (x j.castSucc) (x j.succ)) (W := M.hom (x 0) (x (Fin.last (n + 1))))
      (fun w => M.actL (updateSlot f j w 0) (α.val (fun i => x i.succ) (fun i => updateSlot f j w i.succ))) ∧
    IsLin (V := C.hom (x j.castSucc) (x j.succ)) (W := M.hom (x 0) (x (Fin.last (n + 1))))
      (fun w => M.actR (α.val (fun i => x i.castSucc) (fun i => updateSlot f j w i.castSucc))
        (updateSlot f j w (Fin.last n))) ∧
    ∀ a, IsLin (V := C.hom (x j.castSucc) (x j.succ)) (W := M.hom (x 0) (x (Fin.last (n + 1))))
      (fun w => cochainFaceInner C M n α x (updateSlot f j w) a) := by
  refine ⟨?_, ?_, ?_⟩
  · induction j using Fin.cases with
    | zero =>
      simp only [upd_self, upd_succ0]
      exact isLin_L (actLL M (α.val (fun i => x i.succ) (fun i => f i.succ)))
    | succ j =>
      have h : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [upd_succ, upd_ne _ _ _ _ h]
      exact isLin_comp (actLL' M (f 0)) (alpha_slot M α (fun i => x i.succ) _ j (idL _))
  · induction j using Fin.lastCases with
    | last =>
      simp only [upd_self, upd_cs_last]
      exact isLin_L (actRL M (α.val (fun i => x i.castSucc) (fun i => f i.castSucc)))
    | cast j =>
      have h : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp only [upd_cs, upd_ne _ _ _ _ h]
      exact isLin_comp (actRL' M (f (Fin.last n))) (alpha_slot M α (fun i => x i.castSucc) _ j (idL _))
  · intro a
    obtain ⟨q, L, hL⟩ := innerF_upd x f a j
    simp only [cochainFaceInner_eq, hL]
    exact isLin_comp (castLM M (innerY0 x a).symm (innerYlast x a).symm) (alpha_slot M α (innerY x a) _ q L)

theorem alg_add (H : ModData k) (n : Nat) (A₁ A₂ L₁ L₂ : H.Carrier) (B₁ B₂ : Fin n → H.Carrier) :
    H.add (H.add (H.add A₁ A₂) (H.finSum n (fun j => H.signSmul (j.val + 1) (H.add (B₁ j) (B₂ j)))))
      (H.signSmul (n + 1) (H.add L₁ L₂)) =
    H.add (H.add (H.add A₁ (H.finSum n (fun j => H.signSmul (j.val + 1) (B₁ j)))) (H.signSmul (n + 1) L₁))
      (H.add (H.add A₂ (H.finSum n (fun j => H.signSmul (j.val + 1) (B₂ j)))) (H.signSmul (n + 1) L₂)) := by
  letI := grp H
  simp only [gadd, finSum_eq, signSmul_eq, smul_add, Finset.sum_add_distrib]
  abel

theorem alg_smul (H : ModData k) (n : Nat) (r : k.Carrier) (A L : H.Carrier) (B : Fin n → H.Carrier) :
    H.add (H.add (H.smul r A) (H.finSum n (fun j => H.signSmul (j.val + 1) (H.smul r (B j)))))
      (H.signSmul (n + 1) (H.smul r L)) =
    H.smul r (H.add (H.add A (H.finSum n (fun j => H.signSmul (j.val + 1) (B j)))) (H.signSmul (n + 1) L)) := by
  simp only [ModData.smul_add, smul_finSum, smul_signSmul]

theorem cbv_slot {n : Nat} (α : HHCochain C M n) (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (j : Fin (n + 1)) :
    IsLin (V := C.hom (x j.castSucc) (x j.succ)) (W := M.hom (x 0) (x (Fin.last (n + 1))))
      (fun w => cochainCoboundaryVal C M n α x (updateSlot f j w)) := by
  obtain ⟨h0, hL, hI⟩ := cbv_terms M α x f j
  have h0a := h0.1
  have hLa := hL.1
  have hIa : ∀ a, _ := fun a => (hI a).1
  have h0s := h0.2
  have hLs := hL.2
  have hIs : ∀ a, _ := fun a => (hI a).2
  beta_reduce at h0a hLa hIa h0s hLs hIs
  constructor
  · intro v₁ v₂
    simp only [cochainCoboundaryVal, hLa, hIa]
    erw [h0a]
    exact alg_add _ _ _ _ _ _ _ _
  · intro r v
    simp only [cochainCoboundaryVal, hLs, hIs]
    erw [h0s]
    exact alg_smul _ _ _ _ _ _

def dval {n : Nat} (α : HHCochain C M n) : HHCochain C M (n + 1) where
  val := cochainCoboundaryVal C M n α
  map_add x f j v₁ v₂ := (cbv_slot M α x f j).1 v₁ v₂
  map_smul x f j r v := (cbv_slot M α x f j).2 r v

end Cobdry

section Cobdry2
variable {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)

theorem cochain_ext {n : Nat} {α β : HHCochain C M n} (h : ∀ x f, α.val x f = β.val x f) : α = β := by
  cases α; cases β
  congr
  funext x f
  exact h x f

theorem cfi_add {n : Nat} (α β : HHCochain C M n) (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (a : Fin n) :
    cochainFaceInner C M n ((HHCochainMod C M n).add α β) x f a =
      (M.hom _ _).add (cochainFaceInner C M n α x f a) (cochainFaceInner C M n β x f a) :=
  (castLM M (innerY0 x a).symm (innerYlast x a).symm).map_add _ _

theorem cfi_smul {n : Nat} (r : k.Carrier) (α : HHCochain C M n) (x : Fin (n + 2) → C.Obj)
    (f : (i : Fin (n + 1)) → (C.hom (x i.castSucc) (x i.succ)).Carrier) (a : Fin n) :
    cochainFaceInner C M n ((HHCochainMod C M n).smul r α) x f a =
      (M.hom _ _).smul r (cochainFaceInner C M n α x f a) :=
  (castLM M (innerY0 x a).symm (innerYlast x a).symm).map_smul _ _

theorem alg_add' (H : ModData k) (n : Nat) (A A₁ A₂ L L₁ L₂ : H.Carrier) (B B₁ B₂ : Fin n → H.Carrier)
    (hA : A = H.add A₁ A₂) (hB : ∀ j, B j = H.add (B₁ j) (B₂ j)) (hL : L = H.add L₁ L₂) :
    H.add (H.add A (H.finSum n (fun j => H.signSmul (j.val + 1) (B j)))) (H.signSmul (n + 1) L) =
    H.add (H.add (H.add A₁ (H.finSum n (fun j => H.signSmul (j.val + 1) (B₁ j)))) (H.signSmul (n + 1) L₁))
      (H.add (H.add A₂ (H.finSum n (fun j => H.signSmul (j.val + 1) (B₂ j)))) (H.signSmul (n + 1) L₂)) := by
  subst hA hL
  simp only [hB]
  exact alg_add H n A₁ A₂ L₁ L₂ B₁ B₂

theorem alg_smul' (H : ModData k) (n : Nat) (r : k.Carrier) (A A₁ L L₁ : H.Carrier) (B B₁ : Fin n → H.Carrier)
    (hA : A = H.smul r A₁) (hB : ∀ j, B j = H.smul r (B₁ j)) (hL : L = H.smul r L₁) :
    H.add (H.add A (H.finSum n (fun j => H.signSmul (j.val + 1) (B j)))) (H.signSmul (n + 1) L) =
    H.smul r (H.add (H.add A₁ (H.finSum n (fun j => H.signSmul (j.val + 1) (B₁ j)))) (H.signSmul (n + 1) L₁)) := by
  subst hA hL
  simp only [hB]
  exact alg_smul H n r A₁ L₁ B₁

def dmap (n : Nat) : LinMap (HHCochainMod C M n) (HHCochainMod C M (n + 1)) where
  toFun := dval M
  map_add α β := cochain_ext M (fun x f => by
    show cochainCoboundaryVal C M n ((HHCochainMod C M n).add α β) x f =
      (M.hom _ _).add (cochainCoboundaryVal C M n α x f) (cochainCoboundaryVal C M n β x f)
    exact alg_add' _ _ _ _ _ _ _ _ _ _ _ (M.actL_add_right _ _ _) (fun j => cfi_add M α β x f j)
      (M.actR_add_left _ _ _))
  map_smul r α := cochain_ext M (fun x f => by
    show cochainCoboundaryVal C M n ((HHCochainMod C M n).smul r α) x f =
      (M.hom _ _).smul r (cochainCoboundaryVal C M n α x f)
    exact alg_smul' _ _ _ _ _ _ _ _ _ (M.actL_smul_right _ _ _) (fun j => cfi_smul M r α x f j)
      (M.actR_smul_left _ _ _))

theorem dmap_isD (n : Nat) : IsHochschildCoboundary C M n (dmap M n) := fun _ _ _ => rfl

end Cobdry2
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section DD
variable {k : CommRingData}

theorem linMap_ext {V W : ModData k} {f g : LinMap V W} (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; congr; funext v; exact h v

def homMod (V W : ModData k) : ModData k where
  Carrier := LinMap V W
  zero := zeroMapTo V W
  add f g := ⟨fun v => W.add (f.toFun v) (g.toFun v), fun a b => by
      rw [f.map_add, g.map_add]; letI := grp W; simp only [gadd]; abel,
    fun r a => by rw [f.map_smul, g.map_smul, W.smul_add]⟩
  neg f := ⟨fun v => W.neg (f.toFun v), fun a b => by
      rw [f.map_add]; letI := grp W; simp only [gadd, gneg]; abel,
    fun r a => by rw [f.map_smul, msmul_neg]⟩
  smul r f := ⟨fun v => W.smul r (f.toFun v), fun a b => by rw [f.map_add, W.smul_add],
    fun s a => by rw [f.map_smul, ← W.mul_smul, k.mul_comm, W.mul_smul]⟩
  add_assoc _ _ _ := linMap_ext fun _ => W.add_assoc _ _ _
  add_comm _ _ := linMap_ext fun _ => W.add_comm _ _
  zero_add _ := linMap_ext fun _ => W.zero_add _
  add_neg _ := linMap_ext fun _ => W.add_neg _
  smul_add _ _ _ := linMap_ext fun _ => W.smul_add _ _ _
  add_smul _ _ _ := linMap_ext fun _ => W.add_smul _ _ _
  mul_smul _ _ _ := linMap_ext fun _ => W.mul_smul _ _ _
  one_smul _ := linMap_ext fun _ => W.one_smul _

variable {C : LinearCat k} (M : Bimodule C C) (X Y : C.Obj)

def NB : Bimodule C C where
  hom s t := homMod (M.hom t s) (M.hom X Y)
  actL u φ := ⟨fun w => φ.toFun (M.actR w u), fun a b => by rw [M.actR_add_left, φ.map_add],
    fun r a => by rw [M.actR_smul_left, φ.map_smul]⟩
  actR φ v := ⟨fun w => φ.toFun (M.actL v w), fun a b => by rw [M.actL_add_right, φ.map_add],
    fun r a => by rw [M.actL_smul_right, φ.map_smul]⟩
  actL_id φ := linMap_ext fun w => by simp only [M.actR_id]
  actR_id φ := linMap_ext fun w => by simp only [M.actL_id]
  actL_seq f g φ := linMap_ext fun w => by simp only [M.actR_seq]
  actR_seq φ f g := linMap_ext fun w => by simp only [M.actL_seq]
  actL_actR f φ g := linMap_ext fun w => by simp only [M.actL_actR]
  actL_add_left f₁ f₂ φ := linMap_ext fun w => by
    show φ.toFun (M.actR w _) = _
    rw [M.actR_add_right, φ.map_add]; rfl
  actL_add_right f φ₁ φ₂ := linMap_ext fun w => rfl
  actL_smul_left r f φ := linMap_ext fun w => by
    show φ.toFun (M.actR w _) = _
    rw [M.actR_smul_right, φ.map_smul]; rfl
  actL_smul_right r f φ := linMap_ext fun w => rfl
  actR_add_left φ₁ φ₂ g := linMap_ext fun w => rfl
  actR_add_right φ g₁ g₂ := linMap_ext fun w => by
    show φ.toFun (M.actL _ w) = _
    rw [M.actL_add_left, φ.map_add]; rfl
  actR_smul_left r φ g := linMap_ext fun w => rfl
  actR_smul_right r φ g := linMap_ext fun w => by
    show φ.toFun (M.actL _ w) = _
    rw [M.actL_smul_left, φ.map_smul]; rfl

def ev {n : Nat} (β : HHCochain C M n) (D : G C (NB M X Y) n) : (M.hom X Y).Carrier :=
  D.2.1.toFun (β.val D.1 D.2.2)

theorem lmap_finSum {V W : ModData k} (L : LinMap V W) (n : Nat) (g : Fin n → V.Carrier) :
    L.toFun (V.finSum n g) = W.finSum n (fun i => L.toFun (g i)) := by
  induction n with
  | zero => exact lmap_zero L
  | succ n ih =>
    show L.toFun (V.add _ _) = W.add _ _
    rw [L.map_add, ih]

theorem lmap_signSmul {V W : ModData k} (L : LinMap V W) (n : Nat) (v : V.Carrier) :
    L.toFun (V.signSmul n v) = W.signSmul n (L.toFun v) := by
  unfold ModData.signSmul
  split
  · rfl
  · exact lmap_neg L v

theorem lmap_finSum_sign {V W : ModData k} (L : LinMap V W) (n : Nat) (g : Fin n → V.Carrier) :
    L.toFun (V.finSum n (fun j => V.signSmul (j.val + 1) (g j))) =
      W.finSum n (fun j => W.signSmul (j.val + 1) (L.toFun (g j))) := by
  rw [lmap_finSum]; congr 1; funext j; exact lmap_signSmul L _ _

theorem castN_apply {s s' t t' : C.Obj} (hx : s = s') (hy : t = t')
    (φ : ((NB M X Y).hom s t).Carrier) (v : (M.hom t' s').Carrier) :
    (castBi (MF (NB M X Y)) hx hy φ).toFun v = φ.toFun (castBi (MF M) hy.symm hx.symm v) := by
  subst hx; subst hy; rfl

variable {M X Y}

theorem ev_face0 {n : Nat} (β : HHCochain C M n) (y : Fin (n + 2) → C.Obj)
    (φ : ((NB M X Y).hom (y (Fin.last (n + 1))) (y 0)).Carrier)
    (F : (i : Fin (n + 1)) → (C.hom (y i.castSucc) (y i.succ)).Carrier) :
    ev M X Y β (face0G ⟨y, (φ, F)⟩) =
      φ.toFun (M.actL (F 0) (β.val (fun i => y i.succ) (fun i => F i.succ))) := by
  have : (face0G ⟨y, (φ, F)⟩ : G C (NB M X Y) n) =
      ⟨fun i => y i.succ, ((NB M X Y).actR φ (F 0), fun i => F i.succ)⟩ := by
    refine G_ext ?_ ?_ ?_
    · funext i; exact (drop0 y i).symm
    · erw [ar_castBi]
    · intro i; erw [ar_castBi]
  rw [this]; rfl

theorem ev_faceLast {n : Nat} (β : HHCochain C M n) (y : Fin (n + 2) → C.Obj)
    (φ : ((NB M X Y).hom (y (Fin.last (n + 1))) (y 0)).Carrier)
    (F : (i : Fin (n + 1)) → (C.hom (y i.castSucc) (y i.succ)).Carrier) :
    ev M X Y β (faceLastG ⟨y, (φ, F)⟩) =
      φ.toFun (M.actR (β.val (fun i => y i.castSucc) (fun i => F i.castSucc)) (F (Fin.last n))) := by
  have : (faceLastG ⟨y, (φ, F)⟩ : G C (NB M X Y) n) =
      ⟨fun i => y i.castSucc, ((NB M X Y).actL (F (Fin.last n)) φ, fun i => F i.castSucc)⟩ := by
    refine G_ext ?_ ?_ ?_
    · funext i; exact (dropL y i).symm
    · erw [ar_castBi]
    · intro i; erw [ar_castBi]
  rw [this]; rfl

theorem ev_faceIn {n : Nat} (β : HHCochain C M n) (y : Fin (n + 2) → C.Obj)
    (φ : ((NB M X Y).hom (y (Fin.last (n + 1))) (y 0)).Carrier)
    (F : (i : Fin (n + 1)) → (C.hom (y i.castSucc) (y i.succ)).Carrier) (j : Fin n) :
    ev M X Y β (faceInG j ⟨y, (φ, F)⟩) = φ.toFun (cochainFaceInner C M n β y F j) := by
  rw [cochainFaceInner_eq]
  exact castN_apply M X Y _ _ φ _

theorem ev_d {n : Nat} (β : HHCochain C M n) (D : G C (NB M X Y) (n + 1)) :
    ev M X Y (dval M β) D =
      (letI := grp (M.hom X Y); ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • ev M X Y β (faceG i D)) := by
  obtain ⟨y, φ, F⟩ := D
  letI := grp (M.hom X Y)
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]
  simp only [faceG_zero, faceG_inner, faceG_last, ev_face0, ev_faceLast, ev_faceIn]
  show φ.toFun (cochainCoboundaryVal C M n β y F) = _
  simp only [cochainCoboundaryVal]
  rw [φ.map_add]; erw [φ.map_add, lmap_finSum_sign, lmap_signSmul]
  simp only [gadd, finSum_eq, signSmul_eq, Fin.val_zero, pow_zero, one_smul,
    Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  rw [add_assoc]; rfl

theorem ev_D0 {n : Nat} (β : HHCochain C M n) (x : Fin (n + 1) → C.Obj)
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier) :
    ev M (x 0) (x (Fin.last n)) β ⟨x, (idMap _, f)⟩ = β.val x f := rfl

theorem ev_add {n : Nat} (β₁ β₂ : HHCochain C M n) (D : G C (NB M X Y) n) :
    ev M X Y ((HHCochainMod C M n).add β₁ β₂) D = (M.hom X Y).add (ev M X Y β₁ D) (ev M X Y β₂ D) :=
  D.2.1.map_add _ _

end DD

section DD2
variable {k : CommRingData} {C : LinearCat k} (M : Bimodule C C)

theorem ev_dd {n : Nat} (α : HHCochain C M n) {X Y : C.Obj} (D : G C (NB M X Y) (n + 2)) :
    ev M X Y (dval M (dval M α)) D = (M.hom X Y).zero := by
  letI := grp (M.hom X Y)
  rw [ev_d]
  simp only [ev_d, Finset.smul_sum, smul_smul, ← pow_add]
  rw [gzero]
  exact double_sum_zero (n + 1) (fun i j => ev M X Y α (faceG j (faceG i D)))
    (fun a b hab => congrArg (ev M X Y α) (face_simplicial _ a b hab))

theorem dd_zero (n : Nat) (α : (HHCochainMod C M n).Carrier) :
    (dmap M (n + 1)).toFun ((dmap M n).toFun α) = (HHCochainMod C M (n + 2)).zero := by
  apply cochain_ext M
  intro x f
  have := ev_dd M α (X := x 0) (Y := x (Fin.last (n + 2))) ⟨x, (idMap _, f)⟩
  exact this

end DD2
end OMA.X503848

open OMA.S_mo_503848

namespace OMA.X503848

section HomAlg
variable {k : CommRingData}

def compL {U V W : ModData k} (g : LinMap V W) (f : LinMap U V) : LinMap U W :=
  ⟨fun x => g.toFun (f.toFun x), fun a b => by rw [f.map_add, g.map_add],
    fun r a => by rw [f.map_smul, g.map_smul]⟩

theorem lmap_sub {V W : ModData k} (f : LinMap V W) (a b : V.Carrier) :
    f.toFun (V.sub a b) = W.sub (f.toFun a) (f.toFun b) := by
  unfold ModData.sub; rw [f.map_add, lmap_neg]

theorem msub_zero (M : ModData k) (a : M.Carrier) : M.sub a M.zero = a := by
  letI := grp M; rw [gsub, gzero, sub_zero]

theorem msub_self (M : ModData k) (a : M.Carrier) : M.sub a a = M.zero := by
  letI := grp M; rw [gsub, gzero, sub_self]

theorem hrel_equiv {M1 M2 M3 : ModData k} (bi : LinMap M1 M2) (bo : LinMap M2 M3) :
    Equivalence (HomologyRel bi bo) := by
  letI := grp M1; letI := grp M2
  refine ⟨fun x => ⟨M1.zero, ?_⟩, fun {x y} ⟨d, hd⟩ => ⟨M1.neg d, ?_⟩, fun {x y z} ⟨d, hd⟩ ⟨e, he⟩ => ⟨M1.add d e, ?_⟩⟩
  · rw [lmap_zero, gsub, gzero, sub_self]
  · rw [lmap_neg, hd, gsub, gsub, gneg, neg_sub]
  · rw [bi.map_add, hd, he]; simp only [gsub, gadd]; abel

theorem hrel_of_eq {M1 M2 M3 : ModData k} {bi : LinMap M1 M2} {bo : LinMap M2 M3}
    {a b : { c : M2.Carrier // bo.toFun c = M3.zero }}
    (h : (Quot.mk (HomologyRel bi bo) a : (HomologyMod bi bo).Carrier) = Quot.mk _ b) :
    HomologyRel bi bo a b :=
  (Equivalence.eqvGen_iff (hrel_equiv bi bo)).mp (Quot.eqvGen_exact h)

theorem hmk_eq {M1 M2 M3 : ModData k} {bi : LinMap M1 M2} {bo : LinMap M2 M3}
    {a b : { c : M2.Carrier // bo.toFun c = M3.zero }} (d : M1.Carrier)
    (h : bi.toFun d = M2.sub a.val b.val) :
    (Quot.mk (HomologyRel bi bo) a : (HomologyMod bi bo).Carrier) = Quot.mk _ b :=
  Quot.sound ⟨d, h⟩

theorem hzero_eq {M1 M2 M3 : ModData k} (bi : LinMap M1 M2) (bo : LinMap M2 M3) :
    (HomologyMod bi bo).zero = Quot.mk _ ⟨M2.zero, lmap_zero bo⟩ := rfl

variable {X1 X0 Xm Y1 Y0 Ym : ModData k}

def hmap (bi : LinMap X1 X0) (bo : LinMap X0 Xm) (ci : LinMap Y1 Y0) (co : LinMap Y0 Ym)
    (f : LinMap X0 Y0) (hker : ∀ x, bo.toFun x = Xm.zero → co.toFun (f.toFun x) = Ym.zero)
    (him : ∀ d, ∃ d', ci.toFun d' = f.toFun (bi.toFun d)) :
    LinMap (HomologyMod bi bo) (HomologyMod ci co) where
  toFun := Quot.lift (fun z => Quot.mk _ ⟨f.toFun z.val, hker z.val z.property⟩)
    (fun z1 z2 ⟨d, hd⟩ => by
      obtain ⟨d', hd'⟩ := him d
      exact Quot.sound ⟨d', by rw [hd', hd, lmap_sub]⟩)
  map_add a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (f.map_add _ _))
  map_smul r a := by
    induction a using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (f.map_smul _ _))

theorem hmap_mk (bi : LinMap X1 X0) (bo : LinMap X0 Xm) (ci : LinMap Y1 Y0) (co : LinMap Y0 Ym)
    (f : LinMap X0 Y0) (hker) (him) (z : { c : X0.Carrier // bo.toFun c = Xm.zero }) :
    (hmap bi bo ci co f hker him).toFun (Quot.mk _ z) = Quot.mk _ ⟨f.toFun z.val, hker z.val z.property⟩ :=
  rfl

def hequiv (bi : LinMap X1 X0) (bo : LinMap X0 Xm) (ci : LinMap Y1 Y0) (co : LinMap Y0 Ym)
    (e : LinEquiv X0 Y0)
    (hker : ∀ x, bo.toFun x = Xm.zero → co.toFun (e.toMap.toFun x) = Ym.zero)
    (him : ∀ d, ∃ d', ci.toFun d' = e.toMap.toFun (bi.toFun d))
    (hker' : ∀ y, co.toFun y = Ym.zero → bo.toFun (e.invMap.toFun y) = Xm.zero)
    (him' : ∀ d, ∃ d', bi.toFun d' = e.invMap.toFun (ci.toFun d)) :
    LinEquiv (HomologyMod bi bo) (HomologyMod ci co) where
  toMap := hmap bi bo ci co e.toMap hker him
  invMap := hmap ci co bi bo e.invMap hker' him'
  left_inv x := by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (e.left_inv _))
  right_inv x := by
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (Subtype.ext (e.right_inv _))

def prodL {V1 V0 W1 W0 : ModData k} (f : LinMap V1 V0) (g : LinMap W1 W0) :
    LinMap (prodMod V1 W1) (prodMod V0 W0) :=
  ⟨fun x => (f.toFun x.1, g.toFun x.2), fun a b => Prod.ext (f.map_add _ _) (g.map_add _ _),
    fun r a => Prod.ext (f.map_smul _ _) (g.map_smul _ _)⟩

variable {Z1 Z0 Zm : ModData k}

def prodH (bi : LinMap Y1 Y0) (bo : LinMap Y0 Ym) (ci : LinMap Z1 Z0) (co : LinMap Z0 Zm) :
    LinEquiv (HomologyMod (prodL bi ci) (prodL bo co))
      (prodMod (HomologyMod bi bo) (HomologyMod ci co)) where
  toMap :=
    { toFun := Quot.lift (fun z => (Quot.mk _ ⟨z.val.1, congrArg Prod.fst z.property⟩,
          Quot.mk _ ⟨z.val.2, congrArg Prod.snd z.property⟩))
        (fun z1 z2 ⟨d, hd⟩ => Prod.ext (Quot.sound ⟨d.1, congrArg Prod.fst hd⟩)
          (Quot.sound ⟨d.2, congrArg Prod.snd hd⟩))
      map_add := fun a b => by
        induction a using Quot.ind
        induction b using Quot.ind
        rfl
      map_smul := fun r a => by
        induction a using Quot.ind
        rfl }
  invMap :=
    { toFun := fun p => quotLift₂ (fun a b => Quot.mk (HomologyRel (prodL bi ci) (prodL bo co))
          ⟨(a.val, b.val), Prod.ext a.property b.property⟩)
        (fun a b₁ b₂ ⟨d, hd⟩ => Quot.sound ⟨(Y1.zero, d), Prod.ext (by
            show bi.toFun Y1.zero = Y0.add a.val (Y0.neg a.val)
            rw [lmap_zero, Y0.add_neg]) hd⟩)
        (fun a₁ a₂ b ⟨d, hd⟩ => Quot.sound ⟨(d, Z1.zero), Prod.ext hd (by
            show ci.toFun Z1.zero = Z0.add b.val (Z0.neg b.val)
            rw [lmap_zero, Z0.add_neg])⟩) p.1 p.2
      map_add := fun a b => by
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        induction a1 using Quot.ind
        induction a2 using Quot.ind
        induction b1 using Quot.ind
        induction b2 using Quot.ind
        rfl
      map_smul := fun r a => by
        obtain ⟨a1, a2⟩ := a
        induction a1 using Quot.ind
        induction a2 using Quot.ind
        rfl }
  left_inv x := by
    induction x using Quot.ind
    rfl
  right_inv p := by
    obtain ⟨a1, a2⟩ := p
    induction a1 using Quot.ind
    induction a2 using Quot.ind
    rfl

/-- exactness transported along equivalences -/
theorem exact_transport {M1 M2 M3 N1 N2 N3 : ModData k} {f : LinMap M1 M2} {g : LinMap M2 M3}
    (h : IsExactAt f g) (e1 : LinEquiv N1 M1) (e2 : LinEquiv M2 N2) (e3 : LinEquiv M3 N3) :
    IsExactAt (compL e2.toMap (compL f e1.toMap)) (compL e3.toMap (compL g e2.invMap)) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · show e3.toMap.toFun (g.toFun (e2.invMap.toFun (e2.toMap.toFun (f.toFun (e1.toMap.toFun x))))) = _
    rw [e2.left_inv, h.1, lmap_zero]
  · have hy' : g.toFun (e2.invMap.toFun y) = M3.zero := by
      have := congrArg e3.invMap.toFun hy
      change e3.invMap.toFun (e3.toMap.toFun (g.toFun (e2.invMap.toFun y))) = _ at this
      rw [e3.left_inv, lmap_zero] at this
      exact this
    obtain ⟨x, hx⟩ := h.2 _ hy'
    refine ⟨e1.invMap.toFun x, ?_⟩
    show e2.toMap.toFun (f.toFun (e1.toMap.toFun (e1.invMap.toFun x))) = y
    rw [e1.right_inv, hx, e2.right_inv]

noncomputable def linEquivOfBij {M N : ModData k} (f : LinMap M N) (hi : ∀ a b, f.toFun a = f.toFun b → a = b)
    (hs : ∀ y, ∃ x, f.toFun x = y) : LinEquiv M N := by
  classical
  let g : N.Carrier → M.Carrier := fun y => Classical.choose (hs y)
  have hg : ∀ y, f.toFun (g y) = y := fun y => Classical.choose_spec (hs y)
  exact
    { toMap := f
      invMap := ⟨g, fun a b => hi _ _ (by rw [f.map_add, hg, hg, hg]),
        fun r a => hi _ _ (by rw [f.map_smul, hg, hg])⟩
      left_inv := fun x => hi _ _ (hg _)
      right_inv := hg }

end HomAlg

-- Long exact sequence

section LES
variable {k : CommRingData}

def HX (X : ℕ → ModData k) (d : ∀ n, LinMap (X n) (X (n + 1))) : ℕ → ModData k
  | 0 => HomologyMod (zeroLinMap (zeroMod k) (X 0)) (d 0)
  | m + 1 => HomologyMod (d m) (d (m + 1))

variable (K Q P : ℕ → ModData k)
  (dK : ∀ n, LinMap (K n) (K (n + 1))) (dQ : ∀ n, LinMap (Q n) (Q (n + 1)))
  (dP : ∀ n, LinMap (P n) (P (n + 1)))
  (ι : ∀ n, LinMap (P n) (K n)) (π : ∀ n, LinMap (K n) (Q n))

structure SESData : Prop where
  inj : ∀ n u₁ u₂, (ι n).toFun u₁ = (ι n).toFun u₂ → u₁ = u₂
  surj : ∀ n w, ∃ v, (π n).toFun v = w
  exact : ∀ n, IsExactAt (ι n) (π n)
  comm_ι : ∀ n u, (dK n).toFun ((ι n).toFun u) = (ι (n + 1)).toFun ((dP n).toFun u)
  comm_π : ∀ n v, (π (n + 1)).toFun ((dK n).toFun v) = (dQ n).toFun ((π n).toFun v)
  ddK : ∀ n x, (dK (n + 1)).toFun ((dK n).toFun x) = (K (n + 2)).zero
  ddQ : ∀ n x, (dQ (n + 1)).toFun ((dQ n).toFun x) = (Q (n + 2)).zero
  ddP : ∀ n x, (dP (n + 1)).toFun ((dP n).toFun x) = (P (n + 2)).zero
  P0 : ∀ u : (P 0).Carrier, u = (P 0).zero

end LES

section LES2
variable {k : CommRingData} {K Q P : ℕ → ModData k}
  {dK : ∀ n, LinMap (K n) (K (n + 1))} {dQ : ∀ n, LinMap (Q n) (Q (n + 1))}
  {dP : ∀ n, LinMap (P n) (P (n + 1))}
  {ι : ∀ n, LinMap (P n) (K n)} {π : ∀ n, LinMap (K n) (Q n)}
  (S : SESData K Q P dK dQ dP ι π)
include S

theorem ses_inj0 (n : ℕ) (u : (P n).Carrier) (h : (ι n).toFun u = (K n).zero) : u = (P n).zero :=
  S.inj n _ _ (by rw [h, lmap_zero])

theorem ses_lift (n : ℕ) (z : (Q n).Carrier) (hz : (dQ n).toFun z = (Q (n + 1)).zero) :
    ∃ v u, (π n).toFun v = z ∧ (ι (n + 1)).toFun u = (dK n).toFun v := by
  obtain ⟨v, hv⟩ := S.surj n z
  obtain ⟨u, hu⟩ := (S.exact (n + 1)).2 ((dK n).toFun v) (by rw [S.comm_π, hv, hz])
  exact ⟨v, u, hv, hu⟩

theorem ses_cocycle (n : ℕ) (v : (K n).Carrier) (u : (P (n + 1)).Carrier)
    (hu : (ι (n + 1)).toFun u = (dK n).toFun v) : (dP (n + 1)).toFun u = (P (n + 2)).zero :=
  ses_inj0 S _ _ (by rw [← S.comm_ι, hu, S.ddK])

noncomputable def delta0 (n : ℕ) (z : { z : (Q n).Carrier // (dQ n).toFun z = (Q (n + 1)).zero }) :
    { u : (P (n + 1)).Carrier // (dP (n + 1)).toFun u = (P (n + 2)).zero } :=
  ⟨Classical.choose (Classical.choose_spec (ses_lift S n z.1 z.2)),
    ses_cocycle S n _ _ (Classical.choose_spec (Classical.choose_spec (ses_lift S n z.1 z.2))).2⟩

theorem delta0_char (n : ℕ) (z : { z : (Q n).Carrier // (dQ n).toFun z = (Q (n + 1)).zero })
    (v : (K n).Carrier) (u : (P (n + 1)).Carrier) (hv : (π n).toFun v = z.1)
    (hu : (ι (n + 1)).toFun u = (dK n).toFun v) :
    (Quot.mk (HomologyRel (dP n) (dP (n + 1))) (delta0 S n z) : (HomologyMod (dP n) (dP (n + 1))).Carrier) =
      Quot.mk _ ⟨u, ses_cocycle S n v u hu⟩ := by
  have h0 := Classical.choose_spec (Classical.choose_spec (ses_lift S n z.1 z.2))
  set v0 := Classical.choose (ses_lift S n z.1 z.2)
  set u0 := Classical.choose (Classical.choose_spec (ses_lift S n z.1 z.2))
  letI := grp (K n); letI := grp (Q n); letI := grp (P (n + 1)); letI := grp (K (n + 1))
  obtain ⟨t, ht⟩ := (S.exact n).2 ((K n).sub v0 v) (by rw [lmap_sub, h0.1, hv, gsub, sub_self]; rfl)
  refine hmk_eq t (S.inj _ _ _ ?_)
  rw [← S.comm_ι, ht, lmap_sub, lmap_sub]
  show (K (n + 1)).sub _ _ = (K (n + 1)).sub ((ι (n + 1)).toFun u0) _
  rw [h0.2, hu]

theorem delta0_wd (n : ℕ) (z₁ z₂ : { z : (Q n).Carrier // (dQ n).toFun z = (Q (n + 1)).zero })
    (w : (K n).Carrier) (hw : (π n).toFun w = (Q n).sub z₁.1 z₂.1) (hw2 : (dK n).toFun w = (K (n + 1)).zero) :
    (Quot.mk (HomologyRel (dP n) (dP (n + 1))) (delta0 S n z₁) : (HomologyMod (dP n) (dP (n + 1))).Carrier) =
      Quot.mk _ (delta0 S n z₂) := by
  obtain ⟨v, u, hv, hu⟩ := ses_lift S n z₁.1 z₁.2
  letI := grp (K n); letI := grp (Q n); letI := grp (K (n + 1))
  rw [delta0_char S n z₁ v u hv hu, delta0_char S n z₂ ((K n).sub v w) u]
  · rw [lmap_sub, hv, hw]; simp only [gsub]; abel
  · rw [hu, lmap_sub, hw2]; simp only [gsub, gzero]; abel

noncomputable def deltaH' (n : ℕ) {Y : ModData k} (bi : LinMap Y (Q n))
    (hbi : ∀ y, ∃ w, (π n).toFun w = bi.toFun y ∧ (dK n).toFun w = (K (n + 1)).zero) :
    LinMap (HomologyMod bi (dQ n)) (HomologyMod (dP n) (dP (n + 1))) where
  toFun := Quot.lift (fun z => Quot.mk _ (delta0 S n z)) (fun z₁ z₂ ⟨d, hd⟩ => by
    obtain ⟨w, hw1, hw2⟩ := hbi d
    exact delta0_wd S n z₁ z₂ w (hw1.trans hd) hw2)
  map_add a b := by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    obtain ⟨v₁, u₁, hv₁, hu₁⟩ := ses_lift S n a.1 a.2
    obtain ⟨v₂, u₂, hv₂, hu₂⟩ := ses_lift S n b.1 b.2
    show Quot.mk _ (delta0 S n ⟨(Q n).add a.1 b.1, _⟩) =
      (HomologyMod (dP n) (dP (n + 1))).add (Quot.mk _ (delta0 S n a)) (Quot.mk _ (delta0 S n b))
    rw [delta0_char S n a v₁ u₁ hv₁ hu₁, delta0_char S n b v₂ u₂ hv₂ hu₂,
      delta0_char S n _ ((K n).add v₁ v₂) ((P (n + 1)).add u₁ u₂)]
    · rfl
    · rw [(π n).map_add, hv₁, hv₂]
    · rw [(ι _).map_add, (dK n).map_add, hu₁, hu₂]
  map_smul r a := by
    induction a using Quot.ind with | _ a =>
    obtain ⟨v₁, u₁, hv₁, hu₁⟩ := ses_lift S n a.1 a.2
    show Quot.mk _ (delta0 S n ⟨(Q n).smul r a.1, _⟩) =
      (HomologyMod (dP n) (dP (n + 1))).smul r (Quot.mk _ (delta0 S n a))
    rw [delta0_char S n a v₁ u₁ hv₁ hu₁,
      delta0_char S n _ ((K n).smul r v₁) ((P (n + 1)).smul r u₁)]
    · rfl
    · rw [(π n).map_smul, hv₁]
    · rw [(ι _).map_smul, (dK n).map_smul, hu₁]

def piH' (n : ℕ) {Y Y' : ModData k} (bi : LinMap Y (K n)) (ci : LinMap Y' (Q n))
    (him : ∀ d, ∃ d', ci.toFun d' = (π n).toFun (bi.toFun d)) :
    LinMap (HomologyMod bi (dK n)) (HomologyMod ci (dQ n)) :=
  hmap _ _ _ _ (π n) (fun x hx => by rw [← S.comm_π, hx, lmap_zero]) him

def jH (n : ℕ) : LinMap (HomologyMod (dP n) (dP (n + 1))) (HomologyMod (dK n) (dK (n + 1))) :=
  hmap _ _ _ _ (ι (n + 1)) (fun u hu => by rw [S.comm_ι, hu, lmap_zero])
    (fun d => ⟨(ι n).toFun d, S.comm_ι n d⟩)

theorem exact_Q (n : ℕ) {Y Y' : ModData k} (bi : LinMap Y (K n)) (ci : LinMap Y' (Q n))
    (him : ∀ d, ∃ d', ci.toFun d' = (π n).toFun (bi.toFun d))
    (hbi : ∀ y, ∃ w, (π n).toFun w = ci.toFun y ∧ (dK n).toFun w = (K (n + 1)).zero) :
    IsExactAt (piH' S n bi ci him) (deltaH' S n ci hbi) := by
  letI := grp (K n); letI := grp (Q n); letI := grp (P (n + 1)); letI := grp (K (n + 1))
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · induction x using Quot.ind with | _ x =>
    show Quot.mk _ (delta0 S n _) = _
    rw [delta0_char S n _ x.1 (P (n + 1)).zero rfl (by rw [lmap_zero, x.2])]
    rfl
  · induction y using Quot.ind with | _ z =>
    obtain ⟨v, u, hv, hu⟩ := ses_lift S n z.1 z.2
    have hy' : Quot.mk _ (delta0 S n z) = _ := hy
    rw [delta0_char S n z v u hv hu, hzero_eq] at hy'
    obtain ⟨t, ht⟩ := hrel_of_eq hy'
    have hc : (dK n).toFun ((K n).sub v ((ι n).toFun t)) = (K (n + 1)).zero := by
      rw [lmap_sub, S.comm_ι, ht, ← hu, lmap_sub]
      simp only [gsub, gzero, lmap_zero]
      rw [← gzero, lmap_zero, gzero]; abel
    refine ⟨Quot.mk _ ⟨_, hc⟩, ?_⟩
    show Quot.mk _ _ = _
    congr 1
    apply Subtype.ext
    show (π n).toFun ((K n).sub v ((ι n).toFun t)) = z.1
    rw [lmap_sub, hv, (S.exact n).1, msub_zero]

theorem exact_P (n : ℕ) {Y : ModData k} (ci : LinMap Y (Q n))
    (hbi : ∀ y, ∃ w, (π n).toFun w = ci.toFun y ∧ (dK n).toFun w = (K (n + 1)).zero) :
    IsExactAt (deltaH' S n ci hbi) (jH S n) := by
  letI := grp (K n); letI := grp (Q n); letI := grp (P (n + 1)); letI := grp (K (n + 1))
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · induction x using Quot.ind with | _ z =>
    obtain ⟨v, u, hv, hu⟩ := ses_lift S n z.1 z.2
    show (jH S n).toFun (Quot.mk _ (delta0 S n z)) = _
    rw [delta0_char S n z v u hv hu]
    exact hmk_eq v (by show _ = (K (n + 1)).sub ((ι (n + 1)).toFun u) (K (n + 1)).zero; rw [msub_zero, hu])
  · induction y using Quot.ind with | _ u =>
    have hy' : Quot.mk _ _ = _ := hy
    rw [hzero_eq] at hy'
    obtain ⟨v, hv⟩ := hrel_of_eq hy'
    have hv' : (dK n).toFun v = (ι (n + 1)).toFun u.1 := by
      rw [hv]; exact msub_zero _ _
    have hz : (dQ n).toFun ((π n).toFun v) = (Q (n + 1)).zero := by
      rw [← S.comm_π, hv', (S.exact _).1]
    refine ⟨Quot.mk _ ⟨_, hz⟩, ?_⟩
    show Quot.mk _ (delta0 S n _) = _
    rw [delta0_char S n _ v u.1 rfl hv'.symm]

theorem exact_K (n : ℕ) :
    IsExactAt (jH S n) (piH' S (n + 1) (dK n) (dQ n) (fun d => ⟨(π n).toFun d, (S.comm_π n d).symm⟩)) := by
  letI := grp (K (n + 1)); letI := grp (Q (n + 1)); letI := grp (P (n + 1)); letI := grp (K (n + 2))
  letI := grp (P (n + 2)); letI := grp (K n)
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · induction x using Quot.ind with | _ u =>
    show Quot.mk _ _ = _
    congr 1; apply Subtype.ext; exact (S.exact _).1 _
  · induction y using Quot.ind with | _ v =>
    have hy' : Quot.mk _ _ = _ := hy
    rw [hzero_eq] at hy'
    obtain ⟨e, he⟩ := hrel_of_eq hy'
    obtain ⟨e', he'⟩ := S.surj n e
    have hw : (π (n + 1)).toFun ((K (n + 1)).sub v.1 ((dK n).toFun e')) = (Q (n + 1)).zero := by
      rw [lmap_sub, S.comm_π, he', he]
      show (Q (n + 1)).sub _ ((Q (n + 1)).sub _ (Q (n + 1)).zero) = _
      simp only [gsub, gzero]; abel
    obtain ⟨u, hu⟩ := (S.exact _).2 _ hw
    have hc : (dP (n + 1)).toFun u = (P (n + 2)).zero := by
      apply ses_inj0 S
      rw [← S.comm_ι, hu, lmap_sub, v.2, S.ddK]
      simp only [gsub, gzero, sub_self]
    refine ⟨Quot.mk _ ⟨u, hc⟩, ?_⟩
    show Quot.mk _ _ = _
    refine hmk_eq ((K n).neg e') ?_
    show _ = (K (n + 1)).sub ((ι (n + 1)).toFun u) v.1
    rw [hu, lmap_neg]
    simp only [gsub, gneg]; abel

theorem piH0_inj (him : ∀ d, ∃ d', (zeroLinMap (zeroMod k) (Q 0)).toFun d' =
      (π 0).toFun ((zeroLinMap (zeroMod k) (K 0)).toFun d)) (x₁ x₂ : _)
    (h : (piH' S 0 (zeroLinMap (zeroMod k) (K 0)) (zeroLinMap (zeroMod k) (Q 0)) him).toFun x₁ =
      (piH' S 0 (zeroLinMap (zeroMod k) (K 0)) (zeroLinMap (zeroMod k) (Q 0)) him).toFun x₂) : x₁ = x₂ := by
  induction x₁ using Quot.ind with | _ v₁ =>
  induction x₂ using Quot.ind with | _ v₂ =>
  obtain ⟨_, hd⟩ := hrel_of_eq h
  have h1 : (π 0).toFun ((K 0).sub v₁.1 v₂.1) = (Q 0).zero := by rw [lmap_sub]; exact hd.symm
  obtain ⟨t, ht⟩ := (S.exact 0).2 _ h1
  rw [S.P0 t, lmap_zero] at ht
  exact hmk_eq () ht

end LES2
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section ChainSideA
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

def incEA {n : Nat} : ChainExpr A (diagBimodule A) n → ChainExpr (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  | .zero => .zero
  | .gen a m f => .gen (fun i => Sum.inl (a i)) m f
  | .add a b => .add (incEA a) (incEA b)
  | .neg a => .neg (incEA a)
  | .smul r a => .smul r (incEA a)

theorem incEA_rel {n : Nat} {e₁ e₂ : ChainExpr A (diagBimodule A) n}
    (h : ChainRel A (diagBimodule A) n e₁ e₂) :
    ChainRel (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n (incEA A B φ e₁) (incEA A B φ e₂) := by
  induction h with
  | add_assoc a b c => exact .add_assoc _ _ _
  | add_comm a b => exact .add_comm _ _
  | zero_add a => exact .zero_add _
  | add_neg a => exact .add_neg _
  | smul_add r a b => exact .smul_add _ _ _
  | add_smul r s a => exact .add_smul _ _ _
  | mul_smul r s a => exact .mul_smul _ _ _
  | one_smul a => exact .one_smul _
  | cong_add_left b _ ih => exact .cong_add_left _ ih
  | cong_add_right a _ ih => exact .cong_add_right _ ih
  | cong_neg _ ih => exact .cong_neg ih
  | cong_smul r _ ih => exact .cong_smul _ ih
  | gen_add_m x m₁ m₂ f => exact .gen_add_m _ _ _ _
  | gen_smul_m x r m f => exact .gen_smul_m _ _ _ _
  | gen_add_f x m f j v₁ v₂ => exact .gen_add_f _ _ _ _ _ _
  | gen_smul_f x m f j r v => exact .gen_smul_f _ _ _ _ _ _

def incA (n : Nat) : LinMap (HHChain A (diagBimodule A) n) (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) where
  toFun := Quot.lift (fun e => Quot.mk _ (incEA A B φ e)) (fun _ _ h => Quot.sound (incEA_rel A B φ h))
  map_add a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_smul r a := by
    induction a using Quot.ind
    rfl

def projAuxA {n : Nat} : (x : Fin (n + 1) → Sum A.Obj B.Obj) → (a : Fin (n + 1) → A.Obj) →
    x = (fun i => Sum.inl (a i)) →
    ((diagBimodule (gluedCat A B φ)).hom (x (Fin.last n)) (x 0)).Carrier →
    ((i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) →
    (HHChain A (diagBimodule A) n).Carrier
  | _, a, rfl, m, f => Quot.mk _ (ChainExpr.gen a m f)

theorem projAuxA_eq {n : Nat} (a a' : Fin (n + 1) → A.Obj)
    (h : (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) = fun i => Sum.inl (a' i))
    (m : (A.hom (a (Fin.last n)) (a 0)).Carrier)
    (f : (i : Fin n) → (A.hom (a i.castSucc) (a i.succ)).Carrier) :
    projAuxA A B φ _ a' h m f = Quot.mk _ (ChainExpr.gen a m f) := by
  have : a = a' := funext fun i => Sum.inl.inj (congrFun h i)
  subst this
  rfl

open Classical in
noncomputable def genProjA {n : Nat} (x : Fin (n + 1) → Sum A.Obj B.Obj)
    (m : ((diagBimodule (gluedCat A B φ)).hom (x (Fin.last n)) (x 0)).Carrier)
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    (HHChain A (diagBimodule A) n).Carrier :=
  if h : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i) then
    projAuxA A B φ x (Classical.choose h) (Classical.choose_spec h) m f
  else (HHChain A (diagBimodule A) n).zero

theorem genProjA_in {n : Nat} (a : Fin (n + 1) → A.Obj)
    (m : (A.hom (a (Fin.last n)) (a 0)).Carrier)
    (f : (i : Fin n) → (A.hom (a i.castSucc) (a i.succ)).Carrier) :
    genProjA A B φ (fun i => Sum.inl (a i)) m f = Quot.mk _ (ChainExpr.gen a m f) := by
  have h : ∃ a' : Fin (n + 1) → A.Obj, (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) = fun i => Sum.inl (a' i) :=
    ⟨a, rfl⟩
  unfold genProjA
  rw [dif_pos h]
  exact projAuxA_eq A B φ a _ _ m f

theorem genProjA_out {n : Nat} (x : Fin (n + 1) → Sum A.Obj B.Obj)
    (hx : ¬ ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i))
    (m : ((diagBimodule (gluedCat A B φ)).hom (x (Fin.last n)) (x 0)).Carrier)
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    genProjA A B φ x m f = (HHChain A (diagBimodule A) n).zero := by
  unfold genProjA
  rw [dif_neg hx]

noncomputable def projEA {n : Nat} : ChainExpr (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n →
    (HHChain A (diagBimodule A) n).Carrier
  | .zero => (HHChain A (diagBimodule A) n).zero
  | .gen x m f => genProjA A B φ x m f
  | .add a b => (HHChain A (diagBimodule A) n).add (projEA a) (projEA b)
  | .neg a => (HHChain A (diagBimodule A) n).neg (projEA a)
  | .smul r a => (HHChain A (diagBimodule A) n).smul r (projEA a)

theorem projEA_rel {n : Nat} {e₁ e₂ : ChainExpr (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n}
    (h : ChainRel (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n e₁ e₂) :
    projEA A B φ e₁ = projEA A B φ e₂ := by
  let H := HHChain A (diagBimodule A) n
  induction h with
  | add_assoc a b c => exact H.add_assoc _ _ _
  | add_comm a b => exact H.add_comm _ _
  | zero_add a => exact H.zero_add _
  | add_neg a => exact H.add_neg _
  | smul_add r a b => exact H.smul_add _ _ _
  | add_smul r s a => exact H.add_smul _ _ _
  | mul_smul r s a => exact H.mul_smul _ _ _
  | one_smul a => exact H.one_smul _
  | cong_add_left b _ ih => simp only [projEA, ih]
  | cong_add_right a _ ih => simp only [projEA, ih]
  | cong_neg _ ih => simp only [projEA, ih]
  | cong_smul r _ ih => simp only [projEA, ih]
  | gen_add_m x m₁ m₂ f =>
    show genProjA A B φ _ _ _ = H.add (genProjA A B φ _ _ _) (genProjA A B φ _ _ _)
    by_cases hx : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i)
    · obtain ⟨a, rfl⟩ := hx
      erw [genProjA_in, genProjA_in, genProjA_in]
      exact Quot.sound (ChainRel.gen_add_m _ _ _ _)
    · rw [genProjA_out _ _ _ _ hx, genProjA_out _ _ _ _ hx, genProjA_out _ _ _ _ hx, H.zero_add]
  | gen_smul_m x r m f =>
    show genProjA A B φ _ _ _ = H.smul r (genProjA A B φ _ _ _)
    by_cases hx : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i)
    · obtain ⟨a, rfl⟩ := hx
      erw [genProjA_in, genProjA_in]
      exact Quot.sound (ChainRel.gen_smul_m _ _ _ _)
    · rw [genProjA_out _ _ _ _ hx, genProjA_out _ _ _ _ hx, msmul_zero]
  | gen_add_f x m f j v₁ v₂ =>
    show genProjA A B φ _ _ _ = H.add (genProjA A B φ _ _ _) (genProjA A B φ _ _ _)
    by_cases hx : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i)
    · obtain ⟨a, rfl⟩ := hx
      erw [genProjA_in, genProjA_in, genProjA_in]
      exact Quot.sound (ChainRel.gen_add_f (C := A) _ _ _ _ _ _)
    · rw [genProjA_out _ _ _ _ hx, genProjA_out _ _ _ _ hx, genProjA_out _ _ _ _ hx, H.zero_add]
  | gen_smul_f x m f j r v =>
    show genProjA A B φ _ _ _ = H.smul r (genProjA A B φ _ _ _)
    by_cases hx : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i)
    · obtain ⟨a, rfl⟩ := hx
      erw [genProjA_in, genProjA_in]
      exact Quot.sound (ChainRel.gen_smul_f (C := A) _ _ _ _ _ _)
    · rw [genProjA_out _ _ _ _ hx, genProjA_out _ _ _ _ hx, msmul_zero]

noncomputable def projA (n : Nat) : LinMap (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
    (HHChain A (diagBimodule A) n) where
  toFun := Quot.lift (projEA A B φ) (fun _ _ h => projEA_rel A B φ h)
  map_add a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_smul r a := by
    induction a using Quot.ind
    rfl

theorem projA_incA {n : Nat} (u : (HHChain A (diagBimodule A) n).Carrier) :
    (projA A B φ n).toFun ((incA A B φ n).toFun u) = u := by
  induction u using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | gen a m f => exact genProjA_in A B φ a m f
  | add a b iha ihb =>
    have h1 : projEA A B φ (incEA A B φ a) = Quot.mk _ a := iha
    have h2 : projEA A B φ (incEA A B φ b) = Quot.mk _ b := ihb
    show (HHChain A (diagBimodule A) n).add (projEA A B φ (incEA A B φ a)) (projEA A B φ (incEA A B φ b)) = _
    rw [h1, h2]; rfl
  | neg a iha =>
    have h1 : projEA A B φ (incEA A B φ a) = Quot.mk _ a := iha
    show (HHChain A (diagBimodule A) n).neg (projEA A B φ (incEA A B φ a)) = _
    rw [h1]; rfl
  | smul r a iha =>
    have h1 : projEA A B φ (incEA A B φ a) = Quot.mk _ a := iha
    show (HHChain A (diagBimodule A) n).smul r (projEA A B φ (incEA A B φ a)) = _
    rw [h1]; rfl

theorem castBi_inl {p₁ p₂ q₁ q₂ : A.Obj}
    (hx : (Sum.inl p₁ : Sum A.Obj B.Obj) = Sum.inl p₂) (hy : (Sum.inl q₁ : Sum A.Obj B.Obj) = Sum.inl q₂)
    (v : (A.hom p₁ q₁).Carrier) :
    castBi (fun s t => ((gluedCat A B φ).hom s t).Carrier) hx hy v =
      castBi (fun s t => (A.hom s t).Carrier) (Sum.inl.inj hx) (Sum.inl.inj hy) v := by
  obtain rfl := Sum.inl.inj hx
  obtain rfl := Sum.inl.inj hy
  rfl

theorem incA_bdry (n : Nat) (u : (HHChain A (diagBimodule A) (n + 1)).Carrier) :
    (bmap (diagBimodule (gluedCat A B φ)) n).toFun ((incA A B φ (n + 1)).toFun u) =
      (incA A B φ n).toFun ((bmap (diagBimodule A) n).toFun u) := by
  induction u using Quot.ind with | _ e =>
  induction e with
  | zero => exact (lmap_zero _).trans (lmap_zero _).symm
  | gen a m f =>
    show chainBoundaryGen _ _ n _ _ _ = (incA A B φ n).toFun (chainBoundaryGen _ _ n a m f)
    simp only [chainBoundaryGen]
    rw [(incA A B φ n).map_add, (incA A B φ n).map_add]
    erw [lmap_finSum_sign, lmap_signSmul]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
    congr 1
    funext j
    congr 1
    erw [chainFaceInner_eq, chainFaceInner_eq]
    have hm : castBi (MF (diagBimodule (gluedCat A B φ))) (innerYlast (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) j)
        (innerY0 (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) j) m =
        castBi (MF (diagBimodule A)) (innerYlast a j) (innerY0 a j) m := castBi_inl A B φ _ _ m
    have hf : innerF (gluedCat A B φ) (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) f j = innerF A a f j := by
      funext i
      unfold innerF
      split_ifs <;> exact castBi_inl A B φ _ _ _
    erw [hm, hf]
    rfl
  | add a b iha ihb =>
    have e : (Quot.mk _ (ChainExpr.add a b) : (HHChain A (diagBimodule A) (n + 1)).Carrier) =
      (HHChain A (diagBimodule A) (n + 1)).add (Quot.mk _ a) (Quot.mk _ b) := rfl
    rw [e]; erw [(incA A B φ (n + 1)).map_add, (bmap _ n).map_add, (bmap _ n).map_add, (incA A B φ n).map_add]
    erw [iha, ihb]
  | neg a iha =>
    have e : (Quot.mk _ (ChainExpr.neg a) : (HHChain A (diagBimodule A) (n + 1)).Carrier) =
      (HHChain A (diagBimodule A) (n + 1)).neg (Quot.mk _ a) := rfl
    rw [e]; erw [lmap_neg, lmap_neg, lmap_neg]
    exact congrArg _ iha
  | smul r a iha =>
    have e : (Quot.mk _ (ChainExpr.smul r a) : (HHChain A (diagBimodule A) (n + 1)).Carrier) =
      (HHChain A (diagBimodule A) (n + 1)).smul r (Quot.mk _ a) := rfl
    rw [e]; erw [(incA A B φ (n + 1)).map_smul, (bmap _ n).map_smul, (bmap _ n).map_smul, (incA A B φ n).map_smul]
    erw [iha]

end ChainSideA

section ChainSideB
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

def incEB {n : Nat} : ChainExpr B (diagBimodule B) n → ChainExpr (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  | .zero => .zero
  | .gen a m f => .gen (fun i => Sum.inr (a i)) m f
  | .add a b => .add (incEB a) (incEB b)
  | .neg a => .neg (incEB a)
  | .smul r a => .smul r (incEB a)

theorem incEB_rel {n : Nat} {e₁ e₂ : ChainExpr B (diagBimodule B) n}
    (h : ChainRel B (diagBimodule B) n e₁ e₂) :
    ChainRel (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n (incEB A B φ e₁) (incEB A B φ e₂) := by
  induction h with
  | add_assoc a b c => exact .add_assoc _ _ _
  | add_comm a b => exact .add_comm _ _
  | zero_add a => exact .zero_add _
  | add_neg a => exact .add_neg _
  | smul_add r a b => exact .smul_add _ _ _
  | add_smul r s a => exact .add_smul _ _ _
  | mul_smul r s a => exact .mul_smul _ _ _
  | one_smul a => exact .one_smul _
  | cong_add_left b _ ih => exact .cong_add_left _ ih
  | cong_add_right a _ ih => exact .cong_add_right _ ih
  | cong_neg _ ih => exact .cong_neg ih
  | cong_smul r _ ih => exact .cong_smul _ ih
  | gen_add_m x m₁ m₂ f => exact .gen_add_m _ _ _ _
  | gen_smul_m x r m f => exact .gen_smul_m _ _ _ _
  | gen_add_f x m f j v₁ v₂ => exact .gen_add_f _ _ _ _ _ _
  | gen_smul_f x m f j r v => exact .gen_smul_f _ _ _ _ _ _

def incB (n : Nat) : LinMap (HHChain B (diagBimodule B) n) (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) where
  toFun := Quot.lift (fun e => Quot.mk _ (incEB A B φ e)) (fun _ _ h => Quot.sound (incEB_rel A B φ h))
  map_add a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_smul r a := by
    induction a using Quot.ind
    rfl

def projAuxB {n : Nat} : (x : Fin (n + 1) → Sum A.Obj B.Obj) → (a : Fin (n + 1) → B.Obj) →
    x = (fun i => Sum.inr (a i)) →
    ((diagBimodule (gluedCat A B φ)).hom (x (Fin.last n)) (x 0)).Carrier →
    ((i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) →
    (HHChain B (diagBimodule B) n).Carrier
  | _, a, rfl, m, f => Quot.mk _ (ChainExpr.gen a m f)

theorem projAuxB_eq {n : Nat} (a a' : Fin (n + 1) → B.Obj)
    (h : (fun i => (Sum.inr (a i) : Sum A.Obj B.Obj)) = fun i => Sum.inr (a' i))
    (m : (B.hom (a (Fin.last n)) (a 0)).Carrier)
    (f : (i : Fin n) → (B.hom (a i.castSucc) (a i.succ)).Carrier) :
    projAuxB A B φ _ a' h m f = Quot.mk _ (ChainExpr.gen a m f) := by
  have : a = a' := funext fun i => Sum.inr.inj (congrFun h i)
  subst this
  rfl

open Classical in
noncomputable def genProjB {n : Nat} (x : Fin (n + 1) → Sum A.Obj B.Obj)
    (m : ((diagBimodule (gluedCat A B φ)).hom (x (Fin.last n)) (x 0)).Carrier)
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    (HHChain B (diagBimodule B) n).Carrier :=
  if h : ∃ a : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (a i) then
    projAuxB A B φ x (Classical.choose h) (Classical.choose_spec h) m f
  else (HHChain B (diagBimodule B) n).zero

theorem genProjB_in {n : Nat} (a : Fin (n + 1) → B.Obj)
    (m : (B.hom (a (Fin.last n)) (a 0)).Carrier)
    (f : (i : Fin n) → (B.hom (a i.castSucc) (a i.succ)).Carrier) :
    genProjB A B φ (fun i => Sum.inr (a i)) m f = Quot.mk _ (ChainExpr.gen a m f) := by
  have h : ∃ a' : Fin (n + 1) → B.Obj, (fun i => (Sum.inr (a i) : Sum A.Obj B.Obj)) = fun i => Sum.inr (a' i) :=
    ⟨a, rfl⟩
  unfold genProjB
  rw [dif_pos h]
  exact projAuxB_eq A B φ a _ _ m f

theorem genProjB_out {n : Nat} (x : Fin (n + 1) → Sum A.Obj B.Obj)
    (hx : ¬ ∃ a : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (a i))
    (m : ((diagBimodule (gluedCat A B φ)).hom (x (Fin.last n)) (x 0)).Carrier)
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    genProjB A B φ x m f = (HHChain B (diagBimodule B) n).zero := by
  unfold genProjB
  rw [dif_neg hx]

noncomputable def projEB {n : Nat} : ChainExpr (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n →
    (HHChain B (diagBimodule B) n).Carrier
  | .zero => (HHChain B (diagBimodule B) n).zero
  | .gen x m f => genProjB A B φ x m f
  | .add a b => (HHChain B (diagBimodule B) n).add (projEB a) (projEB b)
  | .neg a => (HHChain B (diagBimodule B) n).neg (projEB a)
  | .smul r a => (HHChain B (diagBimodule B) n).smul r (projEB a)

theorem projEB_rel {n : Nat} {e₁ e₂ : ChainExpr (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n}
    (h : ChainRel (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n e₁ e₂) :
    projEB A B φ e₁ = projEB A B φ e₂ := by
  let H := HHChain B (diagBimodule B) n
  induction h with
  | add_assoc a b c => exact H.add_assoc _ _ _
  | add_comm a b => exact H.add_comm _ _
  | zero_add a => exact H.zero_add _
  | add_neg a => exact H.add_neg _
  | smul_add r a b => exact H.smul_add _ _ _
  | add_smul r s a => exact H.add_smul _ _ _
  | mul_smul r s a => exact H.mul_smul _ _ _
  | one_smul a => exact H.one_smul _
  | cong_add_left b _ ih => simp only [projEB, ih]
  | cong_add_right a _ ih => simp only [projEB, ih]
  | cong_neg _ ih => simp only [projEB, ih]
  | cong_smul r _ ih => simp only [projEB, ih]
  | gen_add_m x m₁ m₂ f =>
    show genProjB A B φ _ _ _ = H.add (genProjB A B φ _ _ _) (genProjB A B φ _ _ _)
    by_cases hx : ∃ a : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (a i)
    · obtain ⟨a, rfl⟩ := hx
      erw [genProjB_in, genProjB_in, genProjB_in]
      exact Quot.sound (ChainRel.gen_add_m _ _ _ _)
    · rw [genProjB_out _ _ _ _ hx, genProjB_out _ _ _ _ hx, genProjB_out _ _ _ _ hx, H.zero_add]
  | gen_smul_m x r m f =>
    show genProjB A B φ _ _ _ = H.smul r (genProjB A B φ _ _ _)
    by_cases hx : ∃ a : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (a i)
    · obtain ⟨a, rfl⟩ := hx
      erw [genProjB_in, genProjB_in]
      exact Quot.sound (ChainRel.gen_smul_m _ _ _ _)
    · rw [genProjB_out _ _ _ _ hx, genProjB_out _ _ _ _ hx, msmul_zero]
  | gen_add_f x m f j v₁ v₂ =>
    show genProjB A B φ _ _ _ = H.add (genProjB A B φ _ _ _) (genProjB A B φ _ _ _)
    by_cases hx : ∃ a : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (a i)
    · obtain ⟨a, rfl⟩ := hx
      erw [genProjB_in, genProjB_in, genProjB_in]
      exact Quot.sound (ChainRel.gen_add_f (C := B) _ _ _ _ _ _)
    · rw [genProjB_out _ _ _ _ hx, genProjB_out _ _ _ _ hx, genProjB_out _ _ _ _ hx, H.zero_add]
  | gen_smul_f x m f j r v =>
    show genProjB A B φ _ _ _ = H.smul r (genProjB A B φ _ _ _)
    by_cases hx : ∃ a : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (a i)
    · obtain ⟨a, rfl⟩ := hx
      erw [genProjB_in, genProjB_in]
      exact Quot.sound (ChainRel.gen_smul_f (C := B) _ _ _ _ _ _)
    · rw [genProjB_out _ _ _ _ hx, genProjB_out _ _ _ _ hx, msmul_zero]

noncomputable def projB (n : Nat) : LinMap (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
    (HHChain B (diagBimodule B) n) where
  toFun := Quot.lift (projEB A B φ) (fun _ _ h => projEB_rel A B φ h)
  map_add a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_smul r a := by
    induction a using Quot.ind
    rfl

theorem projB_incB {n : Nat} (u : (HHChain B (diagBimodule B) n).Carrier) :
    (projB A B φ n).toFun ((incB A B φ n).toFun u) = u := by
  induction u using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | gen a m f => exact genProjB_in A B φ a m f
  | add a b iha ihb =>
    have h1 : projEB A B φ (incEB A B φ a) = Quot.mk _ a := iha
    have h2 : projEB A B φ (incEB A B φ b) = Quot.mk _ b := ihb
    show (HHChain B (diagBimodule B) n).add (projEB A B φ (incEB A B φ a)) (projEB A B φ (incEB A B φ b)) = _
    rw [h1, h2]; rfl
  | neg a iha =>
    have h1 : projEB A B φ (incEB A B φ a) = Quot.mk _ a := iha
    show (HHChain B (diagBimodule B) n).neg (projEB A B φ (incEB A B φ a)) = _
    rw [h1]; rfl
  | smul r a iha =>
    have h1 : projEB A B φ (incEB A B φ a) = Quot.mk _ a := iha
    show (HHChain B (diagBimodule B) n).smul r (projEB A B φ (incEB A B φ a)) = _
    rw [h1]; rfl

theorem castBi_inr {p₁ p₂ q₁ q₂ : B.Obj}
    (hx : (Sum.inr p₁ : Sum A.Obj B.Obj) = Sum.inr p₂) (hy : (Sum.inr q₁ : Sum A.Obj B.Obj) = Sum.inr q₂)
    (v : (B.hom p₁ q₁).Carrier) :
    castBi (fun s t => ((gluedCat A B φ).hom s t).Carrier) hx hy v =
      castBi (fun s t => (B.hom s t).Carrier) (Sum.inr.inj hx) (Sum.inr.inj hy) v := by
  obtain rfl := Sum.inr.inj hx
  obtain rfl := Sum.inr.inj hy
  rfl

theorem incB_bdry (n : Nat) (u : (HHChain B (diagBimodule B) (n + 1)).Carrier) :
    (bmap (diagBimodule (gluedCat A B φ)) n).toFun ((incB A B φ (n + 1)).toFun u) =
      (incB A B φ n).toFun ((bmap (diagBimodule B) n).toFun u) := by
  induction u using Quot.ind with | _ e =>
  induction e with
  | zero => exact (lmap_zero _).trans (lmap_zero _).symm
  | gen a m f =>
    show chainBoundaryGen _ _ n _ _ _ = (incB A B φ n).toFun (chainBoundaryGen _ _ n a m f)
    simp only [chainBoundaryGen]
    rw [(incB A B φ n).map_add, (incB A B φ n).map_add]
    erw [lmap_finSum_sign, lmap_signSmul]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
    congr 1
    funext j
    congr 1
    erw [chainFaceInner_eq, chainFaceInner_eq]
    have hm : castBi (MF (diagBimodule (gluedCat A B φ))) (innerYlast (fun i => (Sum.inr (a i) : Sum A.Obj B.Obj)) j)
        (innerY0 (fun i => (Sum.inr (a i) : Sum A.Obj B.Obj)) j) m =
        castBi (MF (diagBimodule B)) (innerYlast a j) (innerY0 a j) m := castBi_inr A B φ _ _ m
    have hf : innerF (gluedCat A B φ) (fun i => (Sum.inr (a i) : Sum A.Obj B.Obj)) f j = innerF B a f j := by
      funext i
      unfold innerF
      split_ifs <;> exact castBi_inr A B φ _ _ _
    erw [hm, hf]
    rfl
  | add a b iha ihb =>
    have e : (Quot.mk _ (ChainExpr.add a b) : (HHChain B (diagBimodule B) (n + 1)).Carrier) =
      (HHChain B (diagBimodule B) (n + 1)).add (Quot.mk _ a) (Quot.mk _ b) := rfl
    rw [e]; erw [(incB A B φ (n + 1)).map_add, (bmap _ n).map_add, (bmap _ n).map_add, (incB A B φ n).map_add]
    erw [iha, ihb]
  | neg a iha =>
    have e : (Quot.mk _ (ChainExpr.neg a) : (HHChain B (diagBimodule B) (n + 1)).Carrier) =
      (HHChain B (diagBimodule B) (n + 1)).neg (Quot.mk _ a) := rfl
    rw [e]; erw [lmap_neg, lmap_neg, lmap_neg]
    exact congrArg _ iha
  | smul r a iha =>
    have e : (Quot.mk _ (ChainExpr.smul r a) : (HHChain B (diagBimodule B) (n + 1)).Carrier) =
      (HHChain B (diagBimodule B) (n + 1)).smul r (Quot.mk _ a) := rfl
    rw [e]; erw [(incB A B φ (n + 1)).map_smul, (bmap _ n).map_smul, (bmap _ n).map_smul, (incB A B φ n).map_smul]
    erw [iha]

end ChainSideB

section ChainIso
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

theorem projB_incA {n : Nat} (u : (HHChain A (diagBimodule A) n).Carrier) :
    (projB A B φ n).toFun ((incA A B φ n).toFun u) = (HHChain B (diagBimodule B) n).zero := by
  let H := HHChain B (diagBimodule B) n
  induction u using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | gen a m f =>
    apply genProjB_out
    rintro ⟨b, hb⟩
    exact Sum.inl_ne_inr (congrFun hb 0)
  | add a b iha ihb =>
    have h1 : projEB A B φ (incEA A B φ a) = H.zero := iha
    have h2 : projEB A B φ (incEA A B φ b) = H.zero := ihb
    show H.add (projEB A B φ (incEA A B φ a)) (projEB A B φ (incEA A B φ b)) = _
    rw [h1, h2, H.zero_add]
  | neg a iha =>
    have h1 : projEB A B φ (incEA A B φ a) = H.zero := iha
    show H.neg (projEB A B φ (incEA A B φ a)) = _
    rw [h1]; letI := grp H; rw [gneg, gzero, neg_zero]
  | smul r a iha =>
    have h1 : projEB A B φ (incEA A B φ a) = H.zero := iha
    show H.smul r (projEB A B φ (incEA A B φ a)) = _
    rw [h1, msmul_zero]

theorem projA_incB {n : Nat} (u : (HHChain B (diagBimodule B) n).Carrier) :
    (projA A B φ n).toFun ((incB A B φ n).toFun u) = (HHChain A (diagBimodule A) n).zero := by
  let H := HHChain A (diagBimodule A) n
  induction u using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | gen a m f =>
    apply genProjA_out
    rintro ⟨b, hb⟩
    exact Sum.inl_ne_inr (congrFun hb 0).symm
  | add a b iha ihb =>
    have h1 : projEA A B φ (incEB A B φ a) = H.zero := iha
    have h2 : projEA A B φ (incEB A B φ b) = H.zero := ihb
    show H.add (projEA A B φ (incEB A B φ a)) (projEA A B φ (incEB A B φ b)) = _
    rw [h1, h2, H.zero_add]
  | neg a iha =>
    have h1 : projEA A B φ (incEB A B φ a) = H.zero := iha
    show H.neg (projEA A B φ (incEB A B φ a)) = _
    rw [h1]; letI := grp H; rw [gneg, gzero, neg_zero]
  | smul r a iha =>
    have h1 : projEA A B φ (incEB A B φ a) = H.zero := iha
    show H.smul r (projEA A B φ (incEB A B φ a)) = _
    rw [h1, msmul_zero]

theorem exists_switch2 {α β : Type} (n : Nat) (x : Fin (n + 1) → Sum α β) (p q : Fin (n + 1))
    (hpq : p.val ≤ q.val) (hp : (x p).isRight = true) (hq : (x q).isLeft = true) :
    ∃ i : Fin n, (x i.castSucc).isRight = true ∧ (x i.succ).isLeft = true := by
  by_contra hne
  push Not at hne
  have key : ∀ d (hd : p.val + d < n + 1), (x ⟨p.val + d, hd⟩).isRight = true := by
    intro d
    induction d with
    | zero => intro _; exact hp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hne ⟨p.val + d, by omega⟩ h1
      have e : (Fin.succ (⟨p.val + d, by omega⟩ : Fin n)) = ⟨p.val + (d + 1), hd⟩ := by
        ext; simp; omega
      rw [e] at h2
      cases hx : x ⟨p.val + (d + 1), hd⟩ <;> simp_all
  have := key (q.val - p.val) (by omega)
  have e : (⟨p.val + (q.val - p.val), by omega⟩ : Fin (n + 1)) = q := by ext; simp; omega
  rw [e] at this
  cases hx : x q <;> simp_all

theorem mixed_zero {n : Nat} (x : Fin (n + 1) → (gluedCat A B φ).Obj)
    (hA : ¬ ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i))
    (hB : ¬ ∃ b : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (b i))
    (m : ((diagBimodule (gluedCat A B φ)).hom (x (Fin.last n)) (x 0)).Carrier)
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    (Quot.mk _ (ChainExpr.gen x m f) : (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).Carrier) =
      (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).zero := by
  let H := HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  have hjR : ∃ j, (x j).isRight = true := by
    by_contra h
    push Not at h
    have h' : ∀ j, (x j).isLeft = true := fun j => by have := h j; cases hx : x j <;> simp_all
    exact hA ⟨fun i => (x i).getLeft (h' i), funext fun i => (Sum.inl_getLeft (x i) (h' i)).symm⟩
  have hjL : ∃ j, (x j).isLeft = true := by
    by_contra h
    push Not at h
    have h' : ∀ j, (x j).isRight = true := fun j => by have := h j; cases hx : x j <;> simp_all
    exact hB ⟨fun i => (x i).getRight (h' i), funext fun i => (Sum.inr_getRight (x i) (h' i)).symm⟩
  by_cases hm : (x (Fin.last n)).isRight = true ∧ (x 0).isLeft = true
  · have hm' : ((diagBimodule (gluedCat A B φ)).hom _ _).smul k.zero m = m := glued_unit A B φ _ _ hm.1 hm.2 m
    have := Quot.sound (ChainRel.gen_smul_m (C := gluedCat A B φ) (M := diagBimodule (gluedCat A B φ)) x k.zero m f)
    rw [hm'] at this
    rw [this]
    exact msmul_zero_left H (Quot.mk _ (ChainExpr.gen x m f))
  · have hsw : ∃ i : Fin n, (x i.castSucc).isRight = true ∧ (x i.succ).isLeft = true := by
      obtain ⟨j, hj⟩ := hjR
      obtain ⟨j', hj'⟩ := hjL
      by_cases h0 : (x 0).isRight = true
      · exact exists_switch2 n x 0 j' (by simp) h0 hj'
      · have h0' : (x 0).isLeft = true := by cases hx : x 0 <;> simp_all
        have hl : (x (Fin.last n)).isLeft = true := by
          cases hx : x (Fin.last n) <;> simp_all
        exact exists_switch2 n x j (Fin.last n) (by simp; omega) hj hl
    obtain ⟨i, hi1, hi2⟩ := hsw
    have hf : updateSlot f i (((gluedCat A B φ).hom _ _).smul k.zero (f i)) = f := by
      rw [glued_unit A B φ _ _ hi1 hi2, updateSlot_self]
    have := Quot.sound (ChainRel.gen_smul_f (C := gluedCat A B φ) (M := diagBimodule (gluedCat A B φ)) x m f i k.zero (f i))
    rw [hf, updateSlot_self] at this
    rw [this]
    exact msmul_zero_left H (Quot.mk _ (ChainExpr.gen x m f))

theorem chain_decomp {n : Nat} (c : (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).Carrier) :
    (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).add
      ((incA A B φ n).toFun ((projA A B φ n).toFun c)) ((incB A B φ n).toFun ((projB A B φ n).toFun c)) = c := by
  let H := HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
  letI := grp H
  induction c using Quot.ind with | _ e =>
  induction e with
  | zero =>
    show H.add ((incA A B φ n).toFun (HHChain A _ n).zero) ((incB A B φ n).toFun (HHChain B _ n).zero) = H.zero
    rw [lmap_zero, lmap_zero, H.zero_add]
  | gen x m f =>
    show H.add ((incA A B φ n).toFun (genProjA A B φ x m f)) ((incB A B φ n).toFun (genProjB A B φ x m f)) = _
    by_cases hA : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i)
    · obtain ⟨a, rfl⟩ := hA
      erw [genProjA_in, genProjB_out A B φ _ (by rintro ⟨b, hb⟩; exact Sum.inl_ne_inr (congrFun hb 0)), lmap_zero]
      exact mzero_add H _
    · by_cases hB : ∃ b : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (b i)
      · obtain ⟨b, rfl⟩ := hB
        erw [genProjB_in, genProjA_out A B φ _ (by rintro ⟨b, hb⟩; exact Sum.inl_ne_inr (congrFun hb 0).symm), lmap_zero]
        exact H.zero_add _
      · rw [genProjA_out A B φ _ hA, genProjB_out A B φ _ hB, lmap_zero, lmap_zero, H.zero_add,
          mixed_zero A B φ x hA hB m f]
  | add a b iha ihb =>
    have e : (Quot.mk _ (ChainExpr.add a b) : H.Carrier) = H.add (Quot.mk _ a) (Quot.mk _ b) := rfl
    rw [e]
    conv_rhs => rw [← iha, ← ihb]
    erw [(projA A B φ n).map_add, (projB A B φ n).map_add, (incA A B φ n).map_add, (incB A B φ n).map_add]
    simp only [gadd]; abel
  | neg a iha =>
    have e : (Quot.mk _ (ChainExpr.neg a) : H.Carrier) = H.neg (Quot.mk _ a) := rfl
    rw [e]
    conv_rhs => rw [← iha]
    repeat erw [lmap_neg]
    simp only [gadd, gneg]; abel
  | smul r a iha =>
    have e : (Quot.mk _ (ChainExpr.smul r a) : H.Carrier) = H.smul r (Quot.mk _ a) := rfl
    rw [e]
    conv_rhs => rw [← iha]
    erw [(projA A B φ n).map_smul, (projB A B φ n).map_smul, (incA A B φ n).map_smul, (incB A B φ n).map_smul,
      H.smul_add]

noncomputable def eChainD (n : Nat) : LinEquiv (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
    (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n)) where
  toMap := ⟨fun c => ((projA A B φ n).toFun c, (projB A B φ n).toFun c),
    fun a b => Prod.ext ((projA A B φ n).map_add _ _) ((projB A B φ n).map_add _ _),
    fun r a => Prod.ext ((projA A B φ n).map_smul _ _) ((projB A B φ n).map_smul _ _)⟩
  invMap := ⟨fun p => (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n).add
      ((incA A B φ n).toFun p.1) ((incB A B φ n).toFun p.2),
    fun a b => by
      letI := grp (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
      show (HHChain _ _ n).add ((incA A B φ n).toFun ((HHChain _ _ n).add a.1 b.1))
        ((incB A B φ n).toFun ((HHChain _ _ n).add a.2 b.2)) = _
      rw [(incA A B φ n).map_add, (incB A B φ n).map_add]; simp only [gadd]; abel,
    fun r a => by
      show (HHChain _ _ n).add ((incA A B φ n).toFun ((HHChain _ _ n).smul r a.1))
        ((incB A B φ n).toFun ((HHChain _ _ n).smul r a.2)) = _
      rw [(incA A B φ n).map_smul, (incB A B φ n).map_smul, ModData.smul_add]⟩
  left_inv c := chain_decomp A B φ c
  right_inv p := by
    obtain ⟨u, v⟩ := p
    refine Prod.ext ?_ ?_
    · show (projA A B φ n).toFun ((HHChain _ _ n).add _ _) = u
      rw [(projA A B φ n).map_add, projA_incA, projA_incB, mzero_add]
    · show (projB A B φ n).toFun ((HHChain _ _ n).add _ _) = v
      rw [(projB A B φ n).map_add, projB_incA, projB_incB, ModData.zero_add]

theorem eChainD_comm (n : Nat) (c : (HHChain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) (n + 1)).Carrier) :
    (eChainD A B φ n).toMap.toFun ((bmap (diagBimodule (gluedCat A B φ)) n).toFun c) =
      ((bmap (diagBimodule A) n).toFun ((eChainD A B φ (n + 1)).toMap.toFun c).1,
       (bmap (diagBimodule B) n).toFun ((eChainD A B φ (n + 1)).toMap.toFun c).2) := by
  have hc := chain_decomp A B φ c
  have h1 : (bmap (diagBimodule (gluedCat A B φ)) n).toFun c =
      (HHChain _ _ n).add ((incA A B φ n).toFun ((bmap (diagBimodule A) n).toFun ((projA A B φ (n + 1)).toFun c)))
        ((incB A B φ n).toFun ((bmap (diagBimodule B) n).toFun ((projB A B φ (n + 1)).toFun c))) := by
    conv_lhs => rw [← hc]
    rw [(bmap _ n).map_add, incA_bdry, incB_bdry]
  refine Prod.ext ?_ ?_
  · show (projA A B φ n).toFun _ = _
    rw [h1, (projA A B φ n).map_add, projA_incA, projA_incB, mzero_add]; rfl
  · show (projB A B φ n).toFun _ = _
    rw [h1, (projB A B φ n).map_add, projB_incA, projB_incB, ModData.zero_add]; rfl

end ChainIso

section ChainIsoH
variable {k : CommRingData}

def compE {M N P : ModData k} (e : LinEquiv M N) (f : LinEquiv N P) : LinEquiv M P where
  toMap := compL f.toMap e.toMap
  invMap := compL e.invMap f.invMap
  left_inv x := by show e.invMap.toFun (f.invMap.toFun (f.toMap.toFun (e.toMap.toFun x))) = x; rw [f.left_inv, e.left_inv]
  right_inv x := by show f.toMap.toFun (e.toMap.toFun (e.invMap.toFun (f.invMap.toFun x))) = x; rw [e.right_inv, f.right_inv]

variable {X Y Z : ℕ → ModData k} (bX : ∀ n, LinMap (X (n + 1)) (X n)) (bY : ∀ n, LinMap (Y (n + 1)) (Y n))
  (bZ : ∀ n, LinMap (Z (n + 1)) (Z n)) (e : ∀ n, LinEquiv (X n) (prodMod (Y n) (Z n)))
  (hc : ∀ n c, (e n).toMap.toFun ((bX n).toFun c) =
      ((bY n).toFun ((e (n + 1)).toMap.toFun c).1, (bZ n).toFun ((e (n + 1)).toMap.toFun c).2))
include hc

omit hc in
theorem eq_of_e {n : ℕ} {a b : (X n).Carrier} (h : (e n).toMap.toFun a = (e n).toMap.toFun b) : a = b := by
  have := congrArg (e n).invMap.toFun h
  rwa [(e n).left_inv, (e n).left_inv] at this

theorem hc_inv (n : ℕ) (d : (prodMod (Y (n + 1)) (Z (n + 1))).Carrier) :
    (bX n).toFun ((e (n + 1)).invMap.toFun d) = (e n).invMap.toFun ((prodL (bY n) (bZ n)).toFun d) := by
  apply eq_of_e e
  rw [hc, (e n).right_inv, (e (n + 1)).right_inv]; rfl

noncomputable def chainIsoH (m : ℕ) : LinEquiv (HomologyMod (bX (m + 1)) (bX m))
    (prodMod (HomologyMod (bY (m + 1)) (bY m)) (HomologyMod (bZ (m + 1)) (bZ m))) :=
  compE (hequiv (bX (m + 1)) (bX m) (prodL (bY (m + 1)) (bZ (m + 1))) (prodL (bY m) (bZ m)) (e (m + 1))
    (fun x hx => by
      show ((bY m).toFun _, (bZ m).toFun _) = _
      rw [← hc, hx, lmap_zero])
    (fun d => ⟨(e (m + 2)).toMap.toFun d, (hc _ _).symm⟩)
    (fun y hy => by
      apply eq_of_e e
      rw [hc_inv bX bY bZ e hc, (e m).right_inv, hy, lmap_zero])
    (fun d => ⟨(e (m + 2)).invMap.toFun d, hc_inv bX bY bZ e hc _ _⟩))
    (prodH _ _ _ _)

noncomputable def chainIsoH0 : LinEquiv (HomologyMod (bX 0) (zeroLinMap (X 0) (zeroMod k)))
    (prodMod (HomologyMod (bY 0) (zeroLinMap (Y 0) (zeroMod k))) (HomologyMod (bZ 0) (zeroLinMap (Z 0) (zeroMod k)))) :=
  compE (hequiv (bX 0) (zeroLinMap (X 0) (zeroMod k)) (prodL (bY 0) (bZ 0))
    (prodL (zeroLinMap (Y 0) (zeroMod k)) (zeroLinMap (Z 0) (zeroMod k))) (e 0)
    (fun _ _ => rfl)
    (fun d => ⟨(e 1).toMap.toFun d, (hc _ _).symm⟩)
    (fun _ _ => rfl)
    (fun d => ⟨(e 1).invMap.toFun d, hc_inv bX bY bZ e hc _ _⟩))
    (prodH _ _ _ _)

end ChainIsoH
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section Push
variable {k : CommRingData} {C : LinearCat k} {M N : Bimodule C C} (F : BimoduleHom M N)

def pushC {n : Nat} (α : HHCochain C M n) : HHCochain C N n where
  val x f := (F.toMap (x 0) (x (Fin.last n))).toFun (α.val x f)
  map_add x f j v₁ v₂ := by rw [α.map_add, (F.toMap _ _).map_add]
  map_smul x f j r v := by rw [α.map_smul, (F.toMap _ _).map_smul]

def pushL (n : Nat) : LinMap (HHCochainMod C M n) (HHCochainMod C N n) where
  toFun := pushC F
  map_add α β := cochain_ext N (fun x f => (F.toMap _ _).map_add _ _)
  map_smul r α := cochain_ext N (fun x f => (F.toMap _ _).map_smul _ _)

theorem castBi_push {s s' t t' : C.Obj} (hs : s = s') (ht : t = t') (v : (M.hom s t).Carrier) :
    castBi (MF N) hs ht ((F.toMap s t).toFun v) = (F.toMap s' t').toFun (castBi (MF M) hs ht v) := by
  subst hs; subst ht; rfl

theorem push_d (n : Nat) (α : HHCochain C M n) :
    dval N (pushC F α) = pushC F (dval M α) := by
  apply cochain_ext N
  intro x f
  show cochainCoboundaryVal C N n (pushC F α) x f = (F.toMap _ _).toFun (cochainCoboundaryVal C M n α x f)
  simp only [cochainCoboundaryVal]
  erw [(F.toMap _ _).map_add, (F.toMap _ _).map_add, lmap_finSum_sign, lmap_signSmul]
  congr 1
  · congr 1
    · exact (F.map_actL _ _).symm
    · congr 1; funext j; congr 1
      rw [cochainFaceInner_eq, cochainFaceInner_eq]
      exact castBi_push F _ _ _
  · congr 1
    exact (F.map_actR _ _).symm

end Push

section CochainSES
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

theorem cochain_switch_zero {M : Bimodule (gluedCat A B φ) (gluedCat A B φ)} {n : Nat}
    (α : HHCochain (gluedCat A B φ) M n) (x : Fin (n + 1) → (gluedCat A B φ).Obj)
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier)
    (h : ∃ i : Fin n, (x i.castSucc).isRight = true ∧ (x i.succ).isLeft = true) :
    α.val x f = (M.hom _ _).zero := by
  obtain ⟨i, hi1, hi2⟩ := h
  have := α.map_smul x f i k.zero (f i)
  rw [glued_unit A B φ _ _ hi1 hi2, updateSlot_self] at this
  rw [this]
  exact msmul_zero_left _ _

theorem innerF_inl {n : Nat} (a : Fin (n + 2) → A.Obj) (f : (i : Fin (n + 1)) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (j : Fin n) : innerF (gluedCat A B φ) (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) f j = innerF A a f j := by
  funext i
  unfold innerF
  split_ifs <;> exact castBi_inl A B φ _ _ _

theorem innerF_inr {n : Nat} (a : Fin (n + 2) → B.Obj) (f : (i : Fin (n + 1)) → (B.hom (a i.castSucc) (a i.succ)).Carrier)
    (j : Fin n) : innerF (gluedCat A B φ) (fun i => (Sum.inr (a i) : Sum A.Obj B.Obj)) f j = innerF B a f j := by
  funext i
  unfold innerF
  split_ifs <;> exact castBi_inr A B φ _ _ _

def resA (n : Nat) : LinMap (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
    (HHCochainMod A (diagBimodule A) n) where
  toFun β := ⟨fun a f => β.val (fun i => Sum.inl (a i)) f,
    fun a f j v₁ v₂ => β.map_add (fun i => Sum.inl (a i)) f j v₁ v₂,
    fun a f j r v => β.map_smul (fun i => Sum.inl (a i)) f j r v⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl

def resB (n : Nat) : LinMap (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
    (HHCochainMod B (diagBimodule B) n) where
  toFun β := ⟨fun b f => β.val (fun i => Sum.inr (b i)) f,
    fun b f j v₁ v₂ => β.map_add (fun i => Sum.inr (b i)) f j v₁ v₂,
    fun b f j r v => β.map_smul (fun i => Sum.inr (b i)) f j r v⟩
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem resA_d (n : Nat) (β : HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :
    (resA A B φ (n + 1)).toFun (dval _ β) = dval _ ((resA A B φ n).toFun β) := by
  apply cochain_ext
  intro a f
  show cochainCoboundaryVal _ _ n β (fun i => Sum.inl (a i)) f = cochainCoboundaryVal A (diagBimodule A) n _ a f
  simp only [cochainCoboundaryVal]
  congr 1; congr 1; congr 1; funext j; congr 1
  erw [cochainFaceInner_eq, cochainFaceInner_eq]
  have hm := castBi_inl A B φ (innerY0 (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) j).symm
    (innerYlast (fun i => (Sum.inl (a i) : Sum A.Obj B.Obj)) j).symm
    (β.val (fun i => Sum.inl (innerY a j i)) (innerF A a f j))
  erw [innerF_inl A B φ a f j]
  exact hm

theorem resB_d (n : Nat) (β : HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :
    (resB A B φ (n + 1)).toFun (dval _ β) = dval _ ((resB A B φ n).toFun β) := by
  apply cochain_ext
  intro a f
  show cochainCoboundaryVal _ _ n β (fun i => Sum.inr (a i)) f = cochainCoboundaryVal B (diagBimodule B) n _ a f
  simp only [cochainCoboundaryVal]
  congr 1; congr 1; congr 1; funext j; congr 1
  erw [cochainFaceInner_eq, cochainFaceInner_eq]
  have hm := castBi_inr A B φ (innerY0 (fun i => (Sum.inr (a i) : Sum A.Obj B.Obj)) j).symm
    (innerYlast (fun i => (Sum.inr (a i) : Sum A.Obj B.Obj)) j).symm
    (β.val (fun i => Sum.inr (innerY a j i)) (innerF B a f j))
  erw [innerF_inr A B φ a f j]
  exact hm


def liftAuxA {n : Nat} (αA : HHCochain A (diagBimodule A) n) :
    (x : Fin (n + 1) → (gluedCat A B φ).Obj) → (a : Fin (n + 1) → A.Obj) → x = (fun i => Sum.inl (a i)) →
    ((i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) →
    ((diagBimodule (gluedCat A B φ)).hom (x 0) (x (Fin.last n))).Carrier
  | _, a, rfl, f => αA.val a f

def liftAuxB {n : Nat} (αB : HHCochain B (diagBimodule B) n) :
    (x : Fin (n + 1) → (gluedCat A B φ).Obj) → (b : Fin (n + 1) → B.Obj) → x = (fun i => Sum.inr (b i)) →
    ((i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) →
    ((diagBimodule (gluedCat A B φ)).hom (x 0) (x (Fin.last n))).Carrier
  | _, b, rfl, f => αB.val b f

theorem liftAuxA_eq {n : Nat} (αA : HHCochain A (diagBimodule A) n) (a a' : Fin (n + 1) → A.Obj)
    (h : (fun i => (Sum.inl (a i) : (gluedCat A B φ).Obj)) = fun i => Sum.inl (a' i))
    (f : (i : Fin n) → (A.hom (a i.castSucc) (a i.succ)).Carrier) :
    liftAuxA A B φ αA _ a' h f = αA.val a f := by
  have : a = a' := funext fun i => Sum.inl.inj (congrFun h i)
  subst this; rfl

theorem liftAuxB_eq {n : Nat} (αB : HHCochain B (diagBimodule B) n) (b b' : Fin (n + 1) → B.Obj)
    (h : (fun i => (Sum.inr (b i) : (gluedCat A B φ).Obj)) = fun i => Sum.inr (b' i))
    (f : (i : Fin n) → (B.hom (b i.castSucc) (b i.succ)).Carrier) :
    liftAuxB A B φ αB _ b' h f = αB.val b f := by
  have : b = b' := funext fun i => Sum.inr.inj (congrFun h i)
  subst this; rfl

open Classical in
noncomputable def sectVal {n : Nat} (αA : HHCochain A (diagBimodule A) n) (αB : HHCochain B (diagBimodule B) n)
    (x : Fin (n + 1) → (gluedCat A B φ).Obj)
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    ((diagBimodule (gluedCat A B φ)).hom (x 0) (x (Fin.last n))).Carrier :=
  if h : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i) then
    liftAuxA A B φ αA x (Classical.choose h) (Classical.choose_spec h) f
  else if h' : ∃ b : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (b i) then
    liftAuxB A B φ αB x (Classical.choose h') (Classical.choose_spec h') f
  else ((diagBimodule (gluedCat A B φ)).hom (x 0) (x (Fin.last n))).zero

theorem sectVal_inl {n : Nat} (αA : HHCochain A (diagBimodule A) n) (αB : HHCochain B (diagBimodule B) n)
    (a : Fin (n + 1) → A.Obj) (f : (i : Fin n) → (A.hom (a i.castSucc) (a i.succ)).Carrier) :
    sectVal A B φ αA αB (fun i => Sum.inl (a i)) f = αA.val a f := by
  have h : ∃ a' : Fin (n + 1) → A.Obj, (fun i => (Sum.inl (a i) : (gluedCat A B φ).Obj)) = fun i => Sum.inl (a' i) :=
    ⟨a, rfl⟩
  unfold sectVal
  exact (dif_pos h).trans (liftAuxA_eq A B φ αA a _ _ f)

theorem sectVal_inr {n : Nat} (αA : HHCochain A (diagBimodule A) n) (αB : HHCochain B (diagBimodule B) n)
    (b : Fin (n + 1) → B.Obj) (f : (i : Fin n) → (B.hom (b i.castSucc) (b i.succ)).Carrier) :
    sectVal A B φ αA αB (fun i => Sum.inr (b i)) f = αB.val b f := by
  have h : ∃ b' : Fin (n + 1) → B.Obj, (fun i => (Sum.inr (b i) : (gluedCat A B φ).Obj)) = fun i => Sum.inr (b' i) :=
    ⟨b, rfl⟩
  have hn : ¬ ∃ a : Fin (n + 1) → A.Obj, (fun i => (Sum.inr (b i) : (gluedCat A B φ).Obj)) = fun i => Sum.inl (a i) := by
    rintro ⟨a, ha⟩; exact Sum.inl_ne_inr (congrFun ha 0).symm
  unfold sectVal
  exact (dif_neg hn).trans ((dif_pos h).trans (liftAuxB_eq A B φ αB b _ _ f))

theorem sectVal_mixed {n : Nat} (αA : HHCochain A (diagBimodule A) n) (αB : HHCochain B (diagBimodule B) n)
    (x : Fin (n + 1) → (gluedCat A B φ).Obj)
    (hA : ¬ ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i))
    (hB : ¬ ∃ b : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (b i))
    (f : (i : Fin n) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    sectVal A B φ αA αB x f = ((diagBimodule (gluedCat A B φ)).hom (x 0) (x (Fin.last n))).zero := by
  unfold sectVal
  rw [dif_neg hA, dif_neg hB]

noncomputable def sect {n : Nat} (αA : HHCochain A (diagBimodule A) n) (αB : HHCochain B (diagBimodule B) n) :
    HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n where
  val := sectVal A B φ αA αB
  map_add x f j v₁ v₂ := by
    by_cases hA : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i)
    · obtain ⟨a, rfl⟩ := hA
      erw [sectVal_inl, sectVal_inl, sectVal_inl]
      exact αA.map_add a f j v₁ v₂
    · by_cases hB : ∃ b : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (b i)
      · obtain ⟨b, rfl⟩ := hB
        erw [sectVal_inr, sectVal_inr, sectVal_inr]
        exact αB.map_add b f j v₁ v₂
      · rw [sectVal_mixed A B φ αA αB x hA hB, sectVal_mixed A B φ αA αB x hA hB,
          sectVal_mixed A B φ αA αB x hA hB, ModData.zero_add]
  map_smul x f j r v := by
    by_cases hA : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i)
    · obtain ⟨a, rfl⟩ := hA
      erw [sectVal_inl, sectVal_inl]
      exact αA.map_smul a f j r v
    · by_cases hB : ∃ b : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (b i)
      · obtain ⟨b, rfl⟩ := hB
        erw [sectVal_inr, sectVal_inr]
        exact αB.map_smul b f j r v
      · rw [sectVal_mixed A B φ αA αB x hA hB, sectVal_mixed A B φ αA αB x hA hB, msmul_zero]

def rhoMap : (s t : Sum A.Obj B.Obj) →
    LinMap ((diagBimodule (gluedCat A B φ)).hom s t) ((extPhi A B φ).hom s t)
  | Sum.inl _, Sum.inr _ => idMap _
  | Sum.inl _, Sum.inl _ => zeroMapTo _ _
  | Sum.inr _, Sum.inl _ => zeroMapTo _ _
  | Sum.inr _, Sum.inr _ => zeroMapTo _ _

def rhoC {n : Nat} (β : HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n) :
    HHCochain (gluedCat A B φ) (extPhi A B φ) n where
  val x f := (rhoMap A B φ (x 0) (x (Fin.last n))).toFun (β.val x f)
  map_add x f j v₁ v₂ := by rw [β.map_add]; erw [(rhoMap A B φ _ _).map_add]
  map_smul x f j r v := by rw [β.map_smul]; erw [(rhoMap A B φ _ _).map_smul]

theorem iota_rho (s t : Sum A.Obj B.Obj) (v : ((diagBimodule (gluedCat A B φ)).hom s t).Carrier)
    (hL : s.isLeft = true → t.isLeft = true → v = ((diagBimodule (gluedCat A B φ)).hom s t).zero)
    (hR : s.isRight = true → t.isRight = true → v = ((diagBimodule (gluedCat A B φ)).hom s t).zero) :
    ((iotaHom A B φ).toMap s t).toFun ((rhoMap A B φ s t).toFun v) = v := by
  cases s <;> cases t
  · exact (hL rfl rfl).symm
  · rfl
  · rfl
  · exact (hR rfl rfl).symm

def iotaC (n : Nat) := pushL (iotaHom A B φ) (n := n)

noncomputable def piC (n : Nat) : LinMap (HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n)
    (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)) :=
  ⟨fun β => ((resA A B φ n).toFun β, (resB A B φ n).toFun β), fun _ _ => rfl, fun _ _ => rfl⟩

theorem cochain_SES (n : Nat) :
    (∀ u₁ u₂, (iotaC A B φ n).toFun u₁ = (iotaC A B φ n).toFun u₂ → u₁ = u₂) ∧
    (∀ w, ∃ v, (piC A B φ n).toFun v = w) ∧
    IsExactAt (iotaC A B φ n) (piC A B φ n) := by
  refine ⟨fun u₁ u₂ h => ?_, fun w => ?_, fun u => rfl, fun β hβ => ?_⟩
  · apply cochain_ext
    intro x f
    exact (part1 A B φ (x 0) (x (Fin.last n))).1 _ _ (congrArg (fun γ => HHCochain.val γ x f) h)
  · refine ⟨sect A B φ w.1 w.2, Prod.ext ?_ ?_⟩
    · apply cochain_ext; intro a f; exact sectVal_inl A B φ w.1 w.2 a f
    · apply cochain_ext; intro b f; exact sectVal_inr A B φ w.1 w.2 b f
  · refine ⟨rhoC A B φ β, ?_⟩
    apply cochain_ext
    intro x f
    have hβA : ∀ (a : Fin (n + 1) → A.Obj) f', β.val (fun i => Sum.inl (a i)) f' = (A.hom (a 0) (a (Fin.last n))).zero :=
      fun a f' => congrArg (fun γ => HHCochain.val γ a f') (congrArg Prod.fst hβ)
    have hβB : ∀ (b : Fin (n + 1) → B.Obj) f', β.val (fun i => Sum.inr (b i)) f' = (B.hom (b 0) (b (Fin.last n))).zero :=
      fun b f' => congrArg (fun γ => HHCochain.val γ b f') (congrArg Prod.snd hβ)
    apply iota_rho
    · intro h0 hl
      by_cases hA : ∃ a : Fin (n + 1) → A.Obj, x = fun i => Sum.inl (a i)
      · obtain ⟨a, rfl⟩ := hA
        exact hβA a f
      · apply cochain_switch_zero
        have hj : ∃ j, (x j).isRight = true := by
          by_contra h
          push Not at h
          have h' : ∀ j, (x j).isLeft = true := fun j => by have := h j; cases hx : x j <;> simp_all
          exact hA ⟨fun i => (x i).getLeft (h' i), funext fun i => (Sum.inl_getLeft (x i) (h' i)).symm⟩
        obtain ⟨j, hj⟩ := hj
        exact exists_switch2 n x j (Fin.last n) (by simp; omega) hj hl
    · intro h0 hl
      by_cases hB : ∃ b : Fin (n + 1) → B.Obj, x = fun i => Sum.inr (b i)
      · obtain ⟨b, rfl⟩ := hB
        exact hβB b f
      · apply cochain_switch_zero
        have hj : ∃ j, (x j).isLeft = true := by
          by_contra h
          push Not at h
          have h' : ∀ j, (x j).isRight = true := fun j => by have := h j; cases hx : x j <;> simp_all
          exact hB ⟨fun i => (x i).getRight (h' i), funext fun i => (Sum.inr_getRight (x i) (h' i)).symm⟩
        obtain ⟨j, hj⟩ := hj
        exact exists_switch2 n x 0 j (by simp) h0 hj

end CochainSES
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section Shift
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

def xs {N : ℕ} (p q : ℕ) (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj) :
    Fin (N + 2) → Sum A.Obj B.Obj := fun i =>
  if h : i.val ≤ p then Sum.inl (a ⟨i.val, by omega⟩)
  else Sum.inr (b ⟨i.val - p - 1, by have := i.isLt; omega⟩)

variable {A B φ}

theorem xs_l {N p q : ℕ} {hpq : p + q = N} {a : Fin (p + 1) → A.Obj} {b : Fin (q + 1) → B.Obj}
    (i : Fin (N + 2)) (k : Fin (p + 1)) (h : i.val = k.val) : xs A B p q hpq a b i = Sum.inl (a k) := by
  unfold xs; split
  · congr 2; exact Fin.ext h
  · exfalso; have := k.isLt; omega

theorem xs_r {N p q : ℕ} {hpq : p + q = N} {a : Fin (p + 1) → A.Obj} {b : Fin (q + 1) → B.Obj}
    (i : Fin (N + 2)) (k : Fin (q + 1)) (h : i.val = p + 1 + k.val) : xs A B p q hpq a b i = Sum.inr (b k) := by
  unfold xs; split
  · exfalso; omega
  · congr 2; ext; simp; omega

def Fs {N p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) :
    (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xs A B p q hpq a b i.castSucc) (xs A B p q hpq a b i.succ)).Carrier :=
  fun i =>
  if h1 : i.val < p then
    castBi (HF (gluedCat A B φ)) (xs_l i.castSucc (⟨i.val, h1⟩ : Fin p).castSucc (by simp)).symm
      (xs_l i.succ (⟨i.val, h1⟩ : Fin p).succ (by simp)).symm (f ⟨i.val, h1⟩)
  else if h2 : i.val = p then
    castBi (HF (gluedCat A B φ)) (xs_l i.castSucc (Fin.last p) (by simp [h2])).symm
      (xs_r i.succ 0 (by simp [h2])).symm m
  else
    castBi (HF (gluedCat A B φ))
      (xs_r i.castSucc (⟨i.val - p - 1, by have := i.isLt; omega⟩ : Fin q).castSucc (by simp; omega)).symm
      (xs_r i.succ (⟨i.val - p - 1, by have := i.isLt; omega⟩ : Fin q).succ (by simp; omega)).symm
      (g ⟨i.val - p - 1, by have := i.isLt; omega⟩)

def arA {x y : A.Obj} (v : (A.hom x y).Carrier) : Ar (HF (gluedCat A B φ)) := ⟨Sum.inl x, Sum.inl y, v⟩
def arB {x y : B.Obj} (v : (B.hom x y).Carrier) : Ar (HF (gluedCat A B φ)) := ⟨Sum.inr x, Sum.inr y, v⟩
def arP {x : A.Obj} {y : B.Obj} (v : (φ.hom x y).Carrier) : Ar (HF (gluedCat A B φ)) := ⟨Sum.inl x, Sum.inr y, v⟩

theorem arA_inj {x y : A.Obj} {u v : (A.hom x y).Carrier} (h : arA (φ := φ) u = arA v) : u = v := by
  exact ar_inj (F := HF (gluedCat A B φ)) h
theorem arB_inj {x y : B.Obj} {u v : (B.hom x y).Carrier} (h : arB (φ := φ) u = arB v) : u = v := by
  exact ar_inj (F := HF (gluedCat A B φ)) h
theorem arP_inj {x : A.Obj} {y : B.Obj} {u v : (φ.hom x y).Carrier} (h : arP (φ := φ) u = arP v) : u = v := by
  exact ar_inj (F := HF (gluedCat A B φ)) h

theorem ar_Fs {N p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) (i : Fin (N + 1)) :
    ar (HF (gluedCat A B φ)) (Fs hpq a b f m g i) =
      if h1 : i.val < p then arA (f ⟨i.val, h1⟩)
      else if h2 : i.val = p then arP m
      else arB (g ⟨i.val - p - 1, by have := i.isLt; omega⟩) := by
  unfold Fs
  split_ifs <;> exact ar_castBi _ _ _ _

theorem arA_upd {p : ℕ} {a : Fin (p + 1) → A.Obj} (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (j : Fin p) (v : (A.hom (a j.castSucc) (a j.succ)).Carrier) (i : Fin p) :
    arA (φ := φ) (updateSlot (C := A) f j v i) = if i = j then arA v else arA (f i) := by
  unfold updateSlot
  split
  · rename_i h; subst h; simp
  · rename_i h; simp [h]

theorem arB_upd {p : ℕ} {a : Fin (p + 1) → B.Obj} (f : (i : Fin p) → (B.hom (a i.castSucc) (a i.succ)).Carrier)
    (j : Fin p) (v : (B.hom (a j.castSucc) (a j.succ)).Carrier) (i : Fin p) :
    arB (φ := φ) (updateSlot (C := B) f j v i) = if i = j then arB v else arB (f i) := by
  unfold updateSlot
  split
  · rename_i h; subst h; simp
  · rename_i h; simp [h]

theorem ar_eq_arA {x y : A.Obj} (v : (A.hom x y).Carrier) :
    ar (HF (gluedCat A B φ)) (a := Sum.inl x) (b := Sum.inl y) v = arA v := rfl
theorem ar_eq_arB {x y : B.Obj} (v : (B.hom x y).Carrier) :
    ar (HF (gluedCat A B φ)) (a := Sum.inr x) (b := Sum.inr y) v = arB v := rfl
theorem ar_eq_arP {x : A.Obj} {y : B.Obj} (v : (φ.hom x y).Carrier) :
    ar (HF (gluedCat A B φ)) (a := Sum.inl x) (b := Sum.inr y) v = arP v := rfl

set_option maxHeartbeats 1000000 in
theorem Fs_upd_f {N p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) (j : Fin p) :
    ∃ (K : Fin (N + 1)) (L : LinMap (A.hom (a j.castSucc) (a j.succ))
        ((gluedCat A B φ).hom (xs A B p q hpq a b K.castSucc) (xs A B p q hpq a b K.succ))),
      ∀ w, Fs hpq a b (updateSlot (C := A) f j w) m g = updateSlot (Fs hpq a b f m g) K (L.toFun w) := by
  refine ⟨⟨j.val, by omega⟩, castL (C := gluedCat A B φ) (xs_l _ j.castSucc (by simp)).symm
    (xs_l _ j.succ (by simp)).symm, fun w => ?_⟩
  funext i
  apply ar_inj (F := HF (gluedCat A B φ))
  erw [ar_updateSlot, ar_Fs, ar_Fs]
  simp only [castL]
  erw [ar_castBi]
  by_cases hij : i = ⟨j.val, by omega⟩
  · subst hij
    simp only [if_true, Fin.is_lt, dite_true]
    erw [arA_upd]; simp; rfl
  · rw [if_neg hij]
    split_ifs with h1
    · erw [arA_upd, if_neg]
      intro h; apply hij; ext; simp [← h]
    · rfl
    · rfl

set_option maxHeartbeats 1000000 in
theorem Fs_upd_m {N p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) :
    ∃ (K : Fin (N + 1)) (L : LinMap (φ.hom (a (Fin.last p)) (b 0))
        ((gluedCat A B φ).hom (xs A B p q hpq a b K.castSucc) (xs A B p q hpq a b K.succ))),
      ∀ w, Fs hpq a b f w g = updateSlot (Fs hpq a b f m g) K (L.toFun w) := by
  refine ⟨⟨p, by omega⟩, castL (C := gluedCat A B φ) (xs_l _ (Fin.last p) (by simp)).symm
    (xs_r _ 0 (by simp)).symm, fun w => ?_⟩
  funext i
  apply ar_inj (F := HF (gluedCat A B φ))
  erw [ar_updateSlot, ar_Fs, ar_Fs]
  simp only [castL]
  erw [ar_castBi]
  by_cases hij : i = ⟨p, by omega⟩
  · subst hij
    simp; rfl
  · rw [if_neg hij]
    split_ifs with h1 h2
    · rfl
    · exfalso; apply hij; ext; exact h2
    · rfl

set_option maxHeartbeats 1000000 in
theorem Fs_upd_g {N p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) (j : Fin q) :
    ∃ (K : Fin (N + 1)) (L : LinMap (B.hom (b j.castSucc) (b j.succ))
        ((gluedCat A B φ).hom (xs A B p q hpq a b K.castSucc) (xs A B p q hpq a b K.succ))),
      ∀ w, Fs hpq a b f m (updateSlot (C := B) g j w) = updateSlot (Fs hpq a b f m g) K (L.toFun w) := by
  refine ⟨⟨p + 1 + j.val, by omega⟩, castL (C := gluedCat A B φ) (xs_r _ j.castSucc (by simp)).symm
    (xs_r _ j.succ (by simp; omega)).symm, fun w => ?_⟩
  funext i
  apply ar_inj (F := HF (gluedCat A B φ))
  erw [ar_updateSlot, ar_Fs, ar_Fs]
  simp only [castL]
  erw [ar_castBi]
  by_cases hij : i = ⟨p + 1 + j.val, by omega⟩
  · subst hij
    have e : (⟨p + 1 + j.val - p - 1, by omega⟩ : Fin q) = j := by ext; simp only; omega
    simp only [if_true, show ¬ (p + 1 + j.val < p) by omega, show ¬ (p + 1 + j.val = p) by omega, dite_false]
    erw [arB_upd, if_pos e]; rfl
  · rw [if_neg hij]
    split_ifs with h1 h2
    · rfl
    · rfl
    · erw [arB_upd, if_neg]
      intro h; apply hij; ext; simp only [Fin.ext_iff] at h; simp; omega

theorem barHom_ext {n : ℕ} {β γ : BarHom A B φ n}
    (h : ∀ p q hpq a b f m g, β.val p q hpq a b f m g = γ.val p q hpq a b f m g) : β = γ := by
  cases β; cases γ; congr; funext p q hpq a b f m g; exact h p q hpq a b f m g

theorem xs0 {N p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj) :
    xs A B p q hpq a b 0 = Sum.inl (a 0) := xs_l 0 0 rfl

theorem xsLast {N p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj) :
    xs A B p q hpq a b (Fin.last (N + 1)) = Sum.inr (b (Fin.last q)) := xs_r _ _ (by simp; omega)

def shiftVal {N : ℕ} (α : HHCochain (gluedCat A B φ) (extPhi A B φ) (N + 1)) (p q : ℕ) (hpq : p + q = N)
    (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) :
    (φ.hom (a 0) (b (Fin.last q))).Carrier :=
  castBi (MF (extPhi A B φ)) (xs0 hpq a b) (xsLast hpq a b) (α.val (xs A B p q hpq a b) (Fs hpq a b f m g))

theorem shift_slot {N : ℕ} (α : HHCochain (gluedCat A B φ) (extPhi A B φ) (N + 1)) {p q : ℕ} (hpq : p + q = N)
    (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj) {V : ModData k}
    (Fn : V.Carrier → (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xs A B p q hpq a b i.castSucc) (xs A B p q hpq a b i.succ)).Carrier)
    (F0 : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xs A B p q hpq a b i.castSucc) (xs A B p q hpq a b i.succ)).Carrier)
    (K : Fin (N + 1)) (L : LinMap V ((gluedCat A B φ).hom (xs A B p q hpq a b K.castSucc) (xs A B p q hpq a b K.succ)))
    (hF : ∀ w, Fn w = updateSlot F0 K (L.toFun w)) :
    IsLin (V := V) (W := φ.hom (a 0) (b (Fin.last q)))
      (fun w => castBi (MF (extPhi A B φ)) (xs0 hpq a b) (xsLast hpq a b) (α.val (xs A B p q hpq a b) (Fn w))) := by
  have := isLin_comp (castLM (extPhi A B φ) (xs0 hpq a b) (xsLast hpq a b))
    (alpha_slot (extPhi A B φ) α (xs A B p q hpq a b) F0 K L)
  simp only [hF]
  exact this

def shiftC {N : ℕ} (α : HHCochain (gluedCat A B φ) (extPhi A B φ) (N + 1)) : BarHom A B φ N where
  val := shiftVal α
  map_add_f p q hpq a b f m g i v₁ v₂ := by
    obtain ⟨K, L, hL⟩ := Fs_upd_f hpq a b f m g i
    exact (shift_slot α hpq a b _ _ K L hL).1 v₁ v₂
  map_smul_f p q hpq a b f m g i r v := by
    obtain ⟨K, L, hL⟩ := Fs_upd_f hpq a b f m g i
    exact (shift_slot α hpq a b _ _ K L hL).2 r v
  map_add_m p q hpq a b f m₁ m₂ g := by
    obtain ⟨K, L, hL⟩ := Fs_upd_m hpq a b f m₁ g
    exact (shift_slot α hpq a b (fun w => Fs hpq a b f w g) _ K L hL).1 m₁ m₂
  map_smul_m p q hpq a b f r m g := by
    obtain ⟨K, L, hL⟩ := Fs_upd_m hpq a b f m g
    exact (shift_slot α hpq a b (fun w => Fs hpq a b f w g) _ K L hL).2 r m
  map_add_g p q hpq a b f m g j v₁ v₂ := by
    obtain ⟨K, L, hL⟩ := Fs_upd_g hpq a b f m g j
    exact (shift_slot α hpq a b _ _ K L hL).1 v₁ v₂
  map_smul_g p q hpq a b f m g j r v := by
    obtain ⟨K, L, hL⟩ := Fs_upd_g hpq a b f m g j
    exact (shift_slot α hpq a b _ _ K L hL).2 r v

def shiftL (N : ℕ) : LinMap (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (N + 1)) (BarHomMod A B φ N) where
  toFun := shiftC
  map_add α β := barHom_ext fun p q hpq a b f m g =>
    (castLM (extPhi A B φ) (xs0 hpq a b) (xsLast hpq a b)).map_add _ _
  map_smul r α := barHom_ext fun p q hpq a b f m g =>
    (castLM (extPhi A B φ) (xs0 hpq a b) (xsLast hpq a b)).map_smul _ _

end Shift
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section Unshift
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

structure Spl (N : ℕ) where
  p : ℕ
  q : ℕ
  hpq : p + q = N
  a : Fin (p + 1) → A.Obj
  b : Fin (q + 1) → B.Obj

variable {A B φ}

def xsD {N : ℕ} (d : Spl A B N) : Fin (N + 2) → Sum A.Obj B.Obj := xs A B d.p d.q d.hpq d.a d.b

theorem xsD_inj {N : ℕ} {d d' : Spl A B N} (h : xsD d = xsD d') : d = d' := by
  obtain ⟨p, q, hpq, a, b⟩ := d
  obtain ⟨p', q', hpq', a', b'⟩ := d'
  simp only [xsD] at h
  have hp : p = p' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := congrFun h ⟨p + 1, by omega⟩
      rw [xs_r (N := N) (hpq := hpq) (a := a) (b := b) ⟨p + 1, by omega⟩ 0 (by simp),
        xs_l (N := N) (hpq := hpq') (a := a') (b := b') ⟨p + 1, by omega⟩ ⟨p + 1, by omega⟩ rfl] at this
      exact Sum.inl_ne_inr this.symm
    · have := congrFun h ⟨p' + 1, by omega⟩
      rw [xs_l (N := N) (hpq := hpq) (a := a) (b := b) ⟨p' + 1, by omega⟩ ⟨p' + 1, by omega⟩ rfl,
        xs_r (N := N) (hpq := hpq') (a := a') (b := b') ⟨p' + 1, by omega⟩ 0 (by simp)] at this
      exact Sum.inl_ne_inr this
  subst hp
  obtain rfl : q = q' := by omega
  have ha : a = a' := by
    funext i
    have := congrFun h ⟨i.val, by have := i.isLt; omega⟩
    rw [xs_l _ i rfl, xs_l _ i rfl] at this
    exact Sum.inl.inj this
  have hb : b = b' := by
    funext j
    have := congrFun h ⟨p + 1 + j.val, by have := j.isLt; omega⟩
    rw [xs_r _ j rfl, xs_r _ j rfl] at this
    exact Sum.inr.inj this
  subst ha hb
  rfl

variable (φ)

def fA {N : ℕ} (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) :
    (i : Fin d.p) → (A.hom (d.a i.castSucc) (d.a i.succ)).Carrier := fun i =>
  castBi (HF (gluedCat A B φ))
    (xs_l (⟨i.val, by have := i.isLt; have := d.hpq; omega⟩ : Fin (N + 1)).castSucc i.castSucc (by simp))
    (xs_l (⟨i.val, by have := i.isLt; have := d.hpq; omega⟩ : Fin (N + 1)).succ i.succ (by simp))
    (F ⟨i.val, by have := i.isLt; have := d.hpq; omega⟩)

def mA {N : ℕ} (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) :
    (φ.hom (d.a (Fin.last d.p)) (d.b 0)).Carrier :=
  castBi (HF (gluedCat A B φ))
    (xs_l (⟨d.p, by have := d.hpq; omega⟩ : Fin (N + 1)).castSucc (Fin.last d.p) (by simp))
    (xs_r (⟨d.p, by have := d.hpq; omega⟩ : Fin (N + 1)).succ 0 (by simp))
    (F ⟨d.p, by have := d.hpq; omega⟩)

def gA {N : ℕ} (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) :
    (j : Fin d.q) → (B.hom (d.b j.castSucc) (d.b j.succ)).Carrier := fun j =>
  castBi (HF (gluedCat A B φ))
    (xs_r (⟨d.p + 1 + j.val, by have := j.isLt; have := d.hpq; omega⟩ : Fin (N + 1)).castSucc j.castSucc (by simp))
    (xs_r (⟨d.p + 1 + j.val, by have := j.isLt; have := d.hpq; omega⟩ : Fin (N + 1)).succ j.succ (by simp; omega))
    (F ⟨d.p + 1 + j.val, by have := j.isLt; have := d.hpq; omega⟩)

variable {φ}

theorem ar_fA {N : ℕ} (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) (i : Fin d.p) :
    arA (fA φ d F i) = ar (HF (gluedCat A B φ)) (F ⟨i.val, by have := i.isLt; have := d.hpq; omega⟩) :=
  ar_castBi _ _ _ _

theorem ar_mA {N : ℕ} (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) :
    arP (mA φ d F) = ar (HF (gluedCat A B φ)) (F ⟨d.p, by have := d.hpq; omega⟩) :=
  ar_castBi _ _ _ _

theorem ar_gA {N : ℕ} (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) (j : Fin d.q) :
    arB (gA φ d F j) = ar (HF (gluedCat A B φ)) (F ⟨d.p + 1 + j.val, by have := j.isLt; have := d.hpq; omega⟩) :=
  ar_castBi _ _ _ _

def unshiftAux {N : ℕ} (β : BarHom A B φ N) :
    (x : Fin (N + 2) → (gluedCat A B φ).Obj) → (d : Spl A B N) → x = xsD d →
    ((i : Fin (N + 1)) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) →
    ((extPhi A B φ).hom (x 0) (x (Fin.last (N + 1)))).Carrier
  | _, d, rfl, F => castBi (MF (extPhi A B φ)) (xs0 d.hpq d.a d.b).symm (xsLast d.hpq d.a d.b).symm
      (β.val d.p d.q d.hpq d.a d.b (fA φ d F) (mA φ d F) (gA φ d F))

theorem unshiftAux_eq {N : ℕ} (β : BarHom A B φ N) (d d' : Spl A B N) (h : xsD d = xsD d')
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) :
    unshiftAux β _ d' h F = unshiftAux β _ d rfl F := by
  obtain rfl := xsD_inj h
  rfl

open Classical in
noncomputable def unshiftVal {N : ℕ} (β : BarHom A B φ N) (x : Fin (N + 2) → (gluedCat A B φ).Obj)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    ((extPhi A B φ).hom (x 0) (x (Fin.last (N + 1)))).Carrier :=
  if h : ∃ d : Spl A B N, x = xsD d then unshiftAux β x (Classical.choose h) (Classical.choose_spec h) F
  else ((extPhi A B φ).hom (x 0) (x (Fin.last (N + 1)))).zero

theorem unshiftVal_xs {N : ℕ} (β : BarHom A B φ N) (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) :
    unshiftVal β (xsD d) F = castBi (MF (extPhi A B φ)) (xs0 d.hpq d.a d.b).symm (xsLast d.hpq d.a d.b).symm
      (β.val d.p d.q d.hpq d.a d.b (fA φ d F) (mA φ d F) (gA φ d F)) := by
  have h : ∃ d' : Spl A B N, xsD d = xsD d' := ⟨d, rfl⟩
  unfold unshiftVal
  exact (dif_pos h).trans (unshiftAux_eq β d _ _ F)

theorem unshiftVal_bad {N : ℕ} (β : BarHom A B φ N) (x : Fin (N + 2) → (gluedCat A B φ).Obj)
    (hx : ¬ ∃ d : Spl A B N, x = xsD d)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    unshiftVal β x F = ((extPhi A B φ).hom (x 0) (x (Fin.last (N + 1)))).zero := by
  unfold unshiftVal
  rw [dif_neg hx]

section UpdLemmas
variable {N : ℕ} (d : Spl A B N)
  (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier)

set_option maxHeartbeats 1000000 in
theorem fA_upd (j : Fin (N + 1)) (hj : j.val < d.p) :
    ∃ (i : Fin d.p) (L : LinMap ((gluedCat A B φ).hom (xsD d j.castSucc) (xsD d j.succ))
        (A.hom (d.a i.castSucc) (d.a i.succ))),
      ∀ w, fA φ d (updateSlot F j w) = updateSlot (C := A) (fA φ d F) i (L.toFun w) := by
  refine ⟨⟨j.val, hj⟩, castL (C := gluedCat A B φ) (xs_l _ _ (by simp)) (xs_l _ _ (by simp)), fun w => ?_⟩
  funext i
  apply arA_inj (φ := φ)
  erw [arA_upd, ar_fA, ar_fA, ar_updateSlot]
  simp only [castL]
  by_cases h : i = ⟨j.val, hj⟩
  · subst h
    simp only [if_true]
    exact (ar_castBi _ _ _ _).symm
  · rw [if_neg h, if_neg (by intro h'; apply h; ext; have := congrArg Fin.val h'; simp at this ⊢; omega)]

theorem fA_upd_ne (j : Fin (N + 1)) (hj : d.p ≤ j.val) (w) :
    fA φ d (updateSlot F j w) = fA φ d F := by
  funext i
  apply arA_inj (φ := φ)
  erw [ar_fA, ar_fA, ar_updateSlot, if_neg]
  intro h; simp only [Fin.ext_iff] at h; have := i.isLt; omega

theorem mA_upd (j : Fin (N + 1)) (hj : j.val = d.p) :
    ∃ (L : LinMap ((gluedCat A B φ).hom (xsD d j.castSucc) (xsD d j.succ))
        (φ.hom (d.a (Fin.last d.p)) (d.b 0))),
      ∀ w, mA φ d (updateSlot F j w) = L.toFun w := by
  refine ⟨castL (C := gluedCat A B φ) (xs_l _ _ (by simp [hj])) (xs_r _ _ (by simp [hj])), fun w => ?_⟩
  apply arP_inj (φ := φ)
  erw [ar_mA, ar_updateSlot, if_pos (by ext; exact hj.symm)]
  simp only [castL]
  exact (ar_castBi _ _ _ _).symm

theorem mA_upd_ne (j : Fin (N + 1)) (hj : j.val ≠ d.p) (w) :
    mA φ d (updateSlot F j w) = mA φ d F := by
  apply arP_inj (φ := φ)
  erw [ar_mA, ar_mA, ar_updateSlot, if_neg]
  intro h; simp only [Fin.ext_iff] at h; omega

set_option maxHeartbeats 1000000 in
theorem gA_upd (j : Fin (N + 1)) (hj : d.p < j.val) :
    ∃ (i : Fin d.q) (L : LinMap ((gluedCat A B φ).hom (xsD d j.castSucc) (xsD d j.succ))
        (B.hom (d.b i.castSucc) (d.b i.succ))),
      ∀ w, gA φ d (updateSlot F j w) = updateSlot (C := B) (gA φ d F) i (L.toFun w) := by
  have hq := d.hpq
  refine ⟨⟨j.val - d.p - 1, by have := j.isLt; omega⟩,
    castL (C := gluedCat A B φ) (xs_r _ _ (by simp; omega)) (xs_r _ _ (by simp; omega)), fun w => ?_⟩
  funext i
  apply arB_inj (φ := φ)
  erw [arB_upd, ar_gA, ar_gA, ar_updateSlot]
  simp only [castL]
  by_cases h : i = ⟨j.val - d.p - 1, by have := j.isLt; omega⟩
  · subst h
    simp only [if_true]
    rw [if_pos (by ext; simp; omega)]
    exact (ar_castBi _ _ _ _).symm
  · rw [if_neg h, if_neg (by intro h'; apply h; ext; have := congrArg Fin.val h'; simp at this ⊢; omega)]

theorem gA_upd_ne (j : Fin (N + 1)) (hj : j.val ≤ d.p) (w) :
    gA φ d (updateSlot F j w) = gA φ d F := by
  funext i
  apply arB_inj (φ := φ)
  erw [ar_gA, ar_gA, ar_updateSlot, if_neg]
  intro h; simp only [Fin.ext_iff] at h; omega

end UpdLemmas

section BarSlot
variable {N : ℕ} (β : BarHom A B φ N)

theorem barF_slot (p q : ℕ) (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) (i : Fin p) {V : ModData k}
    (L : LinMap V (A.hom (a i.castSucc) (a i.succ))) :
    IsLin (V := V) (W := φ.hom (a 0) (b (Fin.last q))) (fun w => β.val p q hpq a b (updateSlot (C := A) f i (L.toFun w)) m g) :=
  ⟨fun v₁ v₂ => by simp only [L.map_add, β.map_add_f], fun r v => by simp only [L.map_smul, β.map_smul_f]⟩

theorem barM_lin (p q : ℕ) (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) {V : ModData k}
    (L : LinMap V (φ.hom (a (Fin.last p)) (b 0))) :
    IsLin (V := V) (W := φ.hom (a 0) (b (Fin.last q))) (fun w => β.val p q hpq a b f (L.toFun w) g) :=
  ⟨fun v₁ v₂ => by simp only [L.map_add, β.map_add_m], fun r v => by simp only [L.map_smul, β.map_smul_m]⟩

theorem barG_slot (p q : ℕ) (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) (i : Fin q) {V : ModData k}
    (L : LinMap V (B.hom (b i.castSucc) (b i.succ))) :
    IsLin (V := V) (W := φ.hom (a 0) (b (Fin.last q))) (fun w => β.val p q hpq a b f m (updateSlot (C := B) g i (L.toFun w))) :=
  ⟨fun v₁ v₂ => by simp only [L.map_add, β.map_add_g], fun r v => by simp only [L.map_smul, β.map_smul_g]⟩

theorem unshift_slot (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier)
    (j : Fin (N + 1)) :
    IsLin (V := (gluedCat A B φ).hom (xsD d j.castSucc) (xsD d j.succ))
      (W := (extPhi A B φ).hom (xsD d 0) (xsD d (Fin.last (N + 1))))
      (fun w => unshiftVal β (xsD d) (updateSlot F j w)) := by
  simp only [unshiftVal_xs]
  rcases lt_trichotomy j.val d.p with h | h | h
  · obtain ⟨i, L, hL⟩ := fA_upd d F j h
    simp only [hL, mA_upd_ne d F j (by omega), gA_upd_ne d F j (by omega)]
    exact isLin_comp (castLM (extPhi A B φ) (xs0 d.hpq d.a d.b).symm (xsLast d.hpq d.a d.b).symm) (barF_slot β d.p d.q d.hpq d.a d.b (fA φ d F) (mA φ d F) (gA φ d F) i L)
  · obtain ⟨L, hL⟩ := mA_upd d F j h
    simp only [hL, fA_upd_ne d F j (by omega), gA_upd_ne d F j (by omega)]
    exact isLin_comp (castLM (extPhi A B φ) (xs0 d.hpq d.a d.b).symm (xsLast d.hpq d.a d.b).symm) (barM_lin β d.p d.q d.hpq d.a d.b (fA φ d F) (gA φ d F) L)
  · obtain ⟨i, L, hL⟩ := gA_upd d F j h
    simp only [hL, mA_upd_ne d F j (by omega), fA_upd_ne d F j (by omega)]
    exact isLin_comp (castLM (extPhi A B φ) (xs0 d.hpq d.a d.b).symm (xsLast d.hpq d.a d.b).symm) (barG_slot β d.p d.q d.hpq d.a d.b (fA φ d F) (mA φ d F) (gA φ d F) i L)

noncomputable def unshiftC : HHCochain (gluedCat A B φ) (extPhi A B φ) (N + 1) where
  val := unshiftVal β
  map_add x F j v₁ v₂ := by
    by_cases hx : ∃ d : Spl A B N, x = xsD d
    · obtain ⟨d, rfl⟩ := hx
      exact (unshift_slot β d F j).1 v₁ v₂
    · rw [unshiftVal_bad β x hx, unshiftVal_bad β x hx, unshiftVal_bad β x hx, ModData.zero_add]
  map_smul x F j r v := by
    by_cases hx : ∃ d : Spl A B N, x = xsD d
    · obtain ⟨d, rfl⟩ := hx
      exact (unshift_slot β d F j).2 r v
    · rw [unshiftVal_bad β x hx, unshiftVal_bad β x hx, msmul_zero]

end BarSlot

section RoundTrip
variable {N : ℕ}

theorem extPhi_triv (s t : Sum A.Obj B.Obj) (h : ¬ (s.isLeft = true ∧ t.isRight = true))
    (v : ((extPhi A B φ).hom s t).Carrier) : v = ((extPhi A B φ).hom s t).zero := by
  cases s <;> cases t <;> simp at h <;> rfl

open Classical in
theorem bad_zero (α : HHCochain (gluedCat A B φ) (extPhi A B φ) (N + 1))
    (x : Fin (N + 2) → (gluedCat A B φ).Obj) (hx : ¬ ∃ d : Spl A B N, x = xsD d)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (x i.castSucc) (x i.succ)).Carrier) :
    α.val x F = ((extPhi A B φ).hom (x 0) (x (Fin.last (N + 1)))).zero := by
  by_cases h0 : (x 0).isLeft = true ∧ (x (Fin.last (N + 1))).isRight = true
  · by_cases hsw : ∃ i : Fin (N + 1), (x i.castSucc).isRight = true ∧ (x i.succ).isLeft = true
    · exact cochain_switch_zero A B φ α x F hsw
    · exfalso
      push Not at hsw
      have step : ∀ i : Fin (N + 1), (x i.castSucc).isRight = true → (x i.succ).isRight = true := by
        intro i hi
        have := hsw i hi
        cases hx' : x i.succ <;> simp_all
      have closed : ∀ (r : ℕ) (hr : r < N + 2), (x ⟨r, hr⟩).isRight = true →
          ∀ (e : ℕ) (he : r + e < N + 2), (x ⟨r + e, he⟩).isRight = true := by
        intro r hr hxr e
        induction e with
        | zero => intro _; exact hxr
        | succ e ih =>
          intro he
          have := step ⟨r + e, by omega⟩ (ih (by omega))
          exact this
      have hex : ∃ r, ∃ hr : r < N + 2, (x ⟨r, hr⟩).isRight = true := ⟨N + 1, by omega, h0.2⟩
      let r := Nat.find hex
      obtain ⟨hr, hxr⟩ := Nat.find_spec hex
      have hmin : ∀ i (hi : i < N + 2), i < r → (x ⟨i, hi⟩).isLeft = true := by
        intro i hi hir
        have := Nat.find_min hex hir
        push Not at this
        have := this hi
        cases hx' : x ⟨i, hi⟩ <;> simp_all
      have hr1 : 1 ≤ r := by
        by_contra hc
        have : r = 0 := by omega
        have h1 : (x ⟨r, hr⟩).isRight = true := hxr
        have e : (⟨r, hr⟩ : Fin (N + 2)) = 0 := Fin.ext (by simp [this])
        rw [e] at h1
        cases hx' : x 0 <;> simp_all
      have hright : ∀ i (hi : i < N + 2), r ≤ i → (x ⟨i, hi⟩).isRight = true := by
        intro i hi hri
        have := closed r hr hxr (i - r) (by omega)
        have e : (⟨r + (i - r), by omega⟩ : Fin (N + 2)) = ⟨i, hi⟩ := Fin.ext (by simp; omega)
        rw [e] at this; exact this
      apply hx
      refine ⟨⟨r - 1, N - (r - 1), by omega,
        fun i => (x ⟨i.val, by have := i.isLt; omega⟩).getLeft (hmin _ _ (by have := i.isLt; omega)),
        fun j => (x ⟨r - 1 + 1 + j.val, by have := j.isLt; omega⟩).getRight (hright _ _ (by omega))⟩, ?_⟩
      funext i
      simp only [xsD, xs]
      split
      · exact (Sum.inl_getLeft _ _).symm
      · rename_i hi
        have e : (⟨r - 1 + 1 + (i.val - (r - 1) - 1), by omega⟩ : Fin (N + 2)) = i := Fin.ext (by simp only; omega)
        exact (congrArg x e).symm.trans (Sum.inr_getRight _ _).symm
  · exact extPhi_triv _ _ h0 _

theorem fA_Fs {p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) :
    fA φ ⟨p, q, hpq, a, b⟩ (Fs hpq a b f m g) = f := by
  funext i
  apply arA_inj (φ := φ)
  erw [ar_fA, ar_Fs, dif_pos i.isLt]

theorem mA_Fs {p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) :
    mA φ ⟨p, q, hpq, a, b⟩ (Fs hpq a b f m g) = m := by
  apply arP_inj (φ := φ)
  erw [ar_mA, ar_Fs, dif_neg (lt_irrefl p), dif_pos rfl]

theorem gA_Fs {p q : ℕ} (hpq : p + q = N) (a : Fin (p + 1) → A.Obj) (b : Fin (q + 1) → B.Obj)
    (f : (i : Fin p) → (A.hom (a i.castSucc) (a i.succ)).Carrier)
    (m : (φ.hom (a (Fin.last p)) (b 0)).Carrier)
    (g : (j : Fin q) → (B.hom (b j.castSucc) (b j.succ)).Carrier) :
    gA φ ⟨p, q, hpq, a, b⟩ (Fs hpq a b f m g) = g := by
  funext j
  apply arB_inj (φ := φ)
  have hj : j.val < q := j.isLt
  erw [ar_gA, ar_Fs, dif_neg (show ¬ (p + 1 + j.val < p) by omega), dif_neg (show ¬ (p + 1 + j.val = p) by omega)]
  have e : (⟨p + 1 + j.val - p - 1, by omega⟩ : Fin q) = j := Fin.ext (by simp only; omega)
  exact congrArg (fun t => arB (φ := φ) (g t)) e

theorem Fs_fA (d : Spl A B N)
    (F : (i : Fin (N + 1)) → ((gluedCat A B φ).hom (xsD d i.castSucc) (xsD d i.succ)).Carrier) :
    Fs d.hpq d.a d.b (fA φ d F) (mA φ d F) (gA φ d F) = F := by
  funext i
  apply ar_inj (F := HF (gluedCat A B φ))
  erw [ar_Fs]
  split_ifs with h1 h2
  · exact ar_fA d F _
  · erw [ar_mA]
    have e : (⟨d.p, by have := d.hpq; omega⟩ : Fin (N + 1)) = i := Fin.ext h2.symm
    exact congrArg (fun t => ar (HF (gluedCat A B φ)) (F t)) e
  · erw [ar_gA]
    have e : (⟨d.p + 1 + (i.val - d.p - 1), by have := i.isLt; have := d.hpq; omega⟩ : Fin (N + 1)) = i :=
      Fin.ext (by simp only; omega)
    exact congrArg (fun t => ar (HF (gluedCat A B φ)) (F t)) e

theorem shift_unshift (β : BarHom A B φ N) : shiftC (unshiftC β) = β := by
  apply barHom_ext
  intro p q hpq a b f m g
  show castBi (MF (extPhi A B φ)) (xs0 hpq a b) (xsLast hpq a b)
    (unshiftVal β (xsD ⟨p, q, hpq, a, b⟩) (Fs hpq a b f m g)) = _
  erw [unshiftVal_xs]
  simp only [fA_Fs, mA_Fs, gA_Fs]
  apply ar_inj (F := MF (extPhi A B φ))
  erw [ar_castBi, ar_castBi]

theorem unshift_shift (α : HHCochain (gluedCat A B φ) (extPhi A B φ) (N + 1)) : unshiftC (shiftC α) = α := by
  apply cochain_ext
  intro x F
  show unshiftVal (shiftC α) x F = α.val x F
  by_cases hx : ∃ d : Spl A B N, x = xsD d
  · obtain ⟨d, rfl⟩ := hx
    erw [unshiftVal_xs]
    apply ar_inj (F := MF (extPhi A B φ))
    erw [ar_castBi]
    show ar (MF (extPhi A B φ)) (a := Sum.inl (d.a 0)) (b := Sum.inr (d.b (Fin.last d.q)))
      (shiftVal α d.p d.q d.hpq d.a d.b (fA φ d F) (mA φ d F) (gA φ d F)) = _
    unfold shiftVal
    erw [ar_castBi]
    exact congrArg (fun G => ar (MF (extPhi A B φ)) (α.val (xsD d) G)) (Fs_fA d F)
  · rw [unshiftVal_bad _ x hx, bad_zero α x hx F]

noncomputable def shiftIsoE (N : ℕ) : LinEquiv (HHCochainMod (gluedCat A B φ) (extPhi A B φ) (N + 1))
    (BarHomMod A B φ N) :=
  linEquivOfBij (shiftL N)
    (fun α₁ α₂ h => by
      have := congrArg unshiftC h
      exact (unshift_shift α₁).symm.trans (this.trans (unshift_shift α₂)))
    (fun β => ⟨unshiftC β, shift_unshift β⟩)

theorem shiftIsoE_val (N : ℕ) (α : HHCochain (gluedCat A B φ) (extPhi A B φ) (N + 1)) :
    (shiftIsoE N).toMap.toFun α = shiftC α := rfl

end RoundTrip

end Unshift
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section D0Mixed
variable {k : CommRingData} {A B : LinearCat k} {φ : Bimodule A B}

theorem beta_congr {C : LinearCat k} {M : Bimodule C C} {n : Nat} (β : HHCochain C M n)
    {x x' : Fin (n + 1) → C.Obj} (h : x = x')
    (f : (i : Fin n) → (C.hom (x i.castSucc) (x i.succ)).Carrier)
    (f' : (i : Fin n) → (C.hom (x' i.castSucc) (x' i.succ)).Carrier)
    (hf : ∀ i, ar (HF C) (f i) = ar (HF C) (f' i)) :
    ar (MF M) (β.val x f) = ar (MF M) (β.val x' f') := by
  subst h
  obtain rfl : f = f' := funext fun i => ar_inj (hf i)
  rfl

theorem castBi_add3 {C : LinearCat k} (M : Bimodule C C) {s s' t t' : C.Obj} (hs : s = s') (ht : t = t')
    (u v w : (M.hom s t).Carrier) :
    castBi (MF M) hs ht ((M.hom s t).add ((M.hom s t).add u v) w) =
      (M.hom s' t').add ((M.hom s' t').add (castBi (MF M) hs ht u) (castBi (MF M) hs ht v)) (castBi (MF M) hs ht w) := by
  subst hs; subst ht; rfl

theorem castBi_zero0 {C : LinearCat k} (M : Bimodule C C) {s s' t t' : C.Obj} (hs : s = s') (ht : t = t')
    (g : Fin 0 → (M.hom s t).Carrier) :
    castBi (MF M) hs ht ((M.hom s t).finSum 0 g) = (M.hom s' t').zero := by
  subst hs; subst ht; rfl

theorem castBi_sign1 {C : LinearCat k} (M : Bimodule C C) {s s' t t' : C.Obj} (hs : s = s') (ht : t = t')
    (u : (M.hom s t).Carrier) :
    castBi (MF M) hs ht ((M.hom s t).signSmul (0 + 1) u) = (M.hom s' t').neg (castBi (MF M) hs ht u) := by
  subst hs; subst ht; rfl

theorem d0_mixed (β : HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0)
    (a : A.Obj) (b : B.Obj) (m : (φ.hom a b).Carrier) :
    castBi (MF (diagBimodule (gluedCat A B φ))) (xs0 (N := 0) rfl (fun _ => a) (fun _ => b))
      (xsLast (N := 0) rfl (fun _ => a) (fun _ => b))
      (cochainCoboundaryVal (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 0 β
        (xs A B 0 0 rfl (fun _ => a) (fun _ => b))
        (Fs (φ := φ) rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j))) =
    (φ.hom a b).sub (φ.actR m (β.val (fun _ => Sum.inr b) (fun i => Fin.elim0 i)))
      (φ.actL (β.val (fun _ => Sum.inl a) (fun i => Fin.elim0 i)) m) := by
  set X := xs A B 0 0 rfl (fun _ => a) (fun _ => b) with hXdef
  set F := Fs (φ := φ) rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) with hFdef
  have hX1 : (fun i : Fin 1 => X i.succ) = fun _ => Sum.inr b := by
    funext i; exact xs_r _ 0 (by have := i.isLt; simp)
  have hX0 : (fun i : Fin 1 => X i.castSucc) = fun _ => Sum.inl a := by
    funext i; exact xs_l _ 0 (by have := i.isLt; simp)
  have hF0 : ar (HF (gluedCat A B φ)) (F 0) = arP m := by
    rw [hFdef]; erw [ar_Fs]; rfl
  have hFl : ar (HF (gluedCat A B φ)) (F (Fin.last 0)) = arP m := hF0
  have hT0 : castBi (MF (diagBimodule (gluedCat A B φ))) (xs0 (N := 0) rfl (fun _ => a) (fun _ => b))
      (xsLast (N := 0) rfl (fun _ => a) (fun _ => b))
      ((diagBimodule (gluedCat A B φ)).actL (F 0) (β.val (fun i => X i.succ) (fun i => F i.succ))) =
      φ.actR m (β.val (fun _ => Sum.inr b) (fun i => Fin.elim0 i)) := by
    apply ar_inj (F := MF (diagBimodule (gluedCat A B φ)))
    erw [ar_castBi, ar_actL, hF0, beta_congr β hX1 _ (fun i => Fin.elim0 i) (fun i => i.elim0)]
  have hTL : castBi (MF (diagBimodule (gluedCat A B φ))) (xs0 (N := 0) rfl (fun _ => a) (fun _ => b))
      (xsLast (N := 0) rfl (fun _ => a) (fun _ => b))
      ((diagBimodule (gluedCat A B φ)).actR (β.val (fun i => X i.castSucc) (fun i => F i.castSucc)) (F (Fin.last 0))) =
      φ.actL (β.val (fun _ => Sum.inl a) (fun i => Fin.elim0 i)) m := by
    apply ar_inj (F := MF (diagBimodule (gluedCat A B φ)))
    erw [ar_castBi, ar_actR, hFl, beta_congr β hX0 _ (fun i => Fin.elim0 i) (fun i => i.elim0)]
    exact (ar_actR (diagBimodule (gluedCat A B φ)) (a := Sum.inl a) (b := Sum.inl a) (c := Sum.inr b) _ m).symm
  simp only [cochainCoboundaryVal]
  erw [castBi_add3, hT0, castBi_zero0, castBi_sign1, hTL, mzero_add]
  rfl

end D0Mixed
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section Gen
variable {k : CommRingData}

def idE (M : ModData k) : LinEquiv M M := ⟨idMap M, idMap M, fun _ => rfl, fun _ => rfl⟩

def symmE {M N : ModData k} (e : LinEquiv M N) : LinEquiv N M := ⟨e.invMap, e.toMap, e.right_inv, e.left_inv⟩

theorem mzero_unique {M : ModData k} (h : ∀ x : M.Carrier, x = M.zero) (x y : M.Carrier) : x = y :=
  (h x).trans (h y).symm

/-- from exactness: if the next term is trivial then g is onto-everything kernel -/
theorem bij_of_exact {M1 M2 M3 N1 N0 : ModData k} (f : LinMap M2 M3) (j : LinMap N1 M2) (δ : LinMap M3 N0)
    (hj : IsExactAt j f) (hδ : IsExactAt f δ) (hN1 : ∀ x : N1.Carrier, x = N1.zero)
    (hN0 : ∀ x : N0.Carrier, x = N0.zero) :
    (∀ a b, f.toFun a = f.toFun b → a = b) ∧ (∀ y, ∃ x, f.toFun x = y) := by
  refine ⟨fun a b h => ?_, fun y => hδ.2 y (hN0 _)⟩
  letI := grp M2; letI := grp M3
  have h1 : f.toFun (M2.sub a b) = M3.zero := by rw [lmap_sub, h, msub_self]
  obtain ⟨e, he⟩ := hj.2 _ h1
  rw [hN1 e, lmap_zero] at he
  have : M2.sub a b = M2.zero := he.symm
  rw [gsub, gzero, sub_eq_zero] at this
  exact this

theorem inj_of_exact0 {M2 M3 : ModData k} (f : LinMap M2 M3) (hf : ∀ a b, f.toFun a = f.toFun b → a = b)
    {N0 : ModData k} (δ : LinMap M3 N0) (hδ : IsExactAt f δ) (hN0 : ∀ x : N0.Carrier, x = N0.zero) :
    (∀ a b, f.toFun a = f.toFun b → a = b) ∧ (∀ y, ∃ x, f.toFun x = y) :=
  ⟨hf, fun y => hδ.2 y (hN0 _)⟩

end Gen

section LES3
variable {k : CommRingData} {K Q P : ℕ → ModData k}
  {dK : ∀ n, LinMap (K n) (K (n + 1))} {dQ : ∀ n, LinMap (Q n) (Q (n + 1))}
  {dP : ∀ n, LinMap (P n) (P (n + 1))}
  {ι : ∀ n, LinMap (P n) (K n)} {π : ∀ n, LinMap (K n) (Q n)}
  (S : SESData K Q P dK dQ dP ι π)

theorem piH0_inj' {Y' : ModData k} (ci : LinMap Y' (Q 0)) (hci : ∀ d, ci.toFun d = (Q 0).zero)
    (him : ∀ d, ∃ d', ci.toFun d' = (π 0).toFun ((zeroLinMap (zeroMod k) (K 0)).toFun d)) (x₁ x₂ : _)
    (h : (piH' S 0 (zeroLinMap (zeroMod k) (K 0)) ci him).toFun x₁ =
      (piH' S 0 (zeroLinMap (zeroMod k) (K 0)) ci him).toFun x₂) : x₁ = x₂ := by
  induction x₁ using Quot.ind with | _ v₁ =>
  induction x₂ using Quot.ind with | _ v₂ =>
  obtain ⟨d, hd⟩ := hrel_of_eq h
  have h1 : (π 0).toFun ((K 0).sub v₁.1 v₂.1) = (Q 0).zero := by rw [lmap_sub]; rw [hci] at hd; exact hd.symm
  obtain ⟨t, ht⟩ := (S.exact 0).2 _ h1
  rw [S.P0 t, lmap_zero] at ht
  exact hmk_eq () ht

end LES3

end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section P34
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

abbrev KK (n : ℕ) := HHCochainMod (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) n
abbrev QQ (n : ℕ) := prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)
abbrev PP (n : ℕ) := HHCochainMod (gluedCat A B φ) (extPhi A B φ) n

def dQQ (n : ℕ) : LinMap (QQ A B n) (QQ A B (n + 1)) :=
  prodL (dmap (diagBimodule A) n) (dmap (diagBimodule B) n)

theorem sesD : SESData (KK A B φ) (QQ A B) (PP A B φ) (fun n => dmap (diagBimodule (gluedCat A B φ)) n)
    (dQQ A B) (fun n => dmap (extPhi A B φ) n) (iotaC A B φ) (piC A B φ) where
  inj n := (cochain_SES A B φ n).1
  surj n := (cochain_SES A B φ n).2.1
  exact n := (cochain_SES A B φ n).2.2
  comm_ι n u := push_d (iotaHom A B φ) n u
  comm_π n v := Prod.ext (resA_d A B φ n v) (resB_d A B φ n v)
  ddK n x := dd_zero _ n x
  ddQ n x := Prod.ext (dd_zero _ n x.1) (dd_zero _ n x.2)
  ddP n x := dd_zero _ n x
  P0 := cochain0_extPhi_zero A B φ

noncomputable abbrev sh (n : ℕ) := shiftIsoE (A := A) (B := B) (φ := φ) n

noncomputable def dBar (n : ℕ) : LinMap (BarHomMod A B φ n) (BarHomMod A B φ (n + 1)) :=
  compL (sh A B φ (n + 1)).toMap (compL (dmap (extPhi A B φ) (n + 1)) (sh A B φ n).invMap)

theorem dBar_sh (n : ℕ) (x : (PP A B φ (n + 1)).Carrier) :
    (dBar A B φ n).toFun ((sh A B φ n).toMap.toFun x) =
      (sh A B φ (n + 1)).toMap.toFun ((dmap (extPhi A B φ) (n + 1)).toFun x) := by
  show (sh A B φ (n + 1)).toMap.toFun ((dmap (extPhi A B φ) (n + 1)).toFun
    ((sh A B φ n).invMap.toFun ((sh A B φ n).toMap.toFun x))) = _
  rw [(sh A B φ n).left_inv]

theorem inv_dBar (n : ℕ) (y : (BarHomMod A B φ n).Carrier) :
    (sh A B φ (n + 1)).invMap.toFun ((dBar A B φ n).toFun y) =
      (dmap (extPhi A B φ) (n + 1)).toFun ((sh A B φ n).invMap.toFun y) :=
  (sh A B φ (n + 1)).left_inv _

theorem dBar_dd (n : ℕ) (x : (BarHomMod A B φ n).Carrier) :
    (dBar A B φ (n + 1)).toFun ((dBar A B φ n).toFun x) = (BarHomMod A B φ (n + 2)).zero := by
  show (sh A B φ (n + 2)).toMap.toFun ((dmap (extPhi A B φ) (n + 2)).toFun
    ((sh A B φ (n + 1)).invMap.toFun ((dBar A B φ n).toFun x))) = _
  rw [inv_dBar, dd_zero, lmap_zero]

theorem dBar_shift (n : ℕ) (u : (PP A B φ (n + 1)).Carrier) :
    (sh A B φ (n + 1)).toMap.toFun ((dmap (extPhi A B φ) (n + 1)).toFun u) =
      (dBar A B φ n).toFun ((sh A B φ n).toMap.toFun u) := (dBar_sh A B φ n u).symm

noncomputable def eP : (n : ℕ) → LinEquiv (HomologyMod (dmap (extPhi A B φ) n) (dmap (extPhi A B φ) (n + 1)))
    (HX (BarHomMod A B φ) (dBar A B φ) n)
  | 0 => hequiv _ _ (zeroLinMap (zeroMod k) _) (dBar A B φ 0) (sh A B φ 0)
      (fun x hx => by rw [dBar_sh, hx, lmap_zero])
      (fun d => ⟨(zeroMod k).zero, by
        rw [cochain0_extPhi_zero A B φ d, lmap_zero, lmap_zero (dmap (extPhi A B φ) 0)]; exact (lmap_zero (sh A B φ 0).toMap).symm⟩)
      (fun y hy => by rw [← inv_dBar, hy, lmap_zero])
      (fun d => ⟨(PP A B φ 0).zero, by
        rw [lmap_zero]; exact (lmap_zero (sh A B φ 0).invMap).symm⟩)
  | m + 1 => hequiv _ _ (dBar A B φ m) (dBar A B φ (m + 1)) (sh A B φ (m + 1))
      (fun x hx => by rw [dBar_sh, hx, lmap_zero])
      (fun d => ⟨(sh A B φ m).toMap.toFun d, dBar_sh A B φ m d⟩)
      (fun y hy => by rw [← inv_dBar, hy, lmap_zero])
      (fun d => ⟨(sh A B φ m).invMap.toFun d, (inv_dBar A B φ m d).symm⟩)

def ciQ0 : LinMap (prodMod (zeroMod k) (zeroMod k)) (QQ A B 0) :=
  prodL (zeroLinMap (zeroMod k) _) (zeroLinMap (zeroMod k) _)

def eQ0 := prodH (zeroLinMap (zeroMod k) (HHCochainMod A (diagBimodule A) 0)) (dmap (diagBimodule A) 0)
  (zeroLinMap (zeroMod k) (HHCochainMod B (diagBimodule B) 0)) (dmap (diagBimodule B) 0)

def eQS (m : ℕ) := prodH (dmap (diagBimodule A) m) (dmap (diagBimodule A) (m + 1))
  (dmap (diagBimodule B) m) (dmap (diagBimodule B) (m + 1))

theorem him0 : ∀ d, ∃ d', (ciQ0 A B).toFun d' =
    (piC A B φ 0).toFun ((zeroLinMap (zeroMod k) (KK A B φ 0)).toFun d) :=
  fun _ => ⟨(prodMod (zeroMod k) (zeroMod k)).zero, (lmap_zero (piC A B φ 0)).symm⟩

theorem hbi0 : ∀ y, ∃ w, (piC A B φ 0).toFun w = (ciQ0 A B).toFun y ∧
    (dmap (diagBimodule (gluedCat A B φ)) 0).toFun w = (KK A B φ 1).zero :=
  fun _ => ⟨(KK A B φ 0).zero, lmap_zero _, lmap_zero _⟩

theorem hbiS (m : ℕ) : ∀ y, ∃ w, (piC A B φ (m + 1)).toFun w = (dQQ A B m).toFun y ∧
    (dmap (diagBimodule (gluedCat A B φ)) (m + 1)).toFun w = (KK A B φ (m + 2)).zero := fun y => by
  obtain ⟨v, hv⟩ := (sesD A B φ).surj m y
  exact ⟨(dmap _ m).toFun v, by rw [(sesD A B φ).comm_π, hv], (sesD A B φ).ddK m v⟩

theorem himS (m : ℕ) : ∀ d, ∃ d', (dQQ A B m).toFun d' =
    (piC A B φ (m + 1)).toFun ((dmap (diagBimodule (gluedCat A B φ)) m).toFun d) :=
  fun d => ⟨(piC A B φ m).toFun d, ((sesD A B φ).comm_π m d).symm⟩

noncomputable def piHn : (n : ℕ) → LinMap (HX (KK A B φ) (fun n => dmap (diagBimodule (gluedCat A B φ)) n) n)
    (prodMod (HX (HHCochainMod A (diagBimodule A)) (fun n => dmap (diagBimodule A) n) n)
      (HX (HHCochainMod B (diagBimodule B)) (fun n => dmap (diagBimodule B) n) n))
  | 0 => compL (eQ0 A B).toMap (compL (piH' (sesD A B φ) 0 _ (ciQ0 A B) (him0 A B φ)) (idE _).toMap)
  | m + 1 => compL (eQS A B m).toMap (compL (piH' (sesD A B φ) (m + 1) _ (dQQ A B m) (himS A B φ m)) (idE _).toMap)

noncomputable def deltaHn : (n : ℕ) →
    LinMap (prodMod (HX (HHCochainMod A (diagBimodule A)) (fun n => dmap (diagBimodule A) n) n)
      (HX (HHCochainMod B (diagBimodule B)) (fun n => dmap (diagBimodule B) n) n))
      (HX (BarHomMod A B φ) (dBar A B φ) n)
  | 0 => compL (eP A B φ 0).toMap (compL (deltaH' (sesD A B φ) 0 (ciQ0 A B) (hbi0 A B φ)) (eQ0 A B).invMap)
  | m + 1 => compL (eP A B φ (m + 1)).toMap
      (compL (deltaH' (sesD A B φ) (m + 1) (dQQ A B m) (hbiS A B φ m)) (eQS A B m).invMap)

noncomputable def jHn (n : ℕ) : LinMap (HX (BarHomMod A B φ) (dBar A B φ) n)
    (HX (KK A B φ) (fun n => dmap (diagBimodule (gluedCat A B φ)) n) (n + 1)) :=
  compL (idE _).toMap (compL (jH (sesD A B φ) n) (eP A B φ n).invMap)

theorem ex1 (n : ℕ) : IsExactAt (piHn A B φ n) (deltaHn A B φ n) := by
  cases n with
  | zero =>
    exact exact_transport (exact_Q (sesD A B φ) 0 _ (ciQ0 A B) (him0 A B φ) (hbi0 A B φ))
      (idE _) (eQ0 A B) (eP A B φ 0)
  | succ m =>
    exact exact_transport (exact_Q (sesD A B φ) (m + 1) _ (dQQ A B m) (himS A B φ m) (hbiS A B φ m))
      (idE _) (eQS A B m) (eP A B φ (m + 1))

theorem ex2 (n : ℕ) : IsExactAt (deltaHn A B φ n) (jHn A B φ n) := by
  cases n with
  | zero =>
    exact exact_transport (exact_P (sesD A B φ) 0 (ciQ0 A B) (hbi0 A B φ))
      (symmE (eQ0 A B)) (eP A B φ 0) (idE _)
  | succ m =>
    exact exact_transport (exact_P (sesD A B φ) (m + 1) (dQQ A B m) (hbiS A B φ m))
      (symmE (eQS A B m)) (eP A B φ (m + 1)) (idE _)

theorem ex3 (n : ℕ) : IsExactAt (jHn A B φ n) (piHn A B φ (n + 1)) :=
  exact_transport (exact_K (sesD A B φ) n) (symmE (eP A B φ n)) (idE _) (eQS A B n)

theorem piH0_injective (x₁ x₂ : _) (h : (piHn A B φ 0).toFun x₁ = (piHn A B φ 0).toFun x₂) : x₁ = x₂ := by
  have h' := congrArg (eQ0 A B).invMap.toFun h
  change (eQ0 A B).invMap.toFun ((eQ0 A B).toMap.toFun _) = (eQ0 A B).invMap.toFun ((eQ0 A B).toMap.toFun _) at h'
  rw [(eQ0 A B).left_inv, (eQ0 A B).left_inv] at h'
  exact piH0_inj' (sesD A B φ) (ciQ0 A B) (fun _ => rfl) (him0 A B φ) x₁ x₂ h'

end P34
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section P34b
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

theorem delta0_formula
    (zA : { α : HHCochain A (diagBimodule A) 0 // (dmap (diagBimodule A) 0).toFun α = (HHCochainMod A (diagBimodule A) 1).zero })
    (zB : { β : HHCochain B (diagBimodule B) 0 // (dmap (diagBimodule B) 0).toFun β = (HHCochainMod B (diagBimodule B) 1).zero }) :
    ∃ (w : { γ : BarHom A B φ 0 // (dBar A B φ 0).toFun γ = (BarHomMod A B φ 1).zero }),
      (deltaHn A B φ 0).toFun (Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dmap (diagBimodule A) 0)) zA,
                    Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dmap (diagBimodule B) 0)) zB) =
        Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dBar A B φ 0)) w ∧
      ∀ (a : A.Obj) (b : B.Obj) (m : (φ.hom a b).Carrier),
        w.val.val 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) =
          (φ.hom a b).sub
            (φ.actR m (zB.val.val (fun _ => b) (fun i => Fin.elim0 i)))
            (φ.actL (zA.val.val (fun _ => a) (fun i => Fin.elim0 i)) m) := by
  let S := sesD A B φ
  let z : { z : (QQ A B 0).Carrier // (dQQ A B 0).toFun z = (QQ A B 1).zero } :=
    ⟨(zA.val, zB.val), Prod.ext zA.2 zB.2⟩
  let v := sect A B φ zA.val zB.val
  have hv : (piC A B φ 0).toFun v = z.1 :=
    Prod.ext (cochain_ext _ fun a f => sectVal_inl A B φ zA.val zB.val a f)
      (cochain_ext _ fun b f => sectVal_inr A B φ zA.val zB.val b f)
  obtain ⟨u, hu⟩ := (S.exact 1).2 ((dmap (diagBimodule (gluedCat A B φ)) 0).toFun v)
    ((S.comm_π 0 v).trans (by show (dQQ A B 0).toFun ((piC A B φ 0).toFun v) = _; rw [hv]; exact z.2))
  have hc : (dBar A B φ 0).toFun ((sh A B φ 0).toMap.toFun u) = (BarHomMod A B φ 1).zero := by
    rw [dBar_sh, ses_cocycle S 0 v u hu, lmap_zero]
  refine ⟨⟨(sh A B φ 0).toMap.toFun u, hc⟩, ?_, ?_⟩
  · show (eP A B φ 0).toMap.toFun (Quot.mk _ (delta0 S 0 z)) = _
    rw [delta0_char S 0 z v u hv hu]
    rfl
  · intro a b m
    have h3 := congrArg (fun γ : HHCochain (gluedCat A B φ) (diagBimodule (gluedCat A B φ)) 1 =>
      castBi (MF (diagBimodule (gluedCat A B φ))) (xs0 (N := 0) rfl (fun _ => a) (fun _ => b))
        (xsLast (N := 0) rfl (fun _ => a) (fun _ => b))
        (γ.val (xs A B 0 0 rfl (fun _ => a) (fun _ => b))
          (Fs (φ := φ) rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j)))) hu
    have h4 := d0_mixed v a b m
    have hs1 : v.val (fun _ => Sum.inr b) (fun i => Fin.elim0 i) = zB.val.val (fun _ => b) (fun i => Fin.elim0 i) :=
      sectVal_inr A B φ zA.val zB.val (fun _ => b) _
    have hs2 : v.val (fun _ => Sum.inl a) (fun i => Fin.elim0 i) = zA.val.val (fun _ => a) (fun i => Fin.elim0 i) :=
      sectVal_inl A B φ zA.val zB.val (fun _ => a) _
    rw [hs1, hs2] at h4
    refine Eq.trans ?_ (h3.trans h4)
    exact (castBi_push (iotaHom A B φ) (xs0 (N := 0) rfl (fun _ => a) (fun _ => b))
      (xsLast (N := 0) rfl (fun _ => a) (fun _ => b))
      (u.val (xs A B 0 0 rfl (fun _ => a) (fun _ => b))
        (Fs (φ := φ) rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j)))).symm

theorem hom_triv {M1 M2 M3 : ModData k} (bi : LinMap M1 M2) (bo : LinMap M2 M3)
    (h : ∀ x : M2.Carrier, x = M2.zero) (x : (HomologyMod bi bo).Carrier) : x = (HomologyMod bi bo).zero := by
  induction x using Quot.ind with | _ z =>
  rw [hzero_eq]; exact congrArg _ (Subtype.ext (h z.val))

theorem bar_triv (hφ : ∀ a b (m : (φ.hom a b).Carrier), m = (φ.hom a b).zero) (n : ℕ)
    (γ : (BarHomMod A B φ n).Carrier) : γ = (BarHomMod A B φ n).zero :=
  barHom_ext fun _ _ _ _ _ _ _ _ => hφ _ _ _

theorem extH_triv (hφ : ∀ a b (m : (φ.hom a b).Carrier), m = (φ.hom a b).zero) (n : ℕ)
    (x : (HX (BarHomMod A B φ) (dBar A B φ) n).Carrier) : x = (HX (BarHomMod A B φ) (dBar A B φ) n).zero := by
  cases n with
  | zero => exact hom_triv _ _ (bar_triv A B φ hφ 0) x
  | succ m => exact hom_triv _ _ (bar_triv A B φ hφ (m + 1)) x

theorem part5a (hφ : ∀ a b (m : (φ.hom a b).Carrier), m = (φ.hom a b).zero) (n : ℕ) :
    Nonempty (LinEquiv (HX (KK A B φ) (fun n => dmap (diagBimodule (gluedCat A B φ)) n) n)
      (prodMod (HX (HHCochainMod A (diagBimodule A)) (fun n => dmap (diagBimodule A) n) n)
        (HX (HHCochainMod B (diagBimodule B)) (fun n => dmap (diagBimodule B) n) n))) := by
  cases n with
  | zero =>
    exact ⟨linEquivOfBij (piHn A B φ 0) (piH0_injective A B φ)
      (fun y => (ex1 A B φ 0).2 y (extH_triv A B φ hφ 0 _))⟩
  | succ m =>
    have h := bij_of_exact (M1 := zeroMod k) (piHn A B φ (m + 1)) (jHn A B φ m) (deltaHn A B φ (m + 1)) (ex3 A B φ m)
      (ex1 A B φ (m + 1)) (extH_triv A B φ hφ m) (extH_triv A B φ hφ (m + 1))
    exact ⟨linEquivOfBij (piHn A B φ (m + 1)) h.1 h.2⟩

set_option maxHeartbeats 1000000 in
theorem part34 :
    let C := gluedCat A B φ;
      (∃ (dC : ∀ n, LinMap (HHCochainMod C (diagBimodule C) n) (HHCochainMod C (diagBimodule C) (n + 1)))
         (dP : ∀ n, LinMap (HHCochainMod C (extPhi A B φ) n) (HHCochainMod C (extPhi A B φ) (n + 1)))
         (dA : ∀ n, LinMap (HHCochainMod A (diagBimodule A) n) (HHCochainMod A (diagBimodule A) (n + 1)))
         (dB : ∀ n, LinMap (HHCochainMod B (diagBimodule B) n) (HHCochainMod B (diagBimodule B) (n + 1)))
         (dBar : ∀ n, LinMap (BarHomMod A B φ n) (BarHomMod A B φ (n + 1)))
         (ιc : ∀ n, LinMap (HHCochainMod C (extPhi A B φ) n) (HHCochainMod C (diagBimodule C) n))
         (πc : ∀ n, LinMap (HHCochainMod C (diagBimodule C) n)
           (prodMod (HHCochainMod A (diagBimodule A) n) (HHCochainMod B (diagBimodule B) n)))
         (shiftIso : ∀ n, LinEquiv (HHCochainMod C (extPhi A B φ) (n + 1)) (BarHomMod A B φ n)),
        (∀ n, IsHochschildCoboundary C (diagBimodule C) n (dC n) ∧
              IsHochschildCoboundary C (extPhi A B φ) n (dP n) ∧
              IsHochschildCoboundary A (diagBimodule A) n (dA n) ∧
              IsHochschildCoboundary B (diagBimodule B) n (dB n)) ∧
        (∀ n x, (dC (n + 1)).toFun ((dC n).toFun x) = (HHCochainMod C (diagBimodule C) (n + 2)).zero) ∧
        (∀ n x, (dA (n + 1)).toFun ((dA n).toFun x) = (HHCochainMod A (diagBimodule A) (n + 2)).zero) ∧
        (∀ n x, (dB (n + 1)).toFun ((dB n).toFun x) = (HHCochainMod B (diagBimodule B) (n + 2)).zero) ∧
        (∀ n x, (dBar (n + 1)).toFun ((dBar n).toFun x) = (BarHomMod A B φ (n + 2)).zero) ∧
        (∀ (α : (HHCochainMod C (extPhi A B φ) 0).Carrier), α = (HHCochainMod C (extPhi A B φ) 0).zero) ∧
        (∀ n,
          (∀ u₁ u₂, (ιc n).toFun u₁ = (ιc n).toFun u₂ → u₁ = u₂) ∧
          (∀ w, ∃ v, (πc n).toFun v = w) ∧
          IsExactAt (ιc n) (πc n) ∧
          (∀ u, (dC n).toFun ((ιc n).toFun u) = (ιc (n + 1)).toFun ((dP n).toFun u)) ∧
          (∀ v, (πc (n + 1)).toFun ((dC n).toFun v) =
            ((dA n).toFun ((πc n).toFun v).1, (dB n).toFun ((πc n).toFun v).2)) ∧
          (∀ u, (shiftIso (n + 1)).toMap.toFun ((dP (n + 1)).toFun u) =
            (dBar n).toFun ((shiftIso n).toMap.toFun u))) ∧
        (let HHC := fun n => match n with
           | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dC 0)
           | m + 1 => HomologyMod (dC m) (dC (m + 1))
         let HHA := fun n => match n with
           | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dA 0)
           | m + 1 => HomologyMod (dA m) (dA (m + 1))
         let HHB := fun n => match n with
           | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dB 0)
           | m + 1 => HomologyMod (dB m) (dB (m + 1))
         let ExtPhi := fun n => match n with
           | 0 => HomologyMod (zeroLinMap (zeroMod k) _) (dBar 0)
           | m + 1 => HomologyMod (dBar m) (dBar (m + 1))
         ∃ (πH : ∀ n, LinMap (HHC n) (prodMod (HHA n) (HHB n)))
           (δH : ∀ n, LinMap (prodMod (HHA n) (HHB n)) (ExtPhi n))
           (jH : ∀ n, LinMap (ExtPhi n) (HHC (n + 1))),
           (∀ x₁ x₂, (πH 0).toFun x₁ = (πH 0).toFun x₂ → x₁ = x₂) ∧
           (∀ n, IsExactAt (πH n) (δH n) ∧
                 IsExactAt (δH n) (jH n) ∧
                 IsExactAt (jH n) (πH (n + 1))) ∧
           (∀ (zA : { α : HHCochain A (diagBimodule A) 0 // (dA 0).toFun α = (HHCochainMod A (diagBimodule A) 1).zero })
              (zB : { β : HHCochain B (diagBimodule B) 0 // (dB 0).toFun β = (HHCochainMod B (diagBimodule B) 1).zero }),
              ∃ (w : { γ : BarHom A B φ 0 // (dBar 0).toFun γ = (BarHomMod A B φ 1).zero }),
                (δH 0).toFun (Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dA 0)) zA,
                              Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dB 0)) zB) =
                  Quot.mk (HomologyRel (zeroLinMap (zeroMod k) _) (dBar 0)) w ∧
                ∀ (a : A.Obj) (b : B.Obj) (m : (φ.hom a b).Carrier),
                  w.val.val 0 0 rfl (fun _ => a) (fun _ => b) (fun i => Fin.elim0 i) m (fun j => Fin.elim0 j) =
                    (φ.hom a b).sub
                      (φ.actR m (zB.val.val (fun _ => b) (fun i => Fin.elim0 i)))
                      (φ.actL (zA.val.val (fun _ => a) (fun i => Fin.elim0 i)) m)) ∧
           -- Part 5a: When φ = 0, HH^n(𝒞) ≅ HH^n(A) ⊕ HH^n(B) for all n
           ((∀ a b (m : (φ.hom a b).Carrier), m = (φ.hom a b).zero) →
             ∀ n, Nonempty (LinEquiv (HHC n) (prodMod (HHA n) (HHB n)))))) := by
  intro C
  refine ⟨fun n => dmap (diagBimodule (gluedCat A B φ)) n, fun n => dmap (extPhi A B φ) n,
    fun n => dmap (diagBimodule A) n, fun n => dmap (diagBimodule B) n, dBar A B φ,
    iotaC A B φ, piC A B φ, sh A B φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; exact ⟨dmap_isD _ n, dmap_isD _ n, dmap_isD _ n, dmap_isD _ n⟩
  · intro n x; exact dd_zero _ n x
  · intro n x; exact dd_zero _ n x
  · intro n x; exact dd_zero _ n x
  · intro n x; exact dBar_dd A B φ n x
  · exact cochain0_extPhi_zero A B φ
  · intro n
    exact ⟨(sesD A B φ).inj n, (sesD A B φ).surj n, (sesD A B φ).exact n, (sesD A B φ).comm_ι n,
      (sesD A B φ).comm_π n, fun u => dBar_shift A B φ n u⟩
  · intro HHC HHA HHB ExtPhi
    exact ⟨piHn A B φ, deltaHn A B φ, jHn A B φ, piH0_injective A B φ,
      fun n => ⟨ex1 A B φ n, ex2 A B φ n, ex3 A B φ n⟩,
      fun zA zB => delta0_formula A B φ zA zB, fun hφ n => part5a A B φ hφ n⟩

end P34b
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section P2b
variable {k : CommRingData} (A B : LinearCat k) (φ : Bimodule A B)

theorem part2 :
    let C := gluedCat A B φ;
      -- Part 2: Additivity of Hochschild homology HH_n(𝒞) ≅ HH_n(A) ⊕ HH_n(B)
      (∃ (bC : ∀ n, LinMap (HHChain C (diagBimodule C) (n + 1)) (HHChain C (diagBimodule C) n))
         (bA : ∀ n, LinMap (HHChain A (diagBimodule A) (n + 1)) (HHChain A (diagBimodule A) n))
         (bB : ∀ n, LinMap (HHChain B (diagBimodule B) (n + 1)) (HHChain B (diagBimodule B) n))
         (eChain : ∀ n, LinEquiv (HHChain C (diagBimodule C) n)
           (prodMod (HHChain A (diagBimodule A) n) (HHChain B (diagBimodule B) n))),
        (∀ n, IsHochschildBoundary C (diagBimodule C) n (bC n) ∧
              IsHochschildBoundary A (diagBimodule A) n (bA n) ∧
              IsHochschildBoundary B (diagBimodule B) n (bB n)) ∧
        (∀ n x, (bC n).toFun ((bC (n + 1)).toFun x) = (HHChain C (diagBimodule C) n).zero) ∧
        (∀ n x, (bA n).toFun ((bA (n + 1)).toFun x) = (HHChain A (diagBimodule A) n).zero) ∧
        (∀ n x, (bB n).toFun ((bB (n + 1)).toFun x) = (HHChain B (diagBimodule B) n).zero) ∧
        (∀ n (c : (HHChain C (extPhi A B φ) n).Carrier), c = (HHChain C (extPhi A B φ) n).zero) ∧
        (∀ n c, (eChain n).toMap.toFun ((bC n).toFun c) =
          ((bA n).toFun ((eChain (n + 1)).toMap.toFun c).1,
           (bB n).toFun ((eChain (n + 1)).toMap.toFun c).2)) ∧
        (∀ n,
          let H_C := match n with
            | 0 => HomologyMod (bC 0) (zeroLinMap _ (zeroMod k))
            | m + 1 => HomologyMod (bC (m + 1)) (bC m)
          let H_A := match n with
            | 0 => HomologyMod (bA 0) (zeroLinMap _ (zeroMod k))
            | m + 1 => HomologyMod (bA (m + 1)) (bA m)
          let H_B := match n with
            | 0 => HomologyMod (bB 0) (zeroLinMap _ (zeroMod k))
            | m + 1 => HomologyMod (bB (m + 1)) (bB m)
          Nonempty (LinEquiv H_C (prodMod H_A H_B)))) := by
  intro C
  refine ⟨fun n => bmap (diagBimodule (gluedCat A B φ)) n, fun n => bmap (diagBimodule A) n,
    fun n => bmap (diagBimodule B) n, eChainD A B φ,
    fun n => ⟨bmap_isB _ n, bmap_isB _ n, bmap_isB _ n⟩,
    fun n x => bb_zero n x, fun n x => bb_zero n x, fun n x => bb_zero n x,
    fun n c => chain_extPhi_zero A B φ n c, fun n c => eChainD_comm A B φ n c, ?_⟩
  intro n
  cases n with
  | zero =>
    exact ⟨chainIsoH0 (fun n => bmap (diagBimodule (gluedCat A B φ)) n) (fun n => bmap (diagBimodule A) n)
      (fun n => bmap (diagBimodule B) n) (eChainD A B φ) (eChainD_comm A B φ)⟩
  | succ m =>
    exact ⟨chainIsoH (fun n => bmap (diagBimodule (gluedCat A B φ)) n) (fun n => bmap (diagBimodule A) n)
      (fun n => bmap (diagBimodule B) n) (eChainD A B φ) (eChainD_comm A B φ) m⟩

end P2b
end OMA.X503848


open OMA.S_mo_503848

namespace OMA.X503848

section P5b

abbrev ZC := ringCat intRing
abbrev T2C := gluedCat ZC ZC (diagBimodule ZC)

theorem int_aux (a b : Int) : a * b + 0 + -(b * a) = 0 := by
  rw [Int.mul_comm, Int.add_zero, Int.add_right_neg]

theorem int_aux2 (a b : Int) : a * b + -(b * a) = 0 := by
  rw [Int.mul_comm, Int.add_right_neg]

theorem int_sub_eq {a b : Int} (h : a + -b = 0) : a = b := by omega

def evE : ChainExpr ZC (diagBimodule ZC) 0 → Int
  | .zero => 0
  | .gen _ m _ => m
  | .add a b => Int.add (evE a) (evE b)
  | .neg a => Int.neg (evE a)
  | .smul r a => Int.mul r (evE a)

theorem evE_wd {a b : ChainExpr ZC (diagBimodule ZC) 0} (h : ChainRel ZC (diagBimodule ZC) 0 a b) :
    evE a = evE b := by
  induction h with
  | add_assoc a b c => exact Int.add_assoc _ _ _
  | add_comm a b => exact Int.add_comm _ _
  | zero_add a => exact Int.zero_add _
  | add_neg a => exact Int.add_right_neg _
  | smul_add r a b => exact Int.mul_add _ _ _
  | add_smul r s a => exact Int.add_mul _ _ _
  | mul_smul r s a => exact Int.mul_assoc _ _ _
  | one_smul a => exact Int.one_mul _
  | cong_add_left _ _ ih => simp only [evE, ih]
  | cong_add_right _ _ ih => simp only [evE, ih]
  | cong_neg _ ih => simp only [evE, ih]
  | cong_smul _ _ ih => simp only [evE, ih]
  | gen_add_m => rfl
  | gen_smul_m => rfl
  | gen_add_f x m f j => exact j.elim0
  | gen_smul_f x m f j => exact j.elim0

def ev0 : LinMap (HHChain ZC (diagBimodule ZC) 0) (selfMod intRing) where
  toFun := Quot.lift evE (fun _ _ h => evE_wd h)
  map_add a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_smul r a := by
    induction a using Quot.ind
    rfl

def invZ : LinMap (selfMod intRing) (HHChain ZC (diagBimodule ZC) 0) where
  toFun r := Quot.mk _ (ChainExpr.gen (fun _ => ()) r (fun i => Fin.elim0 i))
  map_add _ _ := Quot.sound (ChainRel.gen_add_m _ _ _ _)
  map_smul _ _ := Quot.sound (ChainRel.gen_smul_m _ _ _ _)

theorem ev_left (c : (HHChain ZC (diagBimodule ZC) 0).Carrier) : invZ.toFun (ev0.toFun c) = c := by
  induction c using Quot.ind with | _ e =>
  induction e with
  | zero => exact lmap_zero invZ
  | gen x m f =>
    obtain rfl : x = fun _ => () := funext fun _ => rfl
    obtain rfl : f = fun i => Fin.elim0 i := funext fun i => i.elim0
    rfl
  | add a b iha ihb =>
    exact (invZ.map_add (evE a) (evE b)).trans (congrArg₂ (HHChain ZC (diagBimodule ZC) 0).add iha ihb)
  | neg a iha =>
    exact (lmap_neg invZ (evE a)).trans (congrArg (HHChain ZC (diagBimodule ZC) 0).neg iha)
  | smul r a iha =>
    exact (invZ.map_smul r (evE a)).trans (congrArg ((HHChain ZC (diagBimodule ZC) 0).smul r) iha)

theorem ev_b (d : (HHChain ZC (diagBimodule ZC) 1).Carrier) :
    ev0.toFun ((bmap (diagBimodule ZC) 0).toFun d) = (selfMod intRing).zero := by
  induction d using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | gen x m f => exact int_aux m (f 0)
  | add a b iha ihb =>
    have h := ev0.map_add ((bmap (diagBimodule ZC) 0).toFun (Quot.mk _ a))
      ((bmap (diagBimodule ZC) 0).toFun (Quot.mk _ b))
    rw [iha, ihb] at h
    exact h
  | neg a iha =>
    have h := lmap_neg ev0 ((bmap (diagBimodule ZC) 0).toFun (Quot.mk _ a))
    rw [iha] at h
    exact h
  | smul r a iha =>
    have h := ev0.map_smul r ((bmap (diagBimodule ZC) 0).toFun (Quot.mk _ a))
    rw [iha] at h
    exact h.trans (Int.mul_zero r)

def eH0 : LinEquiv (HomologyMod (bmap (diagBimodule ZC) 0)
    (zeroLinMap (HHChain ZC (diagBimodule ZC) 0) (zeroMod intRing))) (selfMod intRing) where
  toMap :=
    { toFun := Quot.lift (fun z => ev0.toFun z.val) (fun z1 z2 ⟨d, hd⟩ => by
        have h := congrArg ev0.toFun hd
        rw [ev_b, lmap_sub] at h
        exact int_sub_eq h.symm)
      map_add := fun a b => by
        induction a using Quot.ind
        induction b using Quot.ind
        exact ev0.map_add _ _
      map_smul := fun r a => by
        induction a using Quot.ind
        exact ev0.map_smul _ _ }
  invMap :=
    { toFun := fun r => Quot.mk _ ⟨invZ.toFun r, rfl⟩
      map_add := fun a b => congrArg (Quot.mk _) (Subtype.ext (invZ.map_add a b))
      map_smul := fun r a => congrArg (Quot.mk _) (Subtype.ext (invZ.map_smul r a)) }
  left_inv x := by
    induction x using Quot.ind with | _ z =>
    exact congrArg (Quot.mk _) (Subtype.ext (ev_left z.val))
  right_inv _ := rfl

def prodE {k : CommRingData} {M1 M2 N1 N2 : ModData k} (e1 : LinEquiv M1 N1) (e2 : LinEquiv M2 N2) :
    LinEquiv (prodMod M1 M2) (prodMod N1 N2) where
  toMap := prodL e1.toMap e2.toMap
  invMap := prodL e1.invMap e2.invMap
  left_inv x := Prod.ext (e1.left_inv _) (e2.left_inv _)
  right_inv y := Prod.ext (e1.right_inv _) (e2.right_inv _)

theorem part5b_i : ∃ (bT : ∀ n, LinMap (HHChain T2C (diagBimodule T2C) (n + 1)) (HHChain T2C (diagBimodule T2C) n)),
    IsHochschildBoundary T2C (diagBimodule T2C) 0 (bT 0) ∧
    Nonempty (LinEquiv
      (HomologyMod (bT 0) (zeroLinMap _ (zeroMod intRing)))
      (prodMod (selfMod intRing) (selfMod intRing))) :=
  ⟨fun n => bmap (diagBimodule T2C) n, bmap_isB _ 0,
    ⟨compE (chainIsoH0 (fun n => bmap (diagBimodule T2C) n) (fun n => bmap (diagBimodule ZC) n)
      (fun n => bmap (diagBimodule ZC) n) (eChainD ZC ZC (diagBimodule ZC))
      (eChainD_comm ZC ZC (diagBimodule ZC))) (prodE eH0 eH0)⟩⟩

def constZ (r : Int) : HHCochain ZC (diagBimodule ZC) 0 :=
  ⟨fun _ _ => r, fun _ _ j => j.elim0, fun _ _ j => j.elim0⟩

theorem constZ_coc (r : Int) :
    (dmap (diagBimodule ZC) 0).toFun (constZ r) = (HHCochainMod ZC (diagBimodule ZC) 1).zero :=
  cochain_ext _ fun _ f => int_aux (f 0) r

theorem castBi_zeroM {k : CommRingData} {C : LinearCat k} (M : Bimodule C C) {s s' t t' : C.Obj}
    (hs : s = s') (ht : t = t') : castBi (MF M) hs ht (M.hom s t).zero = (M.hom s' t').zero := by
  subst hs; subst ht; rfl

theorem coc_lr (α : HHCochain T2C (diagBimodule T2C) 0)
    (hα : (dmap (diagBimodule T2C) 0).toFun α = (HHCochainMod T2C (diagBimodule T2C) 1).zero) :
    (α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i) : Int) = α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) := by
  have h := d0_mixed (A := ZC) (B := ZC) (φ := diagBimodule ZC) α () () (1 : Int)
  have h0 := congrArg (fun γ : HHCochain T2C (diagBimodule T2C) 1 =>
    γ.val (xs ZC ZC 0 0 rfl (fun _ => ()) (fun _ => ()))
      (Fs (φ := diagBimodule ZC) rfl (fun _ => ()) (fun _ => ()) (fun i => Fin.elim0 i) (1 : Int) (fun j => Fin.elim0 j))) hα
  have h0' : cochainCoboundaryVal T2C (diagBimodule T2C) 0 α (xs ZC ZC 0 0 rfl (fun _ => ()) (fun _ => ()))
      (Fs (φ := diagBimodule ZC) rfl (fun _ => ()) (fun _ => ()) (fun i => Fin.elim0 i) (1 : Int)
        (fun j => Fin.elim0 j)) = ((diagBimodule T2C).hom _ _).zero := h0
  rw [h0'] at h
  have hz := castBi_zeroM (diagBimodule T2C) (xs0 (N := 0) (p := 0) (q := 0) (A := ZC) (B := ZC) rfl (fun _ => ()) (fun _ => ()))
    (xsLast (N := 0) (p := 0) (q := 0) (A := ZC) (B := ZC) rfl (fun _ => ()) (fun _ => ()))
  have key : ∀ (u v : Int), u = α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i) →
      v = α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) → (0 : Int) = 1 * u + -(v * 1) → u = v := by
    intro u v _ _ h3; omega
  exact key _ _ rfl rfl (hz.symm.trans h)

theorem coch0_ext (α β : HHCochain T2C (diagBimodule T2C) 0)
    (hl : α.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) = β.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i))
    (hr : α.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i) = β.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i)) :
    α = β := by
  apply cochain_ext
  intro x f
  have key : ∀ (s : Sum Unit Unit) (y : Fin 1 → Sum Unit Unit) (hy : y = fun _ => s)
      (g : (i : Fin 0) → (T2C.hom (y i.castSucc) (y i.succ)).Carrier), α.val y g = β.val y g := by
    intro s y hy g
    subst hy
    obtain rfl : g = fun i => Fin.elim0 i := funext fun i => i.elim0
    rcases s with ⟨⟩ | ⟨⟩
    · exact hl
    · exact hr
  exact key (x 0) x (funext fun i => congrArg x (Fin.fin_one_eq_zero i)) f

def toZ : LinMap (HomologyMod (zeroLinMap (zeroMod intRing) (HHCochainMod T2C (diagBimodule T2C) 0))
    (dmap (diagBimodule T2C) 0)) (selfMod intRing) where
  toFun := Quot.lift (fun z => (z.val.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) : Int))
    (fun z1 z2 ⟨d, hd⟩ => by
      have h := congrArg (fun γ : HHCochain T2C (diagBimodule T2C) 0 =>
        (γ.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) : Int)) hd
      exact int_sub_eq h.symm)
  map_add a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    rfl
  map_smul r a := by
    induction a using Quot.ind
    rfl

theorem toZ_inj (x₁ x₂ : _) (h : toZ.toFun x₁ = toZ.toFun x₂) : x₁ = x₂ := by
  induction x₁ using Quot.ind with | _ z1 =>
  induction x₂ using Quot.ind with | _ z2 =>
  have hl : z1.val.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) =
      z2.val.val (fun _ => Sum.inl ()) (fun i => Fin.elim0 i) := h
  have hr : z1.val.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i) =
      z2.val.val (fun _ => Sum.inr ()) (fun i => Fin.elim0 i) := by
    have e1 := coc_lr z1.val z1.property
    have e2 := coc_lr z2.val z2.property
    exact e1.trans (hl.trans e2.symm)
  exact congrArg (Quot.mk _) (Subtype.ext (coch0_ext _ _ hl hr))

theorem toZ_surj (r : (selfMod intRing).Carrier) : ∃ x, toZ.toFun x = r := by
  let αA : { α : HHCochain ZC (diagBimodule ZC) 0 //
      (dmap (diagBimodule ZC) 0).toFun α = (HHCochainMod ZC (diagBimodule ZC) 1).zero } :=
    ⟨constZ r, constZ_coc r⟩
  obtain ⟨w, hw1, hw2⟩ := delta0_formula ZC ZC (diagBimodule ZC) αA αA
  have hw0 : w.val = (BarHomMod ZC ZC (diagBimodule ZC) 0).zero := barHom_ext (fun p q hpq a b f m g => by
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    obtain rfl : a = fun _ => () := funext fun _ => rfl
    obtain rfl : b = fun _ => () := funext fun _ => rfl
    obtain rfl : f = fun i => Fin.elim0 i := funext fun i => i.elim0
    obtain rfl : g = fun j => Fin.elim0 j := funext fun j => j.elim0
    exact (hw2 () () m).trans (int_aux2 m r))
  have hδ : (deltaHn ZC ZC (diagBimodule ZC) 0).toFun
      (Quot.mk _ αA, Quot.mk _ αA) = (HX (BarHomMod ZC ZC (diagBimodule ZC)) (dBar ZC ZC (diagBimodule ZC)) 0).zero :=
    hw1.trans (congrArg (Quot.mk _) (Subtype.ext hw0))
  obtain ⟨x, hx⟩ := (ex1 ZC ZC (diagBimodule ZC) 0).2 _ hδ
  refine ⟨x, ?_⟩
  induction x using Quot.ind with | _ α =>
  obtain ⟨d, hd⟩ := hrel_of_eq (congrArg Prod.fst hx)
  have h2 := congrArg (fun γ : HHCochain ZC (diagBimodule ZC) 0 =>
    (γ.val (fun _ => ()) (fun i => Fin.elim0 i) : Int)) hd
  exact int_sub_eq h2.symm

theorem part5b_ii : ∃ (dT : LinMap (HHCochainMod T2C (diagBimodule T2C) 0) (HHCochainMod T2C (diagBimodule T2C) 1)),
    IsHochschildCoboundary T2C (diagBimodule T2C) 0 dT ∧
    Nonempty (LinEquiv
      (HomologyMod (zeroLinMap (zeroMod intRing) _) dT)
      (selfMod intRing)) :=
  ⟨dmap _ 0, dmap_isD _ 0, ⟨linEquivOfBij toZ toZ_inj toZ_surj⟩⟩

end P5b
end OMA.X503848

theorem OMA.solution : type_of% @OMA.S_mo_503848.main :=
  ⟨fun k A B φ => ⟨⟨OMA.X503848.iotaHom A B φ, OMA.X503848.piHom A B φ, OMA.X503848.part1 A B φ⟩,
    OMA.X503848.part2 A B φ, OMA.X503848.part34 A B φ⟩,
    ⟨OMA.X503848.part5b_i, OMA.X503848.part5b_ii⟩⟩
