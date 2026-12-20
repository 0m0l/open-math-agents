import OMAStatements.S_mo_172710

open OMA.S_mo_172710

namespace OMA_mo_172710

/-! ### Part 1: Ken Brown's Factorization Lemma -/

private lemma prod_fst_fib (C : CFO) (X Y : C.cat.Obj) :
    C.F (C.prod X Y).fst := by
  let pb := C.pb (C.toTerm Y) (C.toTerm X) (C.toTerm_fib Y)
  let φ : C.cat.Hom (C.prod X Y).P pb.P :=
    pb.lift (C.prod X Y).snd (C.prod X Y).fst
      ((C.toTerm_uniq _).trans (C.toTerm_uniq _).symm)
  let ψ : C.cat.Hom pb.P (C.prod X Y).P :=
    (C.prod X Y).pair pb.snd pb.fst
  have hφ_iso : IsIso C.cat φ := by
    refine ⟨ψ, ?_, ?_⟩
    · apply (C.prod X Y).uniq
      · rw [← C.cat.assoc, (C.prod X Y).fst_pair, pb.snd_lift, C.cat.comp_id]
      · rw [← C.cat.assoc, (C.prod X Y).snd_pair, pb.fst_lift, C.cat.comp_id]
    · apply pb.uniq
      · rw [← C.cat.assoc, pb.fst_lift, (C.prod X Y).snd_pair, C.cat.comp_id]
      · rw [← C.cat.assoc, pb.snd_lift, (C.prod X Y).fst_pair, C.cat.comp_id]
  have hcomp : C.cat.comp pb.snd φ = (C.prod X Y).fst := pb.snd_lift _ _ _
  rw [← hcomp]
  exact C.F_comp (C.F_pb _ _ _) (C.iso_F φ hφ_iso)

private lemma prod_snd_fib (C : CFO) (X Y : C.cat.Obj) :
    C.F (C.prod X Y).snd := by
  let pb := C.pb (C.toTerm X) (C.toTerm Y) (C.toTerm_fib X)
  let φ : C.cat.Hom (C.prod X Y).P pb.P :=
    pb.lift (C.prod X Y).fst (C.prod X Y).snd
      ((C.toTerm_uniq _).trans (C.toTerm_uniq _).symm)
  let ψ : C.cat.Hom pb.P (C.prod X Y).P :=
    (C.prod X Y).pair pb.fst pb.snd
  have hφ_iso : IsIso C.cat φ := by
    refine ⟨ψ, ?_, ?_⟩
    · apply (C.prod X Y).uniq
      · rw [← C.cat.assoc, (C.prod X Y).fst_pair, pb.fst_lift, C.cat.comp_id]
      · rw [← C.cat.assoc, (C.prod X Y).snd_pair, pb.snd_lift, C.cat.comp_id]
    · apply pb.uniq
      · rw [← C.cat.assoc, pb.fst_lift, (C.prod X Y).fst_pair, C.cat.comp_id]
      · rw [← C.cat.assoc, pb.snd_lift, (C.prod X Y).snd_pair, C.cat.comp_id]
  have hcomp : C.cat.comp pb.snd φ = (C.prod X Y).snd := pb.snd_lift _ _ _
  rw [← hcomp]
  exact C.F_comp (C.F_pb _ _ _) (C.iso_F φ hφ_iso)

private lemma part1 (C : CFO) {A B : C.cat.Obj} (u : C.cat.Hom A B) :
    ∃ (P : C.cat.Obj) (i : C.cat.Hom A P) (r : C.cat.Hom P A) (p : C.cat.Hom P B),
      C.cat.comp p i = u ∧
      C.cat.comp r i = C.cat.id A ∧
      C.F r ∧ C.W r ∧ C.W i ∧ C.F p ∧
      (C.W u → C.W p) := by
  let ev0 : C.cat.Hom (C.pathObj B) B := C.cat.comp (C.prod B B).fst (C.pathEv B)
  let ev1 : C.cat.Hom (C.pathObj B) B := C.cat.comp (C.prod B B).snd (C.pathEv B)
  have hev0_F : C.F ev0 := C.F_comp (prod_fst_fib C B B) (C.pathEv_F B)
  have hev0_const : C.cat.comp ev0 (C.pathConst B) = C.cat.id B := by
    dsimp only [ev0]
    rw [C.cat.assoc, C.pathEv_const, (C.prod B B).fst_pair]
  have hev1_const : C.cat.comp ev1 (C.pathConst B) = C.cat.id B := by
    dsimp only [ev1]
    rw [C.cat.assoc, C.pathEv_const, (C.prod B B).snd_pair]
  have hev0_W : C.W ev0 := by
    apply C.W_of_comp_right (f := C.pathConst B)
    · rw [hev0_const]; exact C.W_id B
    · exact C.pathConst_W B
  let pb := C.pb ev0 u hev0_F
  let P := pb.P
  let r : C.cat.Hom P A := pb.snd
  let p : C.cat.Hom P B := C.cat.comp ev1 pb.fst
  have hi_comm : C.cat.comp ev0 (C.cat.comp (C.pathConst B) u) = C.cat.comp u (C.cat.id A) := by
    rw [← C.cat.assoc, hev0_const, C.cat.id_comp, C.cat.comp_id]
  let i : C.cat.Hom A P := pb.lift (C.cat.comp (C.pathConst B) u) (C.cat.id A) hi_comm
  have hpi : C.cat.comp p i = u := by
    dsimp only [p, i]
    rw [C.cat.assoc, pb.fst_lift, ← C.cat.assoc, hev1_const, C.cat.id_comp]
  have hri : C.cat.comp r i = C.cat.id A := pb.snd_lift _ _ _
  have hr_F : C.F r := C.F_pb ev0 u hev0_F
  have hr_W : C.W r := C.AF_pb ev0 u hev0_F hev0_W
  have hi_W : C.W i := by
    apply C.W_of_comp_left (g := r)
    · rw [hri]; exact C.W_id A
    · exact hr_W
  have hp_F : C.F p := by
    let g : C.cat.Hom (C.prod A B).P (C.prod B B).P :=
      (C.prod B B).pair (C.cat.comp u (C.prod A B).fst) (C.prod A B).snd
    let pb2 := C.pb (C.pathEv B) g (C.pathEv_F B)
    have hφ_comm : C.cat.comp (C.pathEv B) pb.fst =
        C.cat.comp g ((C.prod A B).pair r p) := by
      apply (C.prod B B).uniq
      · rw [← C.cat.assoc, ← C.cat.assoc, (C.prod B B).fst_pair]
        rw [C.cat.assoc, C.cat.assoc, (C.prod A B).fst_pair, ← C.cat.assoc]
        exact pb.comm
      · rw [← C.cat.assoc, ← C.cat.assoc, (C.prod B B).snd_pair, (C.prod A B).snd_pair]
    let φ : C.cat.Hom P pb2.P := pb2.lift pb.fst ((C.prod A B).pair r p) hφ_comm
    have hψ_comm : C.cat.comp ev0 pb2.fst = C.cat.comp u (C.cat.comp (C.prod A B).fst pb2.snd) := by
      dsimp only [ev0]
      rw [C.cat.assoc, pb2.comm, ← C.cat.assoc, (C.prod B B).fst_pair, C.cat.assoc]
    let ψ : C.cat.Hom pb2.P P := pb.lift pb2.fst (C.cat.comp (C.prod A B).fst pb2.snd) hψ_comm
    have hφ_iso : IsIso C.cat φ := by
      refine ⟨ψ, ?_, ?_⟩
      · apply pb.uniq
        · rw [← C.cat.assoc, pb.fst_lift, pb2.fst_lift, C.cat.comp_id]
        · rw [← C.cat.assoc, pb.snd_lift, C.cat.assoc, pb2.snd_lift, (C.prod A B).fst_pair, C.cat.comp_id]
      · apply pb2.uniq
        · rw [← C.cat.assoc, pb2.fst_lift, pb.fst_lift, C.cat.comp_id]
        · rw [← C.cat.assoc, pb2.snd_lift]
          apply (C.prod A B).uniq
          · rw [← C.cat.assoc, (C.prod A B).fst_pair, C.cat.comp_id]
            exact pb.snd_lift _ _ _
          · rw [← C.cat.assoc, (C.prod A B).snd_pair]
            dsimp only [p, ev1]
            rw [C.cat.assoc, pb.fst_lift, C.cat.assoc, pb2.comm, ← C.cat.assoc,
              (C.prod B B).snd_pair, C.cat.comp_id]
    have hp_eq : p = C.cat.comp (C.prod A B).snd (C.cat.comp pb2.snd φ) := by
      rw [pb2.snd_lift, (C.prod A B).snd_pair]
    rw [hp_eq]
    exact C.F_comp (prod_snd_fib C A B) (C.F_comp (C.F_pb _ _ _) (C.iso_F φ hφ_iso))
  refine ⟨P, i, r, p, hpi, hri, hr_F, hr_W, hi_W, hp_F, ?_⟩
  intro hu_W
  apply C.W_of_comp_right (f := i)
  · rw [hpi]; exact hu_W
  · exact hi_W

/-! ### Part 2: Strict Simplicial Identities for the Čech Nerve -/

private def cechFst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) (n : Nat) :
    C.cat.Hom (cechObj C hf (n + 1)) (cechObj C hf 0) :=
  (C.pb f (cechAug C hf n) hf).fst

private def cechSnd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) (n : Nat) :
    C.cat.Hom (cechObj C hf (n + 1)) (cechObj C hf n) :=
  (C.pb f (cechAug C hf n) hf).snd

private lemma cech_uniq (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n : Nat) {W : C.cat.Obj} {h₁ h₂ : C.cat.Hom W (cechObj C hf (n + 1))}
    (h1 : C.cat.comp (cechFst C hf n) h₁ = C.cat.comp (cechFst C hf n) h₂)
    (h2 : C.cat.comp (cechSnd C hf n) h₁ = C.cat.comp (cechSnd C hf n) h₂) :
    h₁ = h₂ :=
  (C.pb f (cechAug C hf n) hf).uniq h1 h2

private lemma cechFace_zero (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) (n : Nat) :
    cechFace C hf n 0 (Nat.zero_le _) = cechSnd C hf n := by
  cases n <;> rfl

private lemma cechFace_one_zero (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    cechFace C hf 0 1 (Nat.le_refl 1) = cechFst C hf 0 := rfl

private lemma cechFace_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n i : Nat) (hi : i + 1 ≤ n + 2) :
    C.cat.comp (cechFst C hf n) (cechFace C hf (n + 1) (i + 1) hi) =
    cechFst C hf (n + 1) := by
  dsimp only [cechFst, cechFace]
  simp only [cechFacePack]
  exact (C.pb f (cechAug C hf n) hf).fst_lift _ _ _

private lemma cechFace_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n i : Nat) (hi : i + 1 ≤ n + 2) :
    C.cat.comp (cechSnd C hf n) (cechFace C hf (n + 1) (i + 1) hi) =
    C.cat.comp (cechFace C hf n i (Nat.le_of_succ_le_succ hi)) (cechSnd C hf (n + 1)) := by
  dsimp only [cechSnd, cechFace]
  simp only [cechFacePack]
  exact (C.pb f (cechAug C hf n) hf).snd_lift _ _ _

private lemma cechDegen_zero_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    C.cat.comp (cechFst C hf 0) (cechDegen C hf 0 0 (Nat.le_refl 0)) = C.cat.id (cechObj C hf 0) :=
  (C.pb f f hf).fst_lift _ _ _

private lemma cechDegen_zero_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    C.cat.comp (cechSnd C hf 0) (cechDegen C hf 0 0 (Nat.le_refl 0)) = C.cat.id (cechObj C hf 0) :=
  (C.pb f f hf).snd_lift _ _ _

private lemma cechDegen_succ_zero_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n : Nat) :
    C.cat.comp (cechFst C hf (n + 1)) (cechDegen C hf (n + 1) 0 (Nat.zero_le _)) =
    cechFst C hf n :=
  (C.pb f (cechAug C hf (n + 1)) hf).fst_lift _ _ _

private lemma cechDegen_succ_zero_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n : Nat) :
    C.cat.comp (cechSnd C hf (n + 1)) (cechDegen C hf (n + 1) 0 (Nat.zero_le _)) =
    C.cat.id (cechObj C hf (n + 1)) :=
  (C.pb f (cechAug C hf (n + 1)) hf).snd_lift _ _ _

private lemma cechDegen_succ_fst (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n j : Nat) (hj : j + 1 ≤ n + 1) :
    C.cat.comp (cechFst C hf (n + 1)) (cechDegen C hf (n + 1) (j + 1) hj) =
    cechFst C hf n :=
  (C.pb f (cechAug C hf (n + 1)) hf).fst_lift _ _ _

private lemma cechDegen_succ_snd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n j : Nat) (hj : j + 1 ≤ n + 1) :
    C.cat.comp (cechSnd C hf (n + 1)) (cechDegen C hf (n + 1) (j + 1) hj) =
    C.cat.comp (cechDegen C hf n j (Nat.le_of_succ_le_succ hj)) (cechSnd C hf n) :=
  (C.pb f (cechAug C hf (n + 1)) hf).snd_lift _ _ _

private lemma simp_dd (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n i j : Nat) (hj : j ≤ n + 1) (hij : i ≤ j),
      C.cat.comp (cechFace C hf n i (Nat.le_trans hij hj))
        (cechFace C hf (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
      C.cat.comp (cechFace C hf n j hj)
        (cechFace C hf (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))
  | 0, 0, 0, _, _ => by
      rw [cechFace_zero, cechFace_snd, cechFace_zero, cechFace_zero]
  | 0, 0, 1, _, _ => by
      rw [cechFace_zero, cechFace_snd, cechFace_zero]
  | 0, 1, 1, _, _ => by
      rw [cechFace_one_zero, cechFace_fst, cechFace_fst]
  | 0, _ + 2, j, hj, hij => False.elim (by omega)
  | 0, _, _ + 2, hj, _ => False.elim (by omega)
  | n + 1, 0, j, hj, _ => by
      rw [cechFace_zero, cechFace_snd, cechFace_zero]
  | n + 1, i + 1, 0, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hj, hij => by
      apply cech_uniq C hf n
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_fst, cechFace_fst, cechFace_fst, cechFace_fst]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_snd, cechFace_snd,
          C.cat.assoc, C.cat.assoc, cechFace_snd, cechFace_snd,
          ← C.cat.assoc, ← C.cat.assoc, simp_dd C hf n i j (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij)]

private lemma simp_ss (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n), i ≤ j →
      C.cat.comp (cechDegen C hf (n + 1) i (Nat.le_trans hi (Nat.le_succ _)))
        (cechDegen C hf n j hj) =
      C.cat.comp (cechDegen C hf (n + 1) (j + 1) (Nat.succ_le_succ hj))
        (cechDegen C hf n i hi)
  | 0, 0, 0, _, _, _ => by
      apply cech_uniq C hf 1
      · rw [← C.cat.assoc, ← C.cat.assoc, cechDegen_succ_zero_fst, cechDegen_succ_fst]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechDegen_succ_zero_snd, C.cat.id_comp,
          cechDegen_succ_snd, C.cat.assoc, cechDegen_zero_snd, C.cat.comp_id]
  | 0, _ + 1, _, hi, _, _ => False.elim (Nat.not_succ_le_zero _ hi)
  | 0, _, _ + 1, _, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, 0, _, _, _ => by
      apply cech_uniq C hf (n + 2)
      · rw [← C.cat.assoc, ← C.cat.assoc, cechDegen_succ_zero_fst, cechDegen_succ_fst]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechDegen_succ_zero_snd, C.cat.id_comp,
          cechDegen_succ_snd, C.cat.assoc, cechDegen_succ_zero_snd, C.cat.comp_id]
  | n + 1, 0, j + 1, _, hj, _ => by
      apply cech_uniq C hf (n + 2)
      · rw [← C.cat.assoc, ← C.cat.assoc, cechDegen_succ_zero_fst, cechDegen_succ_fst,
          cechDegen_succ_fst, cechDegen_succ_zero_fst]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechDegen_succ_zero_snd, C.cat.id_comp,
          cechDegen_succ_snd, C.cat.assoc, cechDegen_succ_zero_snd, C.cat.comp_id]
  | n + 1, i + 1, 0, _, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hi, hj, hij => by
      apply cech_uniq C hf (n + 2)
      · rw [← C.cat.assoc, ← C.cat.assoc, cechDegen_succ_fst, cechDegen_succ_fst,
          cechDegen_succ_fst, cechDegen_succ_fst]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechDegen_succ_snd, cechDegen_succ_snd,
          C.cat.assoc, C.cat.assoc, cechDegen_succ_snd, cechDegen_succ_snd,
          ← C.cat.assoc, ← C.cat.assoc,
          simp_ss C hf n i j (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij)]

private lemma simp_ds_lt (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n i j : Nat) (hj : j ≤ n) (hij : i ≤ j),
      C.cat.comp (cechFace C hf (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
        (cechDegen C hf (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
      C.cat.comp (cechDegen C hf n j hj)
        (cechFace C hf n i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))
  | 0, 0, 0, _, _ => by
      rw [cechFace_zero, cechDegen_succ_snd, cechFace_zero]
  | 0, _ + 1, 0, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | 0, _, _ + 1, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, j, hj, _ => by
      rw [cechFace_zero, cechDegen_succ_snd, cechFace_zero]
  | n + 1, i + 1, 0, _, hij => False.elim (Nat.not_succ_le_zero _ hij)
  | n + 1, i + 1, j + 1, hj, hij => by
      apply cech_uniq C hf (n + 1)
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_fst, cechDegen_succ_fst,
          cechDegen_succ_fst, cechFace_fst]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_snd, cechDegen_succ_snd,
          C.cat.assoc, C.cat.assoc, cechDegen_succ_snd, cechFace_snd,
          ← C.cat.assoc, ← C.cat.assoc,
          simp_ds_lt C hf n i j (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hij)]

private lemma simp_ds_eq (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n j : Nat) (hj : j ≤ n),
      C.cat.comp (cechFace C hf n j (Nat.le_trans hj (Nat.le_succ _)))
        (cechDegen C hf n j hj) = C.cat.id (cechObj C hf n) ∧
      C.cat.comp (cechFace C hf n (j + 1) (Nat.succ_le_succ hj))
        (cechDegen C hf n j hj) = C.cat.id (cechObj C hf n)
  | 0, 0, _ => ⟨cechDegen_zero_snd C hf, cechDegen_zero_fst C hf⟩
  | 0, _ + 1, hj => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, _ => by
      refine ⟨cechDegen_succ_zero_snd C hf n, ?_⟩
      apply cech_uniq C hf n
      · rw [← C.cat.assoc, cechFace_fst, cechDegen_succ_zero_fst, C.cat.comp_id]
      · rw [← C.cat.assoc, cechFace_snd, C.cat.assoc, cechDegen_succ_zero_snd,
          C.cat.comp_id, C.cat.comp_id, cechFace_zero]
  | n + 1, j + 1, hj => by
      have ih := simp_ds_eq C hf n j (Nat.le_of_succ_le_succ hj)
      constructor
      · apply cech_uniq C hf n
        · rw [← C.cat.assoc, cechFace_fst, cechDegen_succ_fst, C.cat.comp_id]
        · rw [← C.cat.assoc, cechFace_snd, C.cat.assoc, cechDegen_succ_snd,
            ← C.cat.assoc, ih.1, C.cat.id_comp, C.cat.comp_id]
      · apply cech_uniq C hf n
        · rw [← C.cat.assoc, cechFace_fst, cechDegen_succ_fst, C.cat.comp_id]
        · rw [← C.cat.assoc, cechFace_snd, C.cat.assoc, cechDegen_succ_snd,
            ← C.cat.assoc, ih.2, C.cat.id_comp, C.cat.comp_id]

private lemma simp_ds_gt (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f) :
    ∀ (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n), j < i →
      C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi))
        (cechDegen C hf (n + 1) j (Nat.le_trans hj (Nat.le_succ _))) =
      C.cat.comp (cechDegen C hf n j hj)
        (cechFace C hf n i hi)
  | 0, 1, 0, _, _, _ => by
      apply cech_uniq C hf 0
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_fst, cechDegen_succ_zero_fst,
          cechDegen_zero_fst, C.cat.id_comp, cechFace_one_zero]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_snd, C.cat.assoc, cechDegen_succ_zero_snd,
          C.cat.comp_id, cechDegen_zero_snd, C.cat.id_comp]
  | 0, 0, _, _, _, hji => False.elim (Nat.not_lt_zero _ hji)
  | 0, _ + 2, _, hi, _, _ => False.elim (by omega)
  | 0, _, _ + 1, _, hj, _ => False.elim (Nat.not_succ_le_zero _ hj)
  | n + 1, 0, _, _, _, hji => False.elim (Nat.not_lt_zero _ hji)
  | n + 1, i + 1, 0, hi, _, _ => by
      apply cech_uniq C hf (n + 1)
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_fst, cechDegen_succ_zero_fst,
          cechDegen_succ_zero_fst, cechFace_fst]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_snd, C.cat.assoc, cechDegen_succ_zero_snd,
          C.cat.comp_id, cechDegen_succ_zero_snd, C.cat.id_comp]
  | n + 1, i + 1, j + 1, hi, hj, hji => by
      apply cech_uniq C hf (n + 1)
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_fst, cechDegen_succ_fst,
          cechDegen_succ_fst, cechFace_fst]
      · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_snd, cechDegen_succ_snd,
          C.cat.assoc, C.cat.assoc, cechDegen_succ_snd, cechFace_snd,
          ← C.cat.assoc, ← C.cat.assoc,
          simp_ds_gt C hf n i j (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) (Nat.lt_of_succ_lt_succ hji)]

/-! ### Part 3: Preservation Conditions under Localization -/

private lemma aug_face (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n i : Nat) (hi : i ≤ n + 1) :
    C.cat.comp (cechAug C hf n) (cechFace C hf n i hi) = cechAug C hf (n + 1) :=
  (cechFacePack C hf n i hi).2

private lemma aug_degen (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (n j : Nat) (hj : j ≤ n) :
    C.cat.comp (cechAug C hf (n + 1)) (cechDegen C hf n j hj) = cechAug C hf n :=
  (cechDegenPack C hf n j hj).2

private lemma part3a (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) :
    (∃ ext : ∀ n : Nat, C.cat.Hom (cechObj C hf n) (cechObj C hf (n + 1)),
      (∀ n : Nat, C.cat.comp (cechFace C hf n 0 (Nat.zero_le _)) (ext n) = C.cat.id (cechObj C hf n)) ∧
      (∀ (n i : Nat) (hi : i ≤ n + 1),
        C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi)) (ext (n + 1)) =
        C.cat.comp (ext n) (cechFace C hf n i hi))) ∧
    (∀ (D : Cat) (L : Functor C.cat D),
      IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
        (fun n => L.map (cechAug C hf n))
        (fun n i hi => L.map (cechFace C hf n i hi))) := by
  let ext : ∀ n : Nat, C.cat.Hom (cechObj C hf n) (cechObj C hf (n + 1)) := fun n =>
    (C.pb f (cechAug C hf n) hf).lift
      (C.cat.comp s (cechAug C hf n))
      (C.cat.id (cechObj C hf n))
      (by rw [← C.cat.assoc, hs, C.cat.id_comp, C.cat.comp_id])
  let s0 : C.cat.Hom B (cechObj C hf 0) := s
  have hext_fst : ∀ n : Nat, C.cat.comp (cechFst C hf n) (ext n) = C.cat.comp s0 (cechAug C hf n) :=
    fun n => (C.pb f (cechAug C hf n) hf).fst_lift _ _ _
  have hext_d0 : ∀ n : Nat, C.cat.comp (cechFace C hf n 0 (Nat.zero_le _)) (ext n) = C.cat.id (cechObj C hf n) :=
    fun n => by rw [cechFace_zero]; exact (C.pb f (cechAug C hf n) hf).snd_lift _ _ _
  have hext_di : ∀ (n i : Nat) (hi : i ≤ n + 1),
      C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi)) (ext (n + 1)) =
      C.cat.comp (ext n) (cechFace C hf n i hi) := by
    intro n i hi
    apply cech_uniq C hf n
    · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_fst, hext_fst, hext_fst, C.cat.assoc, aug_face]
    · rw [← C.cat.assoc, ← C.cat.assoc, cechFace_snd, C.cat.assoc,
        ← cechFace_zero, ← cechFace_zero, hext_d0 (n + 1), C.cat.comp_id, hext_d0 n, C.cat.id_comp]
  refine ⟨⟨ext, hext_d0, hext_di⟩, ?_⟩
  intro D L
  refine ⟨fun n i hi => by rw [← L.map_comp, aug_face], ?_⟩
  intro Z h hh
  dsimp only at h hh ⊢
  let u : D.Hom (L.obj B) Z := D.comp (h 0) (L.map s0)
  refine ⟨u, ?_, ?_⟩
  · have h0 : D.comp u (L.map (cechAug C hf 0)) = h 0 := by
      have hd1 : C.cat.comp (cechFace C hf 0 1 (Nat.le_refl 1)) (ext 0) = C.cat.comp s0 (cechAug C hf 0) :=
        (C.pb f f hf).fst_lift _ _ _
      dsimp only [u]
      rw [D.assoc, ← L.map_comp, ← hd1, L.map_comp, ← D.assoc,
        hh 0 1 (Nat.le_refl 1), ← hh 0 0 (Nat.zero_le 1), D.assoc, ← L.map_comp, hext_d0 0, L.map_id, D.comp_id]
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
        rw [← aug_face C hf n 0 (Nat.zero_le _), L.map_comp, ← D.assoc, ih, hh n 0 (Nat.zero_le _)]
  · intro u' hu'
    have h1 := hu' 0
    have h2 := congrArg (fun m => D.comp m (L.map s0)) h1
    change D.comp (D.comp u' (L.map (cechAug C hf 0))) (L.map s0) = u at h2
    rw [D.assoc, ← L.map_comp] at h2
    have hfs0 : C.cat.comp (cechAug C hf 0) s0 = C.cat.id B := hs
    rw [hfs0, L.map_id, D.comp_id] at h2
    exact h2

private lemma part3b (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (hWf : C.W f) :
    (∀ n : Nat, C.W (cechAug C hf n)) ∧
    (∀ (n i : Nat) (hi : i ≤ n + 1), C.W (cechFace C hf n i hi)) ∧
    (∀ (n j : Nat) (hj : j ≤ n), C.W (cechDegen C hf n j hj)) ∧
    (∀ (D : Cat) (L : Functor C.cat D), InvertsW C L →
      IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
        (fun n => L.map (cechAug C hf n))
        (fun n i hi => L.map (cechFace C hf n i hi))) := by
  have hW_aug : ∀ n : Nat, C.W (cechAug C hf n) := by
    intro n
    induction n with
    | zero => exact hWf
    | succ n ih => exact C.W_comp ih (C.AF_pb f (cechAug C hf n) hf hWf)
  have hW_face : ∀ (n i : Nat) (hi : i ≤ n + 1), C.W (cechFace C hf n i hi) := by
    intro n i hi
    apply C.W_of_comp_left (g := cechAug C hf n)
    · rw [aug_face]; exact hW_aug (n + 1)
    · exact hW_aug n
  have hW_degen : ∀ (n j : Nat) (hj : j ≤ n), C.W (cechDegen C hf n j hj) := by
    intro n j hj
    apply C.W_of_comp_left (g := cechAug C hf (n + 1))
    · rw [aug_degen]; exact hW_aug n
    · exact hW_aug (n + 1)
  refine ⟨hW_aug, hW_face, hW_degen, ?_⟩
  intro D L hL
  rcases hL f hWf with ⟨t, htf, hft⟩
  refine ⟨fun n i hi => by rw [← L.map_comp, aug_face], ?_⟩
  intro Z h hh
  dsimp only at h hh ⊢
  let h0m : D.Hom (L.obj U) Z := h 0
  let u : D.Hom (L.obj B) Z := D.comp h0m t
  refine ⟨u, ?_, ?_⟩
  · intro n
    induction n with
    | zero =>
        change D.comp (D.comp h0m t) (L.map f) = h0m
        rw [D.assoc, htf, D.comp_id]
    | succ n ih =>
        rw [← aug_face C hf n 0 (Nat.zero_le _), L.map_comp, ← D.assoc, ih, hh n 0 (Nat.zero_le _)]
  · intro u' hu'
    have h1 : D.comp u' (L.map f) = h0m := hu' 0
    have h2 := congrArg (fun m => D.comp m t) h1
    change D.comp (D.comp u' (L.map f)) t = u at h2
    rw [D.assoc, hft, D.comp_id] at h2
    exact h2

private lemma part3c (C : CFO) {U B B' : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)
    (w : C.cat.Hom B' B) (g : C.cat.Hom B' U) (hWw : C.W w) (hfg : C.cat.comp f g = w)
    (D : Cat) (L : Functor C.cat D) (hW : InvertsW C L) (hPB : PreservesPullbacks L) :
    IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
      (fun n => L.map (cechAug C hf n))
      (fun n i hi => L.map (cechFace C hf n i hi)) := by
  rcases hW w hWw with ⟨winv, _, hww⟩
  let sD : D.Hom (L.obj B) (L.obj U) := D.comp (L.map g) winv
  have hfsD : D.comp (L.map f) sD = D.id (L.obj B) := by
    dsimp only [sD]
    rw [← D.assoc, ← L.map_comp, hfg, hww]
  -- `L(Č_1(f))` is a pullback of `L(f)` and `L(f)` in `D`
  have hpbC : IsPullback C.cat f f (cechFace C hf 0 1 (Nat.le_refl 1)) (cechFace C hf 0 0 (Nat.zero_le 1)) := by
    refine ⟨(C.pb f f hf).comm, fun W u v huv => ?_⟩
    exact ⟨(C.pb f f hf).lift u v huv, (C.pb f f hf).fst_lift _ _ _, (C.pb f f hf).snd_lift _ _ _,
      fun h' h1 h2 => (C.pb f f hf).uniq (h1.trans ((C.pb f f hf).fst_lift _ _ _).symm)
        (h2.trans ((C.pb f f hf).snd_lift _ _ _).symm)⟩
  have hpbD := hPB f f _ _ hpbC
  refine ⟨fun n i hi => by rw [← L.map_comp, aug_face], ?_⟩
  intro Z h hh
  dsimp only at h hh ⊢
  let h0m : D.Hom (L.obj U) Z := h 0
  let u : D.Hom (L.obj B) Z := D.comp h0m sD
  refine ⟨u, ?_, ?_⟩
  · have h0 : D.comp u (L.map (cechAug C hf 0)) = h 0 := by
      have hcomm : D.comp (L.map f) (D.comp sD (L.map f)) = D.comp (L.map f) (D.id (L.obj U)) := by
        rw [← D.assoc, hfsD, D.id_comp, D.comp_id]
      rcases hpbD.2 (L.obj U) (D.comp sD (L.map f)) (D.id (L.obj U)) hcomm with ⟨e0, he1, he0, _⟩
      change D.comp (D.comp h0m sD) (L.map f) = h0m
      rw [D.assoc, ← he1, ← D.assoc]
      have h1e : D.comp (D.comp h0m (L.map (cechFace C hf 0 1 (Nat.le_refl 1)))) e0 =
          D.comp (D.comp h0m (L.map (cechFace C hf 0 0 (Nat.zero_le 1)))) e0 := by
        have := hh 0 1 (Nat.le_refl 1)
        have h' := hh 0 0 (Nat.zero_le 1)
        exact congrArg (fun m => D.comp m e0) (this.trans h'.symm)
      rw [h1e, D.assoc, he0, D.comp_id]
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
        rw [← aug_face C hf n 0 (Nat.zero_le _), L.map_comp, ← D.assoc, ih, hh n 0 (Nat.zero_le _)]
  · intro u' hu'
    have h1 : D.comp u' (L.map f) = h0m := hu' 0
    have h2 := congrArg (fun m => D.comp m sD) h1
    change D.comp (D.comp u' (L.map f)) sD = u at h2
    rw [D.assoc, hfsD, D.comp_id] at h2
    exact h2

/-! ### Part 4: Sharpness Counterexample (`ℤ/2`-sets and Fixed Points Functor) -/

private structure InvSet where
  carrier : Type 0
  act : carrier → carrier
  invol : ∀ x, act (act x) = x

private structure InvHom (X Y : InvSet) where
  fn : X.carrier → Y.carrier
  equiv : ∀ x, fn (X.act x) = Y.act (fn x)

private lemma InvHom.ext {X Y : InvSet} {f g : InvHom X Y} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private abbrev invCat : Cat where
  Obj := InvSet
  Hom := InvHom
  id X := ⟨id, fun _ => rfl⟩
  comp g f := ⟨fun x => g.fn (f.fn x), fun x => by rw [f.equiv, g.equiv]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private abbrev setCat : Cat where
  Obj := Type 0
  Hom X Y := X → Y
  id _ := id
  comp g f := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def invCFO : CFO where
  cat := invCat
  W := @IsIso invCat
  F := fun _ => True
  term := ⟨PUnit, id, fun _ => rfl⟩
  toTerm _ := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
  toTerm_uniq f := InvHom.ext fun _ => rfl
  toTerm_fib _ := trivial
  prod X Y := {
    P := ⟨X.carrier × Y.carrier, fun p => (X.act p.1, Y.act p.2),
      fun p => by simp [X.invol, Y.invol]⟩
    fst := ⟨Prod.fst, fun _ => rfl⟩
    snd := ⟨Prod.snd, fun _ => rfl⟩
    pair u v := ⟨fun w => (u.fn w, v.fn w), fun w => by simp [u.equiv, v.equiv]⟩
    fst_pair _ _ := rfl
    snd_pair _ _ := rfl
    uniq h1 h2 := InvHom.ext fun w => Prod.ext (congrArg (fun m => m.fn w) h1) (congrArg (fun m => m.fn w) h2)
  }
  iso_W _ h := h
  iso_F _ _ := trivial
  W_id X := ⟨invCat.id X, rfl, rfl⟩
  W_comp := by
    rintro X Y Z g f ⟨gi, hgi1, hgi2⟩ ⟨fi, hfi1, hfi2⟩
    refine ⟨invCat.comp fi gi, ?_, ?_⟩
    · rw [invCat.assoc, ← invCat.assoc gi g f, hgi1, invCat.id_comp, hfi1]
    · rw [invCat.assoc, ← invCat.assoc f fi gi, hfi2, invCat.id_comp, hgi2]
  W_of_comp_left := by
    rintro X Y Z g f ⟨h, hh1, hh2⟩ ⟨gi, hgi1, hgi2⟩
    refine ⟨invCat.comp h g, ?_, ?_⟩
    · exact hh1
    · have h1 : invCat.comp g (invCat.comp f (invCat.comp h g)) = g := by
        change invCat.comp (invCat.comp (invCat.comp g f) h) g = g
        rw [hh2]; rfl
      have h2 := congrArg (invCat.comp gi) h1
      change invCat.comp (invCat.comp gi g) (invCat.comp f (invCat.comp h g)) = invCat.comp gi g at h2
      rw [hgi1] at h2
      exact h2
  W_of_comp_right := by
    rintro X Y Z g f ⟨h, hh1, hh2⟩ ⟨fi, hfi1, hfi2⟩
    refine ⟨invCat.comp f h, ?_, ?_⟩
    · have h1 : invCat.comp (invCat.comp (invCat.comp f h) g) f = f := by
        change invCat.comp f (invCat.comp h (invCat.comp g f)) = f
        rw [hh1]; rfl
      have h2 := congrArg (fun m => invCat.comp m fi) h1
      change invCat.comp (invCat.comp (invCat.comp f h) g) (invCat.comp f fi) = invCat.comp f fi at h2
      rw [hfi2] at h2
      exact h2
    · exact hh2
  F_id _ := trivial
  F_comp _ _ := trivial
  pb {X Y Z} f g _ := {
    P := ⟨{ p : X.carrier × Y.carrier // f.fn p.1 = g.fn p.2 },
      fun p => ⟨(X.act p.1.1, Y.act p.1.2), by rw [f.equiv, g.equiv, p.2]⟩,
      fun p => Subtype.ext (Prod.ext (X.invol p.1.1) (Y.invol p.1.2))⟩
    fst := ⟨fun p => p.1.1, fun _ => rfl⟩
    snd := ⟨fun p => p.1.2, fun _ => rfl⟩
    comm := InvHom.ext fun p => p.2
    lift u v h := ⟨fun w => ⟨(u.fn w, v.fn w), congrArg (fun m => m.fn w) h⟩,
      fun w => Subtype.ext (Prod.ext (u.equiv w) (v.equiv w))⟩
    fst_lift _ _ _ := rfl
    snd_lift _ _ _ := rfl
    uniq h1 h2 := InvHom.ext fun w =>
      Subtype.ext (Prod.ext (congrArg (fun m => m.fn w) h1) (congrArg (fun m => m.fn w) h2))
  }
  F_pb _ _ _ := trivial
  AF_pb := by
    rintro X Y Z f g _ ⟨fi, hfi1, hfi2⟩
    refine ⟨⟨fun y => ⟨(fi.fn (g.fn y), y), congrArg (fun m => m.fn (g.fn y)) hfi2⟩,
      fun y => Subtype.ext (Prod.ext (by dsimp only; rw [g.equiv, fi.equiv]) rfl)⟩, ?_, ?_⟩
    · apply InvHom.ext; intro p; apply Subtype.ext; apply Prod.ext
      · change fi.fn (g.fn p.1.2) = p.1.1
        rw [← p.2]
        exact congrArg (fun m => m.fn p.1.1) hfi1
      · rfl
    · rfl
  pathObj X := X
  pathConst X := invCat.id X
  pathEv X := ⟨fun x => (x, x), fun _ => rfl⟩
  pathConst_W X := ⟨invCat.id X, rfl, rfl⟩
  pathEv_F _ := trivial
  pathEv_const _ := rfl

private def fixFunctor : Functor invCFO.cat setCat where
  obj (X : InvSet) := { x : X.carrier // X.act x = x }
  map {X Y : InvSet} (f : InvHom X Y) x := ⟨f.fn x.1, by rw [← f.equiv, x.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma part4 :
    ∃ (C : CFO) (U B : C.cat.Obj) (f : C.cat.Hom U B) (hf : C.F f)
       (D : Cat) (L : Functor C.cat D),
      InvertsW C L ∧
      PreservesPullbacks L ∧
      IsAugSimpColimit C.cat (cechObj C hf) B (cechAug C hf) (cechFace C hf) ∧
      ¬ IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
          (fun n => L.map (cechAug C hf n))
          (fun n i hi => L.map (cechFace C hf n i hi)) := by
  let U : InvSet := ⟨Bool, not, Bool.not_not⟩
  let B : InvSet := ⟨PUnit, id, fun _ => rfl⟩
  let f : InvHom U B := ⟨fun _ => PUnit.unit, fun _ => rfl⟩
  have hf : invCFO.F f := trivial
  refine ⟨invCFO, U, B, f, hf, setCat, fixFunctor, ?_, ?_, ?_, ?_⟩
  · -- `InvertsW invCFO fixFunctor`
    rintro X Y w ⟨wi, h1, h2⟩
    refine ⟨fixFunctor.map wi, ?_, ?_⟩
    · funext x; apply Subtype.ext; exact congrArg (fun m => m.fn x.1) h1
    · funext x; apply Subtype.ext; exact congrArg (fun m => m.fn x.1) h2
  · -- `PreservesPullbacks fixFunctor`
    rintro P X Y Z g₁ g₂ fst snd ⟨hcomm, huniv⟩
    refine ⟨by rw [← fixFunctor.map_comp, ← fixFunctor.map_comp, hcomm], ?_⟩
    intro W u v huv
    -- Construct `h : W → L(P)` pointwise using `huniv` on `B = (PUnit, id)`!
    have hpt : ∀ w : W, ∃ p : { x : P.carrier // P.act x = x },
        fst.fn p.1 = (u w).1 ∧ snd.fn p.1 = (v w).1 ∧
        ∀ p' : { x : P.carrier // P.act x = x },
          fst.fn p'.1 = (u w).1 → snd.fn p'.1 = (v w).1 → p' = p := by
      intro w
      let uB : InvHom B X := ⟨fun _ => (u w).1, fun _ => (u w).2.symm⟩
      let vB : InvHom B Y := ⟨fun _ => (v w).1, fun _ => (v w).2.symm⟩
      have huvB : invCat.comp g₁ uB = invCat.comp g₂ vB :=
        InvHom.ext fun _ => congrArg Subtype.val (congrFun huv w)
      rcases huniv B uB vB huvB with ⟨hB, hB1, hB2, hBuniq⟩
      let p : { x : P.carrier // P.act x = x } := ⟨hB.fn PUnit.unit, (hB.equiv PUnit.unit).symm⟩
      refine ⟨p, congrArg (fun m => m.fn PUnit.unit) hB1, congrArg (fun m => m.fn PUnit.unit) hB2, ?_⟩
      intro p' hp1 hp2
      let hB' : InvHom B P := ⟨fun _ => p'.1, fun _ => p'.2.symm⟩
      have heq := hBuniq hB' (InvHom.ext fun _ => hp1) (InvHom.ext fun _ => hp2)
      exact Subtype.ext (congrArg (fun m => m.fn PUnit.unit) heq)
    refine ⟨fun w => Classical.choose (hpt w), ?_, ?_, ?_⟩
    · funext w; exact Subtype.ext (Classical.choose_spec (hpt w)).1
    · funext w; exact Subtype.ext (Classical.choose_spec (hpt w)).2.1
    · intro h' h1 h2; funext w
      exact (Classical.choose_spec (hpt w)).2.2 (h' w)
        (congrArg Subtype.val (congrFun h1 w)) (congrArg Subtype.val (congrFun h2 w))
  · -- `IsAugSimpColimit invCat (cechObj invCFO hf) B ...`
    refine ⟨fun n i hi => aug_face invCFO hf n i hi, ?_⟩
    intro Z h hh
    have htf : (h 0).fn true = (h 0).fn false := by
      have h1 := congrArg (fun m => m.fn ⟨(true, false), rfl⟩) (hh 0 1 (Nat.le_refl 1))
      have h0 := congrArg (fun m => m.fn ⟨(true, false), rfl⟩) (hh 0 0 (Nat.zero_le 1))
      exact h1.trans h0.symm
    let u : InvHom B Z := ⟨fun _ => (h 0).fn true, fun _ => by
      rw [← (h 0).equiv true]
      exact htf⟩
    refine ⟨u, ?_, ?_⟩
    · intro n
      induction n with
      | zero =>
          apply InvHom.ext; intro b
          cases b
          · exact htf
          · rfl
      | succ n ih =>
          rw [← aug_face invCFO hf n 0 (Nat.zero_le _)]
          calc invCFO.cat.comp u (invCFO.cat.comp (cechAug invCFO hf n) (cechFace invCFO hf n 0 (Nat.zero_le _)))
              = invCFO.cat.comp (invCFO.cat.comp u (cechAug invCFO hf n)) (cechFace invCFO hf n 0 (Nat.zero_le _)) := rfl
            _ = h (n + 1) := by rw [ih, hh n 0 (Nat.zero_le _)]
    · intro u' hu'
      apply InvHom.ext; intro _
      exact congrArg (fun m => m.fn true) (hu' 0)
  · -- `¬ IsAugSimpColimit setCat (L ∘ Č_•(f)) (L B) ...`
    intro hcolim
    have hempty : ∀ n : Nat, fixFunctor.obj (cechObj invCFO hf n) → False := by
      intro n
      induction n with
      | zero =>
          rintro ⟨b, hb⟩
          cases b <;> cases hb
      | succ n ih =>
          rintro ⟨p, hp⟩
          exact ih ⟨p.1.2, congrArg (fun q => q.1.2) hp⟩
    let h : ∀ n : Nat, setCat.Hom (fixFunctor.obj (cechObj invCFO hf n)) Bool :=
      fun n x => False.elim (hempty n x)
    have hh : ∀ (n i : Nat) (hi : i ≤ n + 1),
        setCat.comp (h n) (fixFunctor.map (cechFace invCFO hf n i hi)) = h (n + 1) :=
      fun n _ _ => funext fun x => False.elim (hempty (n + 1) x)
    rcases hcolim.2 Bool h hh with ⟨u, _, huniq⟩
    have htrue : (fun _ => true) = u := huniq (fun _ => true) (fun n => funext fun x => False.elim (hempty n x))
    have hfalse : (fun _ => false) = u := huniq (fun _ => false) (fun n => funext fun x => False.elim (hempty n x))
    have hcontra : true = false := congrFun (htrue.trans hfalse.symm) ⟨PUnit.unit, rfl⟩
    cases hcontra

end OMA_mo_172710

theorem OMA.solution : type_of% @OMA.S_mo_172710.main := by
  refine ⟨OMA_mo_172710.part1, ?_, ?_, OMA_mo_172710.part4⟩
  · intro C U B f hf
    exact ⟨OMA_mo_172710.simp_dd C hf, OMA_mo_172710.simp_ss C hf,
      OMA_mo_172710.simp_ds_lt C hf, OMA_mo_172710.simp_ds_eq C hf, OMA_mo_172710.simp_ds_gt C hf⟩
  · intro C U B f hf
    exact ⟨OMA_mo_172710.part3a C hf, OMA_mo_172710.part3b C hf,
      fun w g hWw hfg D L hW hPB => OMA_mo_172710.part3c C hf w g hWw hfg D L hW hPB⟩
