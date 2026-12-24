import OMAStatements.S_mo_172710
import Mathlib

-- Problem: mo-172710
-- Upstream: https://mathoverflow.net/questions/172710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_172710.Pf

theorem re {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y} {k : C.Hom X Z}
    (e : C.comp g f = k) {V : C.Obj} (h : C.Hom V X) : C.comp g (C.comp f h) = C.comp k h := by
  rw [← C.assoc, e]

section cech
variable (C : CFO) {U B : C.cat.Obj} {f : C.cat.Hom U B} (hf : C.F f)

def fs (n : Nat) : C.cat.Hom (cechObj C hf (n+1)) U := (C.pb f (cechAug C hf n) hf).fst
def sn (n : Nat) : C.cat.Hom (cechObj C hf (n+1)) (cechObj C hf n) :=
  (C.pb f (cechAug C hf n) hf).snd

theorem ext {n : Nat} {V : C.cat.Obj} {a b : C.cat.Hom V (cechObj C hf (n+1))}
    (h1 : C.cat.comp (fs C hf n) a = C.cat.comp (fs C hf n) b)
    (h2 : C.cat.comp (sn C hf n) a = C.cat.comp (sn C hf n) b) : a = b :=
  (C.pb f (cechAug C hf n) hf).uniq h1 h2

theorem f0 (n : Nat) (h) : cechFace C hf n 0 h = sn C hf n := by cases n <;> rfl
theorem f01 (h) : cechFace C hf 0 1 h = fs C hf 0 := rfl
theorem fc (n i : Nat) (h : i ≤ n+1) : C.cat.comp f (fs C hf (n+1)) =
    C.cat.comp (cechAug C hf n) (C.cat.comp (cechFace C hf n i h) (sn C hf (n+1))) :=
  ((C.pb f (cechAug C hf (n+1)) hf).comm).trans
    (re (cechFacePack C hf n i h).2 (sn C hf (n+1))).symm
theorem fe (n i : Nat) (h : i+1 ≤ n+1+1) : cechFace C hf (n+1) (i+1) h =
    (C.pb f (cechAug C hf n) hf).lift (fs C hf (n+1))
      (C.cat.comp (cechFace C hf n i (Nat.le_of_succ_le_succ h)) (sn C hf (n+1)))
      (fc C hf n i (Nat.le_of_succ_le_succ h)) := by
  first
    | rfl
    | (cases i <;> rfl)
    | (cases n <;> cases i <;> rfl)
    | (unfold cechFace; rw [cechFacePack]; rfl)
theorem ff (n i : Nat) (h) :
    C.cat.comp (fs C hf n) (cechFace C hf (n+1) (i+1) h) = fs C hf (n+1) := by
  rw [fe]
  exact (C.pb f (cechAug C hf _) hf).fst_lift _ _ _
theorem sf (n i : Nat) (h) :
    C.cat.comp (sn C hf n) (cechFace C hf (n+1) (i+1) h) =
      C.cat.comp (cechFace C hf n i (Nat.le_of_succ_le_succ h)) (sn C hf (n+1)) := by
  rw [fe]
  exact (C.pb f (cechAug C hf _) hf).snd_lift _ _ _
theorem fd0 (h) : C.cat.comp (fs C hf 0) (cechDegen C hf 0 0 h) = C.cat.id U :=
  (C.pb f f hf).fst_lift _ _ _
theorem sd0 (n : Nat) (h) :
    C.cat.comp (sn C hf n) (cechDegen C hf n 0 h) = C.cat.id (cechObj C hf n) := by
  cases n with
  | zero => exact (C.pb f f hf).snd_lift _ _ _
  | succ n => exact (C.pb f (cechAug C hf (n+1)) hf).snd_lift _ _ _
theorem fd (n j : Nat) (h) :
    C.cat.comp (fs C hf (n+1)) (cechDegen C hf (n+1) j h) = fs C hf n := by
  cases j with
  | zero => exact (C.pb f (cechAug C hf (n+1)) hf).fst_lift _ _ _
  | succ j => exact (C.pb f (cechAug C hf (n+1)) hf).fst_lift _ _ _
theorem sd (n j : Nat) (h) :
    C.cat.comp (sn C hf (n+1)) (cechDegen C hf (n+1) (j+1) h) =
      C.cat.comp (cechDegen C hf n j (Nat.le_of_succ_le_succ h)) (sn C hf n) :=
  (C.pb f (cechAug C hf (n+1)) hf).snd_lift _ _ _

theorem id1 : ∀ (n i j : Nat) (hj : j ≤ n + 1) (hij : i ≤ j),
        C.cat.comp (cechFace C hf n i (Nat.le_trans hij hj))
          (cechFace C hf (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
        C.cat.comp (cechFace C hf n j hj)
          (cechFace C hf (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))
  | n, 0, j, hj, _ => by rw [f0, f0, sf]
  | _, i+1, 0, _, h => absurd h (by omega)
  | 0, 0+1, 0+1, _, _ => (ff C hf 0 1 _).trans (ff C hf 0 0 _).symm
  | 0, i+2, j+1, hj, h => absurd h (by omega)
  | 0, 0+1, j+2, hj, h => absurd hj (by omega)
  | n+1, i+1, j+1, hj, h => by
      apply ext
      · rw [re (ff C hf _ _ _), re (ff C hf _ _ _), ff, ff]
      · rw [re (sf C hf _ _ _), re (sf C hf _ _ _), C.cat.assoc, C.cat.assoc, sf, sf,
          re (id1 n i j (by omega) (by omega)), C.cat.assoc]

theorem id2 : ∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n), i ≤ j →
        C.cat.comp (cechDegen C hf (n + 1) i (Nat.le_trans hi (Nat.le_succ _)))
          (cechDegen C hf n j hj) =
        C.cat.comp (cechDegen C hf (n + 1) (j + 1) (Nat.succ_le_succ hj))
          (cechDegen C hf n i hi)
  | n, 0, j, hi, hj, _ => by
      apply ext
      · rw [re (fd C hf _ _ _), re (fd C hf _ _ _)]
        cases n with
        | zero =>
          obtain rfl : j = 0 := by omega
          rfl
        | succ n => rw [fd, fd]
      · rw [re (sd0 C hf _ _), re (sd C hf _ _ _), C.cat.assoc, sd0, C.cat.id_comp, C.cat.comp_id]
  | _, i+1, 0, _, _, h => absurd h (by omega)
  | 0, i+1, j+1, hi, _, _ => absurd hi (by omega)
  | n+1, i+1, j+1, hi, hj, h => by
      apply ext
      · rw [re (fd C hf _ _ _), re (fd C hf _ _ _), fd, fd]
      · rw [re (sd C hf _ _ _), re (sd C hf _ _ _), C.cat.assoc, C.cat.assoc, sd, sd,
          re (id2 n i j (by omega) (by omega) (by omega)), C.cat.assoc]

theorem id3 : ∀ (n i j : Nat) (hj : j ≤ n) (hij : i ≤ j),
        C.cat.comp (cechFace C hf (n + 1) i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))))
          (cechDegen C hf (n + 1) (j + 1) (Nat.succ_le_succ hj)) =
        C.cat.comp (cechDegen C hf n j hj)
          (cechFace C hf n i (Nat.le_trans (Nat.le_trans hij hj) (Nat.le_succ _)))
  | n, 0, j, hj, _ => by rw [f0, f0, sd]
  | _, i+1, 0, _, h => absurd h (by omega)
  | 0, i+1, j+1, hj, _ => absurd hj (by omega)
  | n+1, i+1, j+1, hj, h => by
      apply ext
      · rw [re (ff C hf _ _ _), re (fd C hf _ _ _), fd, ff]
      · rw [re (sf C hf _ _ _), re (sd C hf _ _ _), C.cat.assoc, C.cat.assoc, sd, sf,
          re (id3 n i j (by omega) (by omega)), C.cat.assoc]

theorem id4a : ∀ (n j : Nat) (hj : j ≤ n),
        C.cat.comp (cechFace C hf n j (Nat.le_trans hj (Nat.le_succ _)))
          (cechDegen C hf n j hj) = C.cat.id (cechObj C hf n)
  | n, 0, _ => by rw [f0, sd0]
  | 0, j+1, hj => absurd hj (by omega)
  | n+1, j+1, hj => by
      apply ext
      · rw [re (ff C hf _ _ _), fd, C.cat.comp_id]
      · rw [re (sf C hf _ _ _), C.cat.assoc, sd, re (id4a n j (by omega)), C.cat.id_comp,
          C.cat.comp_id]

theorem id4b : ∀ (n j : Nat) (hj : j ≤ n),
        C.cat.comp (cechFace C hf n (j+1) (Nat.succ_le_succ hj))
          (cechDegen C hf n j hj) = C.cat.id (cechObj C hf n)
  | 0, 0, _ => fd0 C hf _
  | 0, j+1, hj => absurd hj (by omega)
  | n+1, 0, hj => by
      apply ext
      · rw [re (ff C hf _ _ _), fd, C.cat.comp_id]
      · rw [re (sf C hf _ _ _), C.cat.assoc, sd0, f0]
  | n+1, j+1, hj => by
      apply ext
      · rw [re (ff C hf _ _ _), fd, C.cat.comp_id]
      · rw [re (sf C hf _ _ _), C.cat.assoc, sd, re (id4b n j (by omega)), C.cat.id_comp,
          C.cat.comp_id]

theorem id5 : ∀ (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n), j < i →
        C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi))
          (cechDegen C hf (n + 1) j (Nat.le_trans hj (Nat.le_succ _))) =
        C.cat.comp (cechDegen C hf n j hj)
          (cechFace C hf n i hi)
  | _, 0, _, _, _, h => absurd h (by omega)
  | 0, i+1, j, hi, hj, h => by
      obtain rfl : j = 0 := by omega
      obtain rfl : i = 0 := by omega
      apply ext
      · rw [re (ff C hf _ _ _), fd, re (fd0 C hf _)]
        exact (C.cat.id_comp _).symm
      · rw [re (sf C hf _ _ _), C.cat.assoc, sd0, re (sd0 C hf _ _), C.cat.id_comp, C.cat.comp_id]
  | n+1, i+1, 0, hi, hj, h => by
      apply ext
      · rw [re (ff C hf _ _ _), fd, re (fd C hf _ _ _), ff]
      · rw [re (sf C hf _ _ _), C.cat.assoc, sd0, re (sd0 C hf _ _), C.cat.id_comp, C.cat.comp_id]
  | n+1, i+1, j+1, hi, hj, h => by
      apply ext
      · rw [re (ff C hf _ _ _), fd, re (fd C hf _ _ _), ff]
      · rw [re (sf C hf _ _ _), C.cat.assoc, sd, re (sd C hf _ _ _), C.cat.assoc, sf,
          re (id5 n i j (by omega) (by omega) (by omega)), C.cat.assoc]

theorem augface (n i : Nat) (hi : i ≤ n+1) :
    C.cat.comp (cechAug C hf n) (cechFace C hf n i hi) = cechAug C hf (n+1) :=
  (cechFacePack C hf n i hi).2
theorem augdegen (n i : Nat) (hi : i ≤ n) :
    C.cat.comp (cechAug C hf (n+1)) (cechDegen C hf n i hi) = cechAug C hf n :=
  (cechDegenPack C hf n i hi).2

theorem excond (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) (n : Nat) :
    C.cat.comp f (C.cat.comp s (cechAug C hf n)) =
      C.cat.comp (cechAug C hf n) (C.cat.id (cechObj C hf n)) := by
  rw [re hs, C.cat.id_comp, C.cat.comp_id]

def ex (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) (n : Nat) :
    C.cat.Hom (cechObj C hf n) (cechObj C hf (n+1)) :=
  (C.pb f (cechAug C hf n) hf).lift (C.cat.comp s (cechAug C hf n)) (C.cat.id _)
    (excond C hf s hs n)
theorem fex (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) (n : Nat) :
    C.cat.comp (fs C hf n) (ex C hf s hs n) = C.cat.comp s (cechAug C hf n) :=
  (C.pb f (cechAug C hf n) hf).fst_lift _ _ _
theorem sex (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) (n : Nat) :
    C.cat.comp (sn C hf n) (ex C hf s hs n) = C.cat.id _ :=
  (C.pb f (cechAug C hf n) hf).snd_lift _ _ _

theorem exface (s : C.cat.Hom B U) (hs : C.cat.comp f s = C.cat.id B) (n i : Nat)
    (hi : i ≤ n + 1) :
    C.cat.comp (cechFace C hf (n + 1) (i + 1) (Nat.succ_le_succ hi)) (ex C hf s hs (n + 1)) =
            C.cat.comp (ex C hf s hs n) (cechFace C hf n i hi) := by
  apply ext
  · rw [re (ff C hf _ _ _), fex, re (fex C hf s hs n), C.cat.assoc, augface]
  · rw [re (sf C hf _ _ _), C.cat.assoc, sex, re (sex C hf s hs n), C.cat.id_comp, C.cat.comp_id]

theorem colim (D : Cat) (L : Functor C.cat D) (e : D.Hom (L.obj B) (L.obj U))
    (he : D.comp (L.map f) e = D.id _)
    (H : ∀ (Z : D.Obj) (h : D.Hom (L.obj U) Z),
      D.comp h (L.map (fs C hf 0)) = D.comp h (L.map (sn C hf 0)) →
      D.comp h (D.comp e (L.map f)) = h) :
    IsAugSimpColimit D (fun n => L.obj (cechObj C hf n)) (L.obj B)
            (fun n => L.map (cechAug C hf n))
            (fun n i hi => L.map (cechFace C hf n i hi)) := by
  refine ⟨fun n i hi => ?_, fun Z h hh => ⟨D.comp (h 0) e, ?_, ?_⟩⟩
  · show D.comp (L.map _) (L.map _) = L.map _
    rw [← L.map_comp, augface]
  · intro n
    induction n with
    | zero =>
      show D.comp (D.comp (h 0) e) (L.map f) = h 0
      exact (D.assoc (h 0) e (L.map f)).trans
        (H Z (h 0) ((hh 0 1 (Nat.le_refl _)).trans (hh 0 0 (Nat.zero_le _)).symm))
    | succ n ih =>
      show D.comp (D.comp (h 0) e) (L.map (cechAug C hf (n+1))) = h (n+1)
      rw [← hh n 0 (Nat.zero_le _), ← augface C hf n 0 (Nat.zero_le _), L.map_comp, ← D.assoc]
      exact congrArg (fun z => D.comp z _) ih
  · intro u' hu
    exact (D.comp_id u').symm.trans ((congrArg (D.comp u') he.symm).trans
      ((D.assoc u' (L.map f) e).symm.trans
        (congrArg (fun z : D.Hom (L.obj U) Z => D.comp z e) (hu 0))))

theorem Waug (hw : C.W f) : ∀ n, C.W (cechAug C hf n)
  | 0 => hw
  | n+1 => C.W_comp (Waug hw n) (C.AF_pb f _ hf hw)

end cech

section fact
variable (C : CFO)

theorem isoF {P X Y Z : C.cat.Obj} {f : C.cat.Hom X Z} {g : C.cat.Hom Y Z}
    {a : C.cat.Hom P X} {b : C.cat.Hom P Y} (h : IsPullback C.cat f g a b) (hf : C.F f) :
    ∃ t : C.cat.Hom P (C.pb f g hf).P, IsIso C.cat t ∧ C.cat.comp (C.pb f g hf).snd t = b := by
  obtain ⟨k, k1, k2, _⟩ := h.2 _ _ _ (C.pb f g hf).comm
  refine ⟨(C.pb f g hf).lift a b h.1, ⟨k, ?_, ?_⟩, (C.pb f g hf).snd_lift _ _ _⟩
  · obtain ⟨m, _, _, hm⟩ := h.2 _ a b h.1
    rw [hm (C.cat.id P) (C.cat.comp_id _) (C.cat.comp_id _)]
    apply hm
    · rw [re k1, (C.pb f g hf).fst_lift]
    · rw [re k2, (C.pb f g hf).snd_lift]
  · apply (C.pb f g hf).uniq
    · rw [re ((C.pb f g hf).fst_lift _ _ _), k1, C.cat.comp_id]
    · rw [re ((C.pb f g hf).snd_lift _ _ _), k2, C.cat.comp_id]

theorem Fpb {P X Y Z : C.cat.Obj} {f : C.cat.Hom X Z} {g : C.cat.Hom Y Z}
    {a : C.cat.Hom P X} {b : C.cat.Hom P Y} (h : IsPullback C.cat f g a b) (hf : C.F f) :
    C.F b := by
  obtain ⟨t, ht, e⟩ := isoF C h hf
  rw [← e]; exact C.F_comp (C.F_pb f g hf) (C.iso_F _ ht)

theorem prodsnd (X Y : C.cat.Obj) : C.F (C.prod X Y).snd := by
  refine Fpb C (f := C.toTerm X) (g := C.toTerm Y) (a := (C.prod X Y).fst) ⟨?_, ?_⟩ (C.toTerm_fib X)
  · exact (C.toTerm_uniq _).trans (C.toTerm_uniq _).symm
  · intro W u v _
    refine ⟨(C.prod X Y).pair u v, (C.prod X Y).fst_pair _ _, (C.prod X Y).snd_pair _ _, ?_⟩
    intro h' h1 h2
    exact (C.prod X Y).uniq (h1.trans ((C.prod X Y).fst_pair _ _).symm)
      (h2.trans ((C.prod X Y).snd_pair _ _).symm)

theorem prodfst (X Y : C.cat.Obj) : C.F (C.prod X Y).fst := by
  refine Fpb C (f := C.toTerm Y) (g := C.toTerm X) (a := (C.prod X Y).snd) ⟨?_, ?_⟩ (C.toTerm_fib Y)
  · exact (C.toTerm_uniq _).trans (C.toTerm_uniq _).symm
  · intro W v u _
    refine ⟨(C.prod X Y).pair u v, (C.prod X Y).snd_pair _ _, (C.prod X Y).fst_pair _ _, ?_⟩
    intro h' h2 h1
    exact (C.prod X Y).uniq (h1.trans ((C.prod X Y).fst_pair _ _).symm)
      (h2.trans ((C.prod X Y).snd_pair _ _).symm)

theorem brown {A B : C.cat.Obj} (u : C.cat.Hom A B) :
      ∃ (P : C.cat.Obj) (i : C.cat.Hom A P) (r : C.cat.Hom P A) (p : C.cat.Hom P B),
        C.cat.comp p i = u ∧
        C.cat.comp r i = C.cat.id A ∧
        C.F r ∧ C.W r ∧ C.W i ∧ C.F p ∧
        (C.W u → C.W p) := by
  let BB := C.prod B B
  let AB := C.prod A B
  let ev0 := C.cat.comp BB.fst (C.pathEv B)
  let ev1 := C.cat.comp BB.snd (C.pathEv B)
  have e0 : C.cat.comp ev0 (C.pathConst B) = C.cat.id B := by
    show C.cat.comp (C.cat.comp BB.fst (C.pathEv B)) _ = _
    rw [C.cat.assoc, C.pathEv_const]; exact BB.fst_pair _ _
  have e1 : C.cat.comp ev1 (C.pathConst B) = C.cat.id B := by
    show C.cat.comp (C.cat.comp BB.snd (C.pathEv B)) _ = _
    rw [C.cat.assoc, C.pathEv_const]; exact BB.snd_pair _ _
  have F0 : C.F ev0 := C.F_comp (prodfst C B B) (C.pathEv_F B)
  have W0 : C.W ev0 := C.W_of_comp_right (by rw [e0]; exact C.W_id B) (C.pathConst_W B)
  let Q := C.pb ev0 u F0
  let i := Q.lift (C.cat.comp (C.pathConst B) u) (C.cat.id A)
    (by rw [re e0, C.cat.id_comp, C.cat.comp_id])
  have i1 : C.cat.comp Q.fst i = C.cat.comp (C.pathConst B) u := Q.fst_lift _ _ _
  have i2 : C.cat.comp Q.snd i = C.cat.id A := Q.snd_lift _ _ _
  have Wr : C.W Q.snd := C.AF_pb _ _ F0 W0
  have Wi : C.W i := C.W_of_comp_left (by rw [i2]; exact C.W_id A) Wr
  let p := C.cat.comp ev1 Q.fst
  have pi : C.cat.comp p i = u := by
    show C.cat.comp (C.cat.comp ev1 Q.fst) i = u
    rw [C.cat.assoc, i1, re e1, C.cat.id_comp]
  let g : C.cat.Hom AB.P BB.P := BB.pair (C.cat.comp u AB.fst) AB.snd
  have g1 : C.cat.comp BB.fst g = C.cat.comp u AB.fst := BB.fst_pair _ _
  have g2 : C.cat.comp BB.snd g = AB.snd := BB.snd_pair _ _
  let b : C.cat.Hom Q.P AB.P := AB.pair Q.snd p
  have b1 : C.cat.comp AB.fst b = Q.snd := AB.fst_pair _ _
  have b2 : C.cat.comp AB.snd b = p := AB.snd_pair _ _
  have Fb : C.F b := by
    refine Fpb C (f := C.pathEv B) (g := g) (a := Q.fst) ⟨?_, ?_⟩ (C.pathEv_F B)
    · apply BB.uniq
      · rw [re g1, C.cat.assoc, b1, ← C.cat.assoc]; exact Q.comm
      · rw [re g2, b2, ← C.cat.assoc]
    · intro W x y hxy
      have c1 : C.cat.comp ev0 x = C.cat.comp u (C.cat.comp AB.fst y) := by
        show C.cat.comp (C.cat.comp BB.fst (C.pathEv B)) x = _
        rw [C.cat.assoc, hxy, re g1, C.cat.assoc]
      have c2 : C.cat.comp ev1 x = C.cat.comp AB.snd y := by
        show C.cat.comp (C.cat.comp BB.snd (C.pathEv B)) x = _
        rw [C.cat.assoc, hxy, re g2]
      have l1 := Q.fst_lift _ _ c1
      have l2 := Q.snd_lift _ _ c1
      refine ⟨Q.lift _ _ c1, l1, ?_, ?_⟩
      · apply AB.uniq
        · rw [re b1, l2]
        · rw [re b2]
          show C.cat.comp (C.cat.comp ev1 Q.fst) _ = _
          rw [C.cat.assoc, l1, c2]
      · intro h' h1 h2
        apply Q.uniq
        · rw [h1, l1]
        · rw [l2, ← h2, re b1]
  refine ⟨Q.P, i, Q.snd, p, pi, i2, C.F_pb _ _ F0, Wr, Wi, ?_, ?_⟩
  · rw [← b2]; exact C.F_comp (prodsnd C A B) Fb
  · intro hu
    exact C.W_of_comp_right (by rw [pi]; exact hu) Wi

end fact

theorem iso_id (C : Cat) (X : C.Obj) : IsIso C (C.id X) := ⟨C.id X, C.id_comp _, C.id_comp _⟩
theorem iso_comp {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : IsIso C g) (hf : IsIso C f) : IsIso C (C.comp g f) := by
  obtain ⟨g', a, b⟩ := hg
  obtain ⟨f', c, d⟩ := hf
  refine ⟨C.comp f' g', ?_, ?_⟩
  · rw [C.assoc, re a, C.id_comp, c]
  · rw [C.assoc, re d, C.id_comp, b]
theorem iso_left {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (h : IsIso C (C.comp g f)) (hg : IsIso C g) : IsIso C f := by
  obtain ⟨g', a, b⟩ := hg
  have : f = C.comp g' (C.comp g f) := by rw [re a, C.id_comp]
  rw [this]; exact iso_comp ⟨g, b, a⟩ h
theorem iso_right {C : Cat} {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (h : IsIso C (C.comp g f)) (hf : IsIso C f) : IsIso C g := by
  obtain ⟨f', a, b⟩ := hf
  have : g = C.comp (C.comp g f) f' := by rw [C.assoc, b, C.comp_id]
  rw [this]; exact iso_comp h ⟨f, b, a⟩

def E : Cat where
  Obj := (X : Type) × (X → X)
  Hom X Y := { f : X.1 → Y.1 // ∀ x, f (X.2 x) = Y.2 (f x) }
  id X := ⟨fun x => x, fun _ => rfl⟩
  comp g f := ⟨fun x => g.1 (f.1 x), fun x => (congrArg g.1 (f.2 x)).trans (g.2 (f.1 x))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Ty : Cat where
  Obj := Type
  Hom X Y := X → Y
  id X := fun x => x
  comp g f := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem Eext {X Y : E.Obj} {f g : E.Hom X Y} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)
theorem Eapp {X Y : E.Obj} {f g : E.Hom X Y} (h : f = g) (x : X.1) : f.1 x = g.1 x := by rw [h]

def Epb {X Y Z : E.Obj} (f : E.Hom X Z) (g : E.Hom Y Z) : PullbackData E f g where
  P := ⟨{ p : X.1 × Y.1 // f.1 p.1 = g.1 p.2 },
    fun p => ⟨(X.2 p.1.1, Y.2 p.1.2), by show f.1 (X.2 _) = g.1 (Y.2 _); rw [f.2, g.2, p.2]⟩⟩
  fst := ⟨fun p => p.1.1, fun _ => rfl⟩
  snd := ⟨fun p => p.1.2, fun _ => rfl⟩
  comm := Eext fun p => p.2
  lift u v h := ⟨fun w => ⟨(u.1 w, v.1 w), Eapp h w⟩, fun w =>
    Subtype.ext (Prod.ext (u.2 w) (v.2 w))⟩
  fst_lift _ _ _ := rfl
  snd_lift _ _ _ := rfl
  uniq h1 h2 := Eext fun w => Subtype.ext (Prod.ext (Eapp h1 w) (Eapp h2 w))

def Eprod (X Y : E.Obj) : ProdData E X Y where
  P := ⟨X.1 × Y.1, fun p => (X.2 p.1, Y.2 p.2)⟩
  fst := ⟨fun p => p.1, fun _ => rfl⟩
  snd := ⟨fun p => p.2, fun _ => rfl⟩
  pair u v := ⟨fun w => (u.1 w, v.1 w), fun w => Prod.ext (u.2 w) (v.2 w)⟩
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  uniq h1 h2 := Eext fun w => Prod.ext (Eapp h1 w) (Eapp h2 w)

def K : CFO where
  cat := E
  W f := IsIso E f
  F _ := True
  term := ⟨Unit, fun x => x⟩
  toTerm X := ⟨fun _ => (), fun _ => rfl⟩
  toTerm_uniq _ := Eext fun _ => rfl
  toTerm_fib _ := trivial
  prod := Eprod
  iso_W _ h := h
  iso_F _ _ := trivial
  W_id := iso_id E
  W_comp := iso_comp
  W_of_comp_left := iso_left
  W_of_comp_right := iso_right
  F_id _ := trivial
  F_comp _ _ := trivial
  pb f g _ := Epb f g
  F_pb _ _ _ := trivial
  AF_pb f g _ hf := by
    obtain ⟨f', a, b⟩ := hf
    have h : E.comp f (E.comp f' g) = E.comp g (E.id _) := by rw [re b, E.id_comp, E.comp_id]
    refine ⟨(Epb f g).lift _ _ h, ?_, (Epb f g).snd_lift _ _ h⟩
    apply (Epb f g).uniq
    · rw [re ((Epb f g).fst_lift _ _ h), E.assoc, ← (Epb f g).comm, re a, E.id_comp, E.comp_id]
    · rw [re ((Epb f g).snd_lift _ _ h), E.id_comp, E.comp_id]
  pathObj X := X
  pathConst X := E.id X
  pathEv X := (Eprod X X).pair (E.id X) (E.id X)
  pathConst_W := iso_id E
  pathEv_F _ := trivial
  pathEv_const _ := rfl

def Fx : Functor E Ty where
  obj X := { x : X.1 // X.2 x = x }
  map f := fun x => ⟨f.1 x.1, by rw [← f.2, x.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem Fxpb : PreservesPullbacks Fx := by
  intro P X Y Z f g a b h
  refine ⟨?_, ?_⟩
  · rw [← Fx.map_comp, h.1, Fx.map_comp]
  · intro W u v e
    let W' : E.Obj := ⟨W, fun x => x⟩
    let u' : E.Hom W' X := ⟨fun w => (u w).1, fun w => (u w).2.symm⟩
    let v' : E.Hom W' Y := ⟨fun w => (v w).1, fun w => (v w).2.symm⟩
    obtain ⟨k, k1, k2, k3⟩ := h.2 W' u' v' (Eext fun w => congrArg Subtype.val (congrFun e w))
    refine ⟨fun w => ⟨k.1 w, (k.2 w).symm⟩, ?_, ?_, ?_⟩
    · funext w; exact Subtype.ext (Eapp k1 w)
    · funext w; exact Subtype.ext (Eapp k2 w)
    · intro h' h1 h2
      have := k3 ⟨fun w => (h' w).1, fun w => (h' w).2.symm⟩
        (Eext fun w => congrArg Subtype.val (congrFun h1 w))
        (Eext fun w => congrArg Subtype.val (congrFun h2 w))
      funext w
      exact Subtype.ext (Eapp this w)

def U0 : E.Obj := ⟨Bool, not⟩
def B0 : E.Obj := ⟨Unit, fun x => x⟩
def q : E.Hom U0 B0 := ⟨fun _ => (), fun _ => rfl⟩
theorem hq : K.F (X := U0) (Y := B0) q := trivial

theorem nofix : ∀ n, Fx.obj (cechObj K hq n) → False
  | 0 => fun x => by
      obtain ⟨x, hx⟩ := x
      change Bool at x
      change (!x) = x at hx
      cases x <;> cases hx
  | n+1 => fun x => nofix n (Fx.map (cechFace K hq n 0 (Nat.zero_le _)) x)

theorem colimC : IsAugSimpColimit K.cat (cechObj K hq) B0 (cechAug K hq) (cechFace K hq) := by
  refine ⟨fun n i hi => augface K hq n i hi, fun Z h hh => ?_⟩
  have key : (h 0).1 false = (h 0).1 true := by
    have e := (hh 0 1 (Nat.le_refl _)).trans (hh 0 0 (Nat.zero_le _)).symm
    exact Eapp e (⟨(false, true), rfl⟩ : (Epb q q).P.1)
  have c : ∀ x : Bool, (h 0).1 x = (h 0).1 true := fun x => by
    cases x
    · exact key
    · rfl
  refine ⟨⟨fun _ => (h 0).1 true, fun _ => key.symm.trans ((h 0).2 true)⟩, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact Eext fun x => (c x).symm
    | succ n ih =>
      rw [← hh n 0 (Nat.zero_le _), ← augface K hq n 0 (Nat.zero_le _)]
      exact (K.cat.assoc _ _ _).symm.trans (congrArg (fun z => K.cat.comp z _) ih)
  · intro u' hu
    exact Eext fun x => Eapp (hu 0) true

theorem nocolim : ¬ IsAugSimpColimit Ty (fun n => Fx.obj (cechObj K hq n)) (Fx.obj B0)
          (fun n => Fx.map (cechAug K hq n))
          (fun n i hi => Fx.map (cechFace K hq n i hi)) := by
  intro h
  obtain ⟨u, _⟩ := h.2 Empty (fun n x => (nofix n x).elim)
    (fun n i hi => funext fun x => (nofix (n+1) x).elim)
  exact (u ⟨(), rfl⟩).elim

theorem isPb (C : CFO) {X Y Z : C.cat.Obj} (f : C.cat.Hom X Z) (g : C.cat.Hom Y Z) (hf : C.F f) :
    IsPullback C.cat f g (C.pb f g hf).fst (C.pb f g hf).snd :=
  ⟨(C.pb f g hf).comm, fun _ u v h => ⟨(C.pb f g hf).lift u v h, (C.pb f g hf).fst_lift _ _ _,
    (C.pb f g hf).snd_lift _ _ _, fun _ h1 h2 => (C.pb f g hf).uniq
      (h1.trans ((C.pb f g hf).fst_lift _ _ _).symm)
      (h2.trans ((C.pb f g hf).snd_lift _ _ _).symm)⟩⟩

theorem inv : InvertsW K Fx := by
  intro X Y w hw
  obtain ⟨v, a, b⟩ := hw
  exact ⟨Fx.map v, (Fx.map_comp _ _).symm.trans ((congrArg (fun z => Fx.map z) a).trans (Fx.map_id _)),
      (Fx.map_comp _ _).symm.trans ((congrArg (fun z => Fx.map z) b).trans (Fx.map_id _))⟩

end OMA.S_mo_172710.Pf

open OMA.S_mo_172710.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_172710.main := by
  refine ⟨fun C _ _ u => brown C u, fun C _ _ _ hf => ⟨id1 C hf, id2 C hf, id3 C hf,
    fun n j hj => ⟨id4a C hf n j hj, id4b C hf n j hj⟩, id5 C hf⟩, ?_,
    ⟨K, U0, B0, q, hq, Ty, Fx, inv, Fxpb, colimC, nocolim⟩⟩
  intro C U B f hf
  refine ⟨fun s hs => ⟨⟨ex C hf s hs, fun n => ?_, exface C hf s hs⟩, fun D L => ?_⟩,
      fun hw => ⟨Waug C hf hw, fun n i hi => ?_, fun n j hj => ?_, fun D L hL => ?_⟩, ?_⟩
  · rw [f0, sex]
  · refine colim C hf D L (L.map s) (by rw [← L.map_comp, hs, L.map_id]) fun Z h e => ?_
    have a := fex C hf s hs 0
    have b := sex C hf s hs 0
    have a' : D.comp (L.map (fs C hf 0)) (L.map (ex C hf s hs 0)) =
        D.comp (L.map s) (L.map f) := by rw [← L.map_comp, a, ← L.map_comp]; rfl
    have b' : D.comp (L.map (sn C hf 0)) (L.map (ex C hf s hs 0)) = D.id _ := by
      rw [← L.map_comp, b, L.map_id]
    exact (congrArg (D.comp h) a'.symm).trans ((D.assoc h _ _).symm.trans
      ((congrArg (fun z => D.comp z (L.map (ex C hf s hs 0))) e).trans
        ((D.assoc h _ _).trans ((congrArg (D.comp h) b').trans (D.comp_id h)))))
  · exact C.W_of_comp_left (by rw [augface]; exact Waug C hf hw _) (Waug C hf hw n)
  · exact C.W_of_comp_left (by rw [augdegen]; exact Waug C hf hw _) (Waug C hf hw (n+1))
  · obtain ⟨e, e1, e2⟩ := hL f hw
    exact colim C hf D L e e2 fun Z h _ => by rw [e1, D.comp_id]
  · intro B' w g hw hg D L hL hP
    obtain ⟨v, v1, v2⟩ := hL w hw
    have he : D.comp (L.map f) (D.comp (L.map g) v) = D.id _ := by
      rw [← D.assoc, ← L.map_comp, hg, v2]
    refine colim C hf D L (D.comp (L.map g) v) he fun Z h e => ?_
    obtain ⟨t, t1, t2, _⟩ := (hP _ _ _ _ (isPb C f f hf)).2 _
      (D.comp (D.comp (L.map g) v) (L.map f)) (D.id _)
      (by rw [← D.assoc, he, D.id_comp, D.comp_id])
    rw [← t1]
    refine (D.assoc _ _ _).symm.trans ((congrArg (fun z => D.comp z t) e).trans ?_)
    exact (D.assoc _ _ _).trans ((congrArg (D.comp h) t2).trans (D.comp_id _))
