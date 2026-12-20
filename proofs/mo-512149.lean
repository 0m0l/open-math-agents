import OMAStatements.S_mo_512149
import Mathlib
-- Credit: @pankajarm

namespace OMA.X512149
open OMA.S_mo_512149

instance instACG (A : AbGrp) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add (fun a => by
      change A.add (A.neg a) a = A.zero
      rw [A.add_comm]; exact A.add_neg a) with
    add_comm := A.add_comm }

theorem add_eq (A : AbGrp) (a b : A.Carrier) : A.add a b = a + b := rfl
theorem neg_eq (A : AbGrp) (a : A.Carrier) : A.neg a = -a := rfl
theorem zero_eq (A : AbGrp) : A.zero = 0 := rfl

/-- transport along a degree equality -/
def T (H : Int → AbGrp) {m m' : Int} (h : m = m') (x : (H m).Carrier) : (H m').Carrier :=
  cast (congrArg (fun k => (H k).Carrier) h) x

theorem cast_T (H : Int → AbGrp) {m m' : Int} (h : m = m') (x : (H m).Carrier) :
    cast (congrArg (fun k => (H k).Carrier) h) x = T H h x := rfl

theorem cast_TD (D : DgCat) {X Y : D.Obj} {m m' : Int} (hm : m = m')
    (p : (D.Hom X Y m).Carrier = (D.Hom X Y m').Carrier) (x : (D.Hom X Y m).Carrier) :
    cast p x = T (fun k => D.Hom X Y k) hm x := by subst hm; rfl

theorem T_add (H : Int → AbGrp) {m m' : Int} (h : m = m') (x y : (H m).Carrier) :
    T H h (x + y) = T H h x + T H h y := by subst h; rfl

theorem T_neg (H : Int → AbGrp) {m m' : Int} (h : m = m') (x : (H m).Carrier) :
    T H h (-x) = -T H h x := by subst h; rfl

theorem T_zero (H : Int → AbGrp) {m m' : Int} (h : m = m') :
    T H h (0 : (H m).Carrier) = 0 := by subst h; rfl

theorem T_T (H : Int → AbGrp) {m m' m'' : Int} (h : m = m') (h' : m' = m'')
    (x : (H m).Carrier) : T H h' (T H h x) = T H (h.trans h') x := by subst h; subst h'; rfl

theorem T_self (H : Int → AbGrp) {m : Int} (h : m = m) (x : (H m).Carrier) :
    T H h x = x := rfl

theorem T_inj (H : Int → AbGrp) {m m' : Int} (h : m = m') (x y : (H m).Carrier) :
    T H h x = T H h y ↔ x = y := by subst h; rfl

section dg
variable (D : DgCat)

theorem diff_neg {X Y : D.Obj} (i : Int) (f : (D.Hom X Y i).Carrier) :
    D.diff i (-f) = -D.diff i f := by
  have h := D.diff_add i f (-f)
  rw [add_eq, add_eq, add_neg_cancel,
    show D.diff i (0 : (D.Hom X Y i).Carrier) = 0 from D.diff_zero i] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem diff_zero' {X Y : D.Obj} (i : Int) : D.diff i (0 : (D.Hom X Y i).Carrier) = 0 :=
  D.diff_zero i

theorem diff_add' {X Y : D.Obj} (i : Int) (f g : (D.Hom X Y i).Carrier) :
    D.diff i (f + g) = D.diff i f + D.diff i g := D.diff_add i f g

theorem comp_add_left' {X Y Z : D.Obj} {j i : Int} (g₁ g₂ : (D.Hom Y Z j).Carrier)
    (f : (D.Hom X Y i).Carrier) : D.comp (g₁ + g₂) f = D.comp g₁ f + D.comp g₂ f :=
  D.comp_add_left g₁ g₂ f

theorem comp_add_right' {X Y Z : D.Obj} {j i : Int} (g : (D.Hom Y Z j).Carrier)
    (f₁ f₂ : (D.Hom X Y i).Carrier) : D.comp g (f₁ + f₂) = D.comp g f₁ + D.comp g f₂ :=
  D.comp_add_right g f₁ f₂

theorem comp_zero_left' {X Y Z : D.Obj} {j i : Int} (f : (D.Hom X Y i).Carrier) :
    D.comp (0 : (D.Hom Y Z j).Carrier) f = 0 := D.comp_zero_left f

theorem comp_zero_right' {X Y Z : D.Obj} {j i : Int} (g : (D.Hom Y Z j).Carrier) :
    D.comp g (0 : (D.Hom X Y i).Carrier) = 0 := D.comp_zero_right g

theorem comp_neg_left {X Y Z : D.Obj} {j i : Int} (g : (D.Hom Y Z j).Carrier)
    (f : (D.Hom X Y i).Carrier) : D.comp (-g) f = -D.comp g f := by
  have h := D.comp_add_left g (-g) f
  rw [add_eq, add_eq, add_neg_cancel,
    show D.comp (0 : (D.Hom Y Z j).Carrier) f = 0 from D.comp_zero_left f] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem comp_neg_right {X Y Z : D.Obj} {j i : Int} (g : (D.Hom Y Z j).Carrier)
    (f : (D.Hom X Y i).Carrier) : D.comp g (-f) = -D.comp g f := by
  have h := D.comp_add_right g f (-f)
  rw [add_eq, add_eq, add_neg_cancel,
    show D.comp g (0 : (D.Hom X Y i).Carrier) = 0 from D.comp_zero_right g] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem comp_T_left {X Y Z : D.Obj} {j j' i : Int} (h : j = j') (g : (D.Hom Y Z j).Carrier)
    (f : (D.Hom X Y i).Carrier) :
    D.comp (T (fun k => D.Hom Y Z k) h g) f =
      T (fun k => D.Hom X Z k) (congrArg (· + i) h) (D.comp g f) := by subst h; rfl

theorem comp_T_right {X Y Z : D.Obj} {j i i' : Int} (h : i = i') (g : (D.Hom Y Z j).Carrier)
    (f : (D.Hom X Y i).Carrier) :
    D.comp g (T (fun k => D.Hom X Y k) h f) =
      T (fun k => D.Hom X Z k) (congrArg (j + ·) h) (D.comp g f) := by subst h; rfl

theorem diff_T {X Y : D.Obj} {i i' : Int} (h : i = i') (f : (D.Hom X Y i).Carrier) :
    D.diff i' (T (fun k => D.Hom X Y k) h f) =
      T (fun k => D.Hom X Y k) (congrArg (· + 1) h) (D.diff i f) := by subst h; rfl

theorem assoc' {W X Y Z : D.Obj} {k j i : Int}
    (h : (D.Hom Y Z k).Carrier) (g : (D.Hom X Y j).Carrier) (f : (D.Hom W X i).Carrier) :
    D.comp h (D.comp g f) = T (fun m => D.Hom W Z m) (Int.add_assoc k j i)
      (D.comp (D.comp h g) f) := D.comp_assoc h g f

theorem id_comp' {X Y : D.Obj} {i : Int} (f : (D.Hom X Y i).Carrier) :
    D.comp (D.id Y) f = T (fun k => D.Hom X Y k) (Int.zero_add i).symm f := D.id_comp f

theorem comp_id' {X Y : D.Obj} {i : Int} (f : (D.Hom X Y i).Carrier) :
    D.comp f (D.id X) = T (fun k => D.Hom X Y k) (Int.add_zero i).symm f := D.comp_id f

theorem zsign_even (A : AbGrp) (i : Int) (h : i % 2 = 0) (a : A.Carrier) :
    zsign A i a = a := by simp [zsign, h]

theorem zsign_odd (A : AbGrp) (i : Int) (h : i % 2 = 1) (a : A.Carrier) :
    zsign A i a = -a := by simp [zsign, h]; rfl

theorem leibniz' {X Y Z : D.Obj} {j i : Int}
    (g : (D.Hom Y Z j).Carrier) (f : (D.Hom X Y i).Carrier) :
    D.diff (j + i) (D.comp g f) =
      T (fun m => D.Hom X Z m) (by rw [Int.add_assoc, Int.add_comm 1 i, ← Int.add_assoc])
          (D.comp (D.diff j g) f) +
        zsign (D.Hom X Z (j + i + 1)) j
          (T (fun m => D.Hom X Z m) (Int.add_assoc j i 1).symm (D.comp g (D.diff i f))) :=
  D.leibniz g f

end dg

section fun_
variable {B D : DgCat} (G : DgFunctor B D)

theorem map_neg {X Y : B.Obj} {i : Int} (f : (B.Hom X Y i).Carrier) :
    G.map (-f) = -G.map f := by
  have h := G.map_add f (-f)
  rw [add_eq, add_eq, add_neg_cancel,
    show G.map (0 : (B.Hom X Y i).Carrier) = 0 from G.map_zero i] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem map_add' {X Y : B.Obj} {i : Int} (f g : (B.Hom X Y i).Carrier) :
    G.map (f + g) = G.map f + G.map g := G.map_add f g

theorem map_zero' {X Y : B.Obj} {i : Int} : G.map (0 : (B.Hom X Y i).Carrier) = 0 :=
  G.map_zero i

theorem map_T {X Y : B.Obj} {i i' : Int} (h : i = i') (f : (B.Hom X Y i).Carrier) :
    G.map (T (fun k => B.Hom X Y k) h f) = T (fun k => D.Hom (G.obj X) (G.obj Y) k) h (G.map f) := by
  subst h; rfl

theorem diff_map {X Y : B.Obj} {i : Int} (f : (B.Hom X Y i).Carrier) :
    D.diff i (G.map f) = G.map (B.diff i f) := (G.map_diff f).symm

end fun_


theorem zsign_zero (A : AbGrp) (a : A.Carrier) : zsign A 0 a = a := by simp [zsign]

theorem zsign_zero_arg (A : AbGrp) (i : Int) : zsign A i (0 : A.Carrier) = 0 := by
  unfold zsign; split_ifs
  · rfl
  · exact neg_zero

theorem diff_diff' (D : DgCat) {X Y : D.Obj} (i : Int) (f : (D.Hom X Y i).Carrier) :
    D.diff (i + 1) (D.diff i f) = 0 := D.diff_diff i f

theorem map_id' {B D : DgCat} (G : DgFunctor B D) (X : B.Obj) : G.map (B.id X) = D.id (G.obj X) :=
  G.map_id X

theorem map_comp' {B D : DgCat} (G : DgFunctor B D) {X Y Z : B.Obj} {j i : Int}
    (g : (B.Hom Y Z j).Carrier) (f : (B.Hom X Y i).Carrier) :
    G.map (B.comp g f) = D.comp (G.map g) (G.map f) := G.map_comp g f

section hfp
variable {B C D : DgCat} {G : DgFunctor B D} {L : DgFunctor C D}

theorem hfp_ext {E₁ E₂ : HfpObj G L} {i : Int} (x y : HfpHom E₁ E₂ i) (h1 : x.mu = y.mu)
    (h2 : x.nu = y.nu) (h3 : x.gamma = y.gamma) : x = y := by
  cases x; cases y; simp_all

theorem hcast_mu {E₁ E₂ : HfpObj G L} {i i' : Int} (h : i = i')
    (p : HfpHom E₁ E₂ i = HfpHom E₁ E₂ i') (x : HfpHom E₁ E₂ i) :
    (cast p x).mu = T (fun k => B.Hom E₁.objB E₂.objB k) h x.mu := by subst h; rfl

theorem hcast_nu {E₁ E₂ : HfpObj G L} {i i' : Int} (h : i = i')
    (p : HfpHom E₁ E₂ i = HfpHom E₁ E₂ i') (x : HfpHom E₁ E₂ i) :
    (cast p x).nu = T (fun k => C.Hom E₁.objC E₂.objC k) h x.nu := by subst h; rfl

theorem hcast_gamma {E₁ E₂ : HfpObj G L} {i i' : Int} (h : i - 1 = i' - 1)
    (p : HfpHom E₁ E₂ i = HfpHom E₁ E₂ i') (x : HfpHom E₁ E₂ i) :
    (cast p x).gamma =
      T (fun k => D.Hom (G.obj E₁.objB) (L.obj E₂.objC) k) h x.gamma := by
  obtain rfl : i = i' := by omega
  rfl

theorem phi_diff (E₁ E₂ : HfpObj G L) (i : Int) (mu : (B.Hom E₁.objB E₂.objB i).Carrier)
    (nu : (C.Hom E₁.objC E₂.objC i).Carrier) :
    D.diff i (hfpPhi E₁ E₂ i mu nu) = hfpPhi E₁ E₂ (i + 1) (B.diff i mu) (C.diff i nu) := by
  have g1 : D.diff 0 E₁.gluing = 0 := E₁.isEquiv.1
  have g2 : D.diff 0 E₂.gluing = 0 := E₂.isEquiv.1
  simp only [hfpPhi, add_eq, neg_eq, cast_T, cast_TD, diff_add', diff_neg, diff_T, leibniz', g1, g2,
    comp_zero_left', comp_zero_right', T_zero, zsign_zero, zsign_zero_arg, zero_add, add_zero,
    diff_map, T_T]


theorem hfp_dd (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i) :
    hfpDiff (i + 1) (hfpDiff i x) = hfpZero E₁ E₂ (i + 1 + 1) := by
  apply hfp_ext
  · exact B.diff_diff i x.mu
  · exact C.diff_diff i x.nu
  · simp (disch := omega) only [hfpDiff, hfpZero, add_eq, neg_eq, zero_eq, cast_T, cast_TD, diff_add', diff_neg, diff_T,
      T_T, T_add, T_neg, phi_diff, diff_diff', T_zero, neg_zero, zero_add, neg_add_cancel]

theorem hfp_did (E : HfpObj G L) : hfpDiff 0 (hfpId E) = hfpZero E E 1 := by
  apply hfp_ext
  · exact B.diff_id _
  · exact C.diff_id _
  · simp (disch := omega) only [hfpDiff, hfpId, hfpZero, hfpPhi, add_eq, neg_eq, zero_eq, cast_T, cast_TD, diff_add',
      diff_neg, diff_T, diff_zero', T_T, T_add, T_neg, T_zero, neg_zero, zero_add, map_id',
      comp_id', id_comp', add_neg_cancel]

theorem hfp_idc (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i) :
    hfpComp (hfpId E₂) x = cast (congrArg (fun k => HfpHom E₁ E₂ k) (Int.zero_add i).symm) x := by
  apply hfp_ext
  · rw [hcast_mu (by omega)]; exact B.id_comp _
  · rw [hcast_nu (by omega)]; exact C.id_comp _
  · rw [hcast_gamma (by omega)]
    simp (disch := omega) only [hfpComp, hfpId, add_eq, neg_eq, zero_eq, cast_T, cast_TD, comp_zero_left', T_zero,
      zero_add, zsign_zero, map_id', id_comp', T_T]

theorem hfp_cid (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i) :
    hfpComp x (hfpId E₁) = cast (congrArg (fun k => HfpHom E₁ E₂ k) (Int.add_zero i).symm) x := by
  apply hfp_ext
  · rw [hcast_mu (by omega)]; exact B.comp_id _
  · rw [hcast_nu (by omega)]; exact C.comp_id _
  · rw [hcast_gamma (by omega)]
    simp (disch := omega) only [hfpComp, hfpId, add_eq, neg_eq, zero_eq, cast_T, cast_TD, comp_zero_right', T_zero,
      add_zero, zsign_zero_arg, map_id', comp_id', T_T]


theorem zsign_def (A : AbGrp) (n : Int) (a : A.Carrier) :
    zsign A n a = if n % 2 = 0 then a else -a := rfl

theorem hfp_assoc (E₁ E₂ E₃ E₄ : HfpObj G L) (k j i : Int)
    (z : HfpHom E₃ E₄ k) (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i) :
    hfpComp z (hfpComp y x) =
      cast (congrArg (fun m => HfpHom E₁ E₄ m) (Int.add_assoc k j i))
        (hfpComp (hfpComp z y) x) := by
  apply hfp_ext
  · rw [hcast_mu (by omega)]; exact B.comp_assoc _ _ _
  · rw [hcast_nu (by omega)]; exact C.comp_assoc _ _ _
  · rw [hcast_gamma (by omega)]
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;>
    rcases Int.emod_two_eq_zero_or_one j with hj | hj <;>
    · rcases (show (k + j) % 2 = 0 ∨ (k + j) % 2 = 1 by omega) with hkj | hkj <;>
      first
      | omega
      | simp (disch := omega) only [hfpComp, add_eq, neg_eq, cast_T, cast_TD, comp_add_left',
          comp_add_right', comp_neg_left, comp_neg_right, comp_T_left, comp_T_right, T_T, T_add,
          T_neg, map_comp', assoc', zsign_def, hk, hj, hkj, if_true, if_false, one_ne_zero,
          neg_neg, map_neg, map_add']
        abel


theorem hfp_leib (E₁ E₂ E₃ : HfpObj G L) (j i : Int)
    (y : HfpHom E₂ E₃ j) (x : HfpHom E₁ E₂ i) :
        hfpDiff (j + i) (hfpComp y x) =
          hfpAdd
            (cast (congrArg (fun m => HfpHom E₁ E₃ m)
                (by rw [Int.add_assoc, Int.add_comm 1 i, ← Int.add_assoc]))
              (hfpComp (hfpDiff j y) x))
            (let term := cast (congrArg (fun m => HfpHom E₁ E₃ m) (Int.add_assoc j i 1).symm)
                           (hfpComp y (hfpDiff i x))
             if j % 2 = 0 then term else hfpNeg term) := by
  rcases Int.emod_two_eq_zero_or_one j with hj | hj
  · have h1 : (j - 1) % 2 = 1 := by omega
    have h2 : (j + 1) % 2 = 1 := by omega
    simp only [hj, if_true]
    apply hfp_ext
    · simp (disch := omega) only [hfpAdd, hfpComp, hfpDiff, hcast_mu, add_eq, neg_eq, cast_T,
        cast_TD, leibniz', zsign_def, hj, h1, h2, if_true, if_false, one_ne_zero]
    · simp (disch := omega) only [hfpAdd, hfpComp, hfpDiff, hcast_nu, add_eq, neg_eq, cast_T,
        cast_TD, leibniz', zsign_def, hj, h1, h2, if_true, if_false, one_ne_zero]
    · simp (disch := omega) only [hfpAdd, hfpComp, hfpDiff, hfpPhi, hcast_gamma, add_eq, neg_eq,
        cast_T, cast_TD, leibniz', zsign_def, hj, h1, h2, if_true, if_false, one_ne_zero,
        comp_add_left', comp_add_right', comp_neg_left, comp_neg_right, comp_T_left,
        comp_T_right, T_T, T_add, T_neg, map_comp', assoc', neg_neg, map_neg, map_add',
        diff_add', diff_neg, diff_T, diff_map]
      abel
  · have h1 : (j - 1) % 2 = 0 := by omega
    have h2 : (j + 1) % 2 = 0 := by omega
    simp only [hj, one_ne_zero, if_false]
    apply hfp_ext
    · simp (disch := omega) only [hfpAdd, hfpNeg, hfpComp, hfpDiff, hcast_mu, add_eq, neg_eq, cast_T,
        cast_TD, leibniz', zsign_def, hj, h1, h2, if_true, if_false, one_ne_zero]
    · simp (disch := omega) only [hfpAdd, hfpNeg, hfpComp, hfpDiff, hcast_nu, add_eq, neg_eq, cast_T,
        cast_TD, leibniz', zsign_def, hj, h1, h2, if_true, if_false, one_ne_zero]
    · simp (disch := omega) only [hfpAdd, hfpNeg, hfpComp, hfpDiff, hfpPhi, hcast_gamma, add_eq,
        neg_eq, cast_T, cast_TD, leibniz', zsign_def, hj, h1, h2, if_true, if_false, one_ne_zero,
        comp_add_left', comp_add_right', comp_neg_left, comp_neg_right, comp_T_left,
        comp_T_right, T_T, T_add, T_neg, map_comp', assoc', neg_neg, map_neg, map_add',
        diff_add', diff_neg, diff_T, diff_map]
      abel


theorem hfp_cocycle (E₁ E₂ : HfpObj G L) (i : Int) (x : HfpHom E₁ E₂ i) :
        hfpDiff i x = hfpZero E₁ E₂ (i + 1) ↔
        B.diff i x.mu = (B.Hom E₁.objB E₂.objB (i + 1)).zero ∧
        C.diff i x.nu = (C.Hom E₁.objC E₂.objC (i + 1)).zero ∧
        cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
            (Int.add_sub_cancel i 1).symm) (hfpPhi E₁ E₂ i x.mu x.nu) =
        cast (congrArg (fun m => (D.Hom (G.obj E₁.objB) (L.obj E₂.objC) m).Carrier)
            (by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc,
                    Int.add_comm (-1) 1, ← Int.add_assoc]))
          (D.diff (i - 1) x.gamma) := by
  constructor
  · intro h
    have hm := congrArg HfpHom.mu h
    have hn := congrArg HfpHom.nu h
    have hg := congrArg HfpHom.gamma h
    refine ⟨hm, hn, ?_⟩
    simp (disch := omega) only [hfpDiff, hfpZero, add_eq, neg_eq, zero_eq, cast_T, cast_TD]
      at hg ⊢
    rw [neg_add_eq_zero] at hg
    exact hg.symm
  · rintro ⟨hm, hn, hg⟩
    apply hfp_ext
    · exact hm
    · exact hn
    · simp (disch := omega) only [hfpDiff, hfpZero, add_eq, neg_eq, zero_eq, cast_T, cast_TD]
        at hg ⊢
      rw [neg_add_eq_zero]
      exact hg.symm

end hfp

theorem sa_val {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    ((p.succAbove x : Fin (n + 1)) : ℕ) = if (x : ℕ) < p then (x : ℕ) else x + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

theorem sa_comm {n : ℕ} (a : Fin (n + 3)) (b : Fin (n + 2)) (h : (a : ℕ) ≤ b) (x : Fin (n + 1)) :
    a.succAbove (b.succAbove x) =
      (⟨(b : ℕ) + 1, by omega⟩ : Fin (n + 3)).succAbove
        ((⟨(a : ℕ), by omega⟩ : Fin (n + 2)).succAbove x) := by
  apply Fin.ext
  rw [sa_val, sa_val, sa_val, sa_val]
  simp only [Fin.val_mk]
  have := x.2
  split_ifs <;> omega

theorem dsq {M : Type} [AddCommGroup M] (n : ℕ) (F : (Fin (n + 1) → Bool) → M)
    (σ : Fin (n + 3) → Bool) :
    ∑ k : Fin (n + 3), ((-1 : ℤ) ^ (k : ℕ)) • ∑ l : Fin (n + 2), ((-1 : ℤ) ^ (l : ℕ)) •
      F (fun x => σ (k.succAbove (l.succAbove x))) = 0 := by
  simp only [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution
    (fun kl => if h : kl.1.val ≤ kl.2.val then
        ((⟨kl.2.val + 1, by have := kl.2.2; omega⟩ : Fin (n + 3)),
          (⟨kl.1.val, by have := kl.2.2; omega⟩ : Fin (n + 2)))
      else ((⟨kl.2.val, by have := kl.2.2; omega⟩ : Fin (n + 3)),
          (⟨kl.1.val - 1, by have := kl.1.2; omega⟩ : Fin (n + 2)))) ?_ ?_ (by simp) ?_
  · rintro ⟨k, l⟩
    dsimp only
    split_ifs with h
    · have e : (fun x => σ (k.succAbove (l.succAbove x))) =
          (fun x => σ ((⟨(l : ℕ) + 1, by omega⟩ : Fin (n + 3)).succAbove
            ((⟨(k : ℕ), by omega⟩ : Fin (n + 2)).succAbove x))) :=
        funext fun x => by rw [sa_comm k l h x]
      rw [e]
      simp only [Fin.val_mk]
      rw [show (l : ℕ) + 1 + k = (k + l) + 1 by omega, pow_succ]
      simp
    · have hk : 1 ≤ (k : ℕ) := by omega
      have e := sa_comm (⟨(l : ℕ), by omega⟩ : Fin (n + 3))
        (⟨(k : ℕ) - 1, by have := k.2; omega⟩ : Fin (n + 2)) (by simp; omega)
      have e2 : (fun x => σ ((⟨(l : ℕ), by omega⟩ : Fin (n + 3)).succAbove
            ((⟨(k : ℕ) - 1, by have := k.2; omega⟩ : Fin (n + 2)).succAbove x))) =
          (fun x => σ (k.succAbove (l.succAbove x))) := by
        funext x
        rw [e x]
        congr 3
        simp; omega
      rw [e2]
      simp only [Fin.val_mk]
      rw [show (k : ℕ) + l = (l + (k - 1)) + 1 by omega, pow_succ]
      simp
  · rintro ⟨k, l⟩ _
    dsimp only
    split_ifs with h <;> intro e <;> simp [Prod.ext_iff, Fin.ext_iff] at e <;> omega
  · rintro ⟨k, l⟩
    by_cases h : (k : ℕ) ≤ l
    · have h2 : ¬ ((l : ℕ) + 1 ≤ k) := by omega
      simp [h, h2, Prod.ext_iff, Fin.ext_iff]
    · have h2 : (l : ℕ) ≤ k - 1 := by omega
      simp [h, h2, Prod.ext_iff, Fin.ext_iff]
      omega


section cech
variable {B C D : AbGrp}

theorem altSum_eq (A : AbGrp) (n : ℕ) (f : Fin n → A.Carrier) :
    altSum A n f = ∑ k : Fin n, ((-1 : ℤ) ^ (k : ℕ)) • f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [altSum, add_eq, neg_eq, ih, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
      pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib]
    rfl

theorem altSum_const (A : AbGrp) (n : ℕ) (a : A.Carrier) :
    altSum A n (fun _ => a) = if n % 2 = 0 then 0 else a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [altSum, add_eq, neg_eq, ih]
    split_ifs with h1 h2 h2 <;> first | omega | simp

theorem face_eq {p : ℕ} (k : Fin (p + 2)) (σ : Fin (p + 2) → Bool) :
    face k σ = fun x => σ (k.succAbove x) := by
  funext i
  unfold face
  congr 1

theorem allFalse_iff (n : ℕ) (τ : Fin n → Bool) : allFalse n τ = true ↔ ∀ i, τ i = false := by
  induction n with
  | zero => simp [allFalse]
  | succ n ih =>
    simp only [allFalse, Bool.and_eq_true, Bool.not_eq_true', ih, Fin.forall_fin_succ]
    rfl

theorem allTrue_iff (n : ℕ) (τ : Fin n → Bool) : allTrue n τ = true ↔ ∀ i, τ i = true := by
  induction n with
  | zero => simp [allTrue]
  | succ n ih =>
    simp only [allTrue, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    rfl

def toAH {A A' : AbGrp} (G : AbHom A A') : A.Carrier →+ A'.Carrier :=
  ⟨⟨G.toFun, G.map_zero⟩, G.map_add⟩

theorem toAH_apply {A A' : AbGrp} (G : AbHom A A') (a : A.Carrier) : toAH G a = G.toFun a := rfl

theorem cc_ext {p : ℕ} (x y : CechCochain B C D p) (h1 : x.valU = y.valU) (h2 : x.valV = y.valV)
    (h3 : x.valMix = y.valMix) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; rfl

theorem evalInD_diff (G : AbHom B D) (L : AbHom C D) (p : ℕ) (x : CechCochain B C D p)
    (τ : Fin (p + 2) → Bool) :
    evalInD G L (cechDiff G L p x) τ =
      ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • evalInD G L x (fun i => τ (k.succAbove i)) := by
  by_cases hF : allFalse (p + 2) τ = true
  · have hf : ∀ k : Fin (p + 2), allFalse (p + 1) (fun i => τ (k.succAbove i)) = true :=
      fun k => (allFalse_iff _ _).2 (fun i => (allFalse_iff _ _).1 hF _)
    simp only [evalInD, hF, hf, if_true]
    rw [show (cechDiff G L p x).valU = altSum B (p + 2) (fun _ => x.valU) from rfl]
    rw [← toAH_apply, altSum_eq, map_sum]
    simp only [map_zsmul, toAH_apply]
  by_cases hT : allTrue (p + 2) τ = true
  · have hf : ∀ k : Fin (p + 2), allFalse (p + 1) (fun i => τ (k.succAbove i)) = false := by
      intro k
      rcases (allTrue_iff _ _).1 hT with h
      cases hk : allFalse (p + 1) (fun i => τ (k.succAbove i))
      · rfl
      · have := (allFalse_iff _ _).1 hk 0
        simp [h] at this
    have ht : ∀ k : Fin (p + 2), allTrue (p + 1) (fun i => τ (k.succAbove i)) = true :=
      fun k => (allTrue_iff _ _).2 (fun i => (allTrue_iff _ _).1 hT _)
    simp only [evalInD, hF, hT, hf, ht, if_true, if_false, Bool.false_eq_true]
    rw [show (cechDiff G L p x).valV = altSum C (p + 2) (fun _ => x.valV) from rfl]
    rw [← toAH_apply, altSum_eq, map_sum]
    simp only [map_zsmul, toAH_apply]
  · have hF' : allFalse (p + 2) τ = false := by simpa using hF
    have hT' : allTrue (p + 2) τ = false := by simpa using hT
    simp only [evalInD, hF', hT', Bool.false_eq_true, if_false]
    rw [show (cechDiff G L p x).valMix τ = (if allFalse (p + 2) τ || allTrue (p + 2) τ then D.zero
      else altSum D (p + 2) (fun k => evalInD G L x (face k τ))) from rfl, hF', hT']
    simp only [Bool.or_false, Bool.false_eq_true, if_false, altSum_eq, face_eq]
    rfl

theorem cech_dd (G : AbHom B D) (L : AbHom C D) (p : ℕ) (x : CechCochain B C D p) :
    cechDiff G L (p + 1) (cechDiff G L p x) = cechZero B C D (p + 2) := by
  apply cc_ext
  · show altSum B (p + 1 + 2) (fun _ => altSum B (p + 2) (fun _ => x.valU)) = B.zero
    rw [altSum_const, altSum_const]
    split_ifs <;> first | omega | rfl
  · show altSum C (p + 1 + 2) (fun _ => altSum C (p + 2) (fun _ => x.valV)) = C.zero
    rw [altSum_const, altSum_const]
    split_ifs <;> first | omega | rfl
  · funext σ
    show (if allFalse (p + 1 + 2) σ || allTrue (p + 1 + 2) σ then D.zero
      else altSum D (p + 1 + 2) (fun k => evalInD G L (cechDiff G L p x) (face k σ))) = D.zero
    split_ifs
    · rfl
    · rw [altSum_eq]
      simp only [face_eq, evalInD_diff]
      exact dsq p (evalInD G L x) σ


theorem diff_mix (G : AbHom B D) (L : AbHom C D) (p : ℕ) (x : CechCochain B C D p)
    (σ : Fin (p + 2) → Bool) (h1 : allFalse (p + 2) σ = false) (h2 : allTrue (p + 2) σ = false) :
    (cechDiff G L p x).valMix σ =
      ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • evalInD G L x (fun i => σ (k.succAbove i)) := by
  rw [show (cechDiff G L p x).valMix σ = (if allFalse (p + 2) σ || allTrue (p + 2) σ then D.zero
      else altSum D (p + 2) (fun k => evalInD G L x (face k σ))) from rfl, h1, h2]
  simp only [Bool.or_false, Bool.false_eq_true, if_false, altSum_eq, face_eq]

theorem diff_mix_pure (G : AbHom B D) (L : AbHom C D) (p : ℕ) (x : CechCochain B C D p)
    (σ : Fin (p + 2) → Bool) (h : allFalse (p + 2) σ = true ∨ allTrue (p + 2) σ = true) :
    (cechDiff G L p x).valMix σ = 0 := by
  rw [show (cechDiff G L p x).valMix σ = (if allFalse (p + 2) σ || allTrue (p + 2) σ then D.zero
      else altSum D (p + 2) (fun k => evalInD G L x (face k σ))) from rfl]
  rcases h with h | h <;> simp [h] <;> rfl

theorem eval0 (G : AbHom B D) (L : AbHom C D) (x : CechCochain B C D 0) (τ : Fin 1 → Bool) :
    evalInD G L x τ = if τ 0 = true then L.toFun x.valV else G.toFun x.valU := by
  unfold evalInD
  cases h : τ 0 <;> simp [allFalse, allTrue, h]

theorem eval1 (G : AbHom B D) (L : AbHom C D) (x : CechCochain B C D 1) (a b : Bool) :
    evalInD G L x ![a, b] = if a = false ∧ b = false then G.toFun x.valU
      else if a = true ∧ b = true then L.toFun x.valV else x.valMix ![a, b] := by
  unfold evalInD
  cases a <;> cases b <;> simp [allFalse, allTrue]

theorem mix0 (G : AbHom B D) (L : AbHom C D) (x : CechCochain B C D 0) (a b : Bool) :
    (cechDiff G L 0 x).valMix ![a, b] = if a = b then 0 else
      (if b = true then L.toFun x.valV else G.toFun x.valU) -
      (if a = true then L.toFun x.valV else G.toFun x.valU) := by
  cases a <;> cases b
  · rw [diff_mix_pure _ _ _ _ _ (Or.inl rfl)]; simp
  · rw [diff_mix _ _ _ _ _ rfl rfl]; simp [Fin.sum_univ_two, eval0, sub_eq_add_neg]
  · rw [diff_mix _ _ _ _ _ rfl rfl]; simp [Fin.sum_univ_two, eval0, sub_eq_add_neg]
  · rw [diff_mix_pure _ _ _ _ _ (Or.inr rfl)]; simp

theorem mix1 (G : AbHom B D) (L : AbHom C D) (x : CechCochain B C D 1) (a b c : Bool)
    (h : ¬ (a = b ∧ b = c)) :
    (cechDiff G L 1 x).valMix ![a, b, c] =
      evalInD G L x ![b, c] - evalInD G L x ![a, c] + evalInD G L x ![a, b] := by
  rw [diff_mix _ _ _ _ _ (by cases a <;> cases b <;> cases c <;> simp_all [allFalse])
    (by cases a <;> cases b <;> cases c <;> simp_all [allTrue])]
  simp [Fin.sum_univ_three, sub_eq_add_neg]
  have e1 : (fun i => ![a, b, c] (Fin.succAbove 1 i)) = ![a, c] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i => ![a, b, c] (Fin.succAbove 2 i)) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2]


theorem fin2_eta (σ : Fin 2 → Bool) : ∃ a b, σ = ![a, b] :=
  ⟨σ 0, σ 1, by funext i; fin_cases i <;> rfl⟩

theorem fin3_eta (σ : Fin 3 → Bool) : ∃ a b c, σ = ![a, b, c] :=
  ⟨σ 0, σ 1, σ 2, by funext i; fin_cases i <;> rfl⟩

theorem const2 (a : Bool) : (fun _ => a : Fin 2 → Bool) = ![a, a] := by
  funext i; fin_cases i <;> rfl

theorem vu_eq : simplexVU = ![true, false] := by
  funext i; fin_cases i <;> rfl

theorem incl1_mix (d : D.Carrier) (a b : Bool) :
    (altIncl1 (B := B) (C := C) d).valMix ![a, b] =
      if a = true ∧ b = false then d else if a = false ∧ b = true then -d else 0 := by
  cases a <;> cases b <;> rfl

theorem hom_zero {A A' : AbGrp} (G : AbHom A A') : G.toFun 0 = 0 := G.map_zero

theorem b1 (G : AbHom B D) (L : AbHom C D) (x : CechCochain B C D 0) :
    descentProj1 (cechDiff G L 0 x) = twoTermDiff G L (descentProj0 x) := by
  simp only [descentProj1, vu_eq, mix0, twoTermDiff, descentProj0, add_eq, neg_eq]
  simp [sub_eq_add_neg]

theorem b2 (G : AbHom B D) (L : AbHom C D) (bc : B.Carrier × C.Carrier) :
    cechDiff G L 0 (altIncl0 (D := D) bc) = altIncl1 (twoTermDiff G L bc) := by
  apply cc_ext
  · show altSum B 2 (fun _ => bc.1) = B.zero
    rw [altSum_const]; rfl
  · show altSum C 2 (fun _ => bc.2) = C.zero
    rw [altSum_const]; rfl
  · funext σ
    obtain ⟨a, b, rfl⟩ := fin2_eta σ
    rw [mix0, incl1_mix]
    cases a <;> cases b <;> simp [twoTermDiff, add_eq, neg_eq, altIncl0, sub_eq_add_neg]

theorem b3 (G : AbHom B D) (L : AbHom C D) (d : D.Carrier) :
    descentProj1 (altIncl1 (B := B) (C := C) d) = d ∧
      cechDiff G L 1 (altIncl1 (B := B) (C := C) d) = cechZero B C D 2 := by
  refine ⟨by simp only [descentProj1, vu_eq, incl1_mix]; simp, ?_⟩
  apply cc_ext
  · show altSum B 3 (fun _ => B.zero) = B.zero
    rw [altSum_const]; rfl
  · show altSum C 3 (fun _ => C.zero) = C.zero
    rw [altSum_const]; rfl
  · funext σ
    obtain ⟨a, b, c, rfl⟩ := fin3_eta σ
    by_cases h : a = b ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h
      rw [diff_mix_pure]
      · rfl
      · cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rw [mix1 _ _ _ _ _ _ h, eval1, eval1, eval1]
      have u : (altIncl1 (B := B) (C := C) d).valU = 0 := rfl
      have v : (altIncl1 (B := B) (C := C) d).valV = 0 := rfl
      have z : (cechZero B C D 2).valMix ![a, b, c] = 0 := rfl
      rw [z]
      cases a <;> cases b <;> cases c <;> simp_all [incl1_mix, hom_zero]

theorem c1 (G : AbHom B D) (L : AbHom C D) (x : CechCochain B C D 0) :
    cechDiff G L 0 x = cechZero B C D 1 ↔ twoTermDiff G L (descentProj0 x) = D.zero := by
  constructor
  · intro h
    rw [← b1, h]
    rfl
  · intro h
    have h' : G.toFun x.valU = L.toFun x.valV := by
      simp only [twoTermDiff, descentProj0, add_eq, neg_eq, zero_eq] at h
      exact add_neg_eq_zero.mp h
    apply cc_ext
    · show altSum B 2 (fun _ => x.valU) = B.zero
      rw [altSum_const]; rfl
    · show altSum C 2 (fun _ => x.valV) = C.zero
      rw [altSum_const]; rfl
    · funext σ
      obtain ⟨a, b, rfl⟩ := fin2_eta σ
      rw [mix0]
      cases a <;> cases b <;> simp [h'] <;> rfl

theorem d1 (G : AbHom B D) (L : AbHom C D) (x : CechCochain B C D 1)
    (hx : cechDiff G L 1 x = cechZero B C D 2) : x = altIncl1 (descentProj1 x) := by
  have hU : x.valU = 0 := by
    have := congrArg CechCochain.valU hx
    change altSum B 3 (fun _ => x.valU) = B.zero at this
    rw [altSum_const] at this
    exact this
  have hV : x.valV = 0 := by
    have := congrArg CechCochain.valV hx
    change altSum C 3 (fun _ => x.valV) = C.zero at this
    rw [altSum_const] at this
    exact this
  have hm : ∀ σ, (cechDiff G L 1 x).valMix σ = 0 := fun σ =>
    congrFun (congrArg CechCochain.valMix hx) σ
  have pF : x.valMix ![false, false] = 0 := by rw [← const2]; exact x.mix_pureU
  have pT : x.valMix ![true, true] = 0 := by rw [← const2]; exact x.mix_pureV
  have key : x.valMix ![false, true] = -x.valMix ![true, false] := by
    have := hm ![true, false, true]
    rw [mix1 _ _ _ _ _ _ (by simp), eval1, eval1, eval1] at this
    simp [hV, hom_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  apply cc_ext
  · exact hU
  · exact hV
  · funext σ
    obtain ⟨a, b, rfl⟩ := fin2_eta σ
    rw [incl1_mix]
    simp only [descentProj1, vu_eq]
    cases a <;> cases b <;> simp [pF, pT, key]

theorem d2 (G : AbHom B D) (L : AbHom C D) (x : CechCochain B C D 1)
    (hx : cechDiff G L 1 x = cechZero B C D 2) :
    ((∃ bc : B.Carrier × C.Carrier, twoTermDiff G L bc = descentProj1 x) ↔
         (∃ y : CechCochain B C D 0, cechDiff G L 0 y = x)) := by
  constructor
  · rintro ⟨bc, hbc⟩
    refine ⟨altIncl0 bc, ?_⟩
    rw [b2, hbc]
    exact (d1 G L x hx).symm
  · rintro ⟨y, hy⟩
    exact ⟨(y.valU, y.valV), by rw [← hy]; exact (b1 G L y).symm⟩


theorem allF_cons (n : ℕ) (a : Bool) (σ : Fin n → Bool) :
    allFalse (n + 1) (Fin.cons a σ : Fin (n + 1) → Bool) = (!a && allFalse n σ) := rfl

theorem allT_cons (n : ℕ) (a : Bool) (σ : Fin n → Bool) :
    allTrue (n + 1) (Fin.cons a σ : Fin (n + 1) → Bool) = (a && allTrue n σ) := rfl

theorem allF_const (n : ℕ) : allFalse n (fun _ => false) = true :=
  (allFalse_iff _ _).2 (fun _ => rfl)

theorem allT_const (n : ℕ) : allTrue n (fun _ => true) = true :=
  (allTrue_iff _ _).2 (fun _ => rfl)

theorem eval_mix (G : AbHom B D) (L : AbHom C D) {p : ℕ} (x : CechCochain B C D p)
    (τ : Fin (p + 1) → Bool) (h1 : allFalse (p + 1) τ = false) (h2 : allTrue (p + 1) τ = false) :
    evalInD G L x τ = x.valMix τ := by
  simp [evalInD, h1, h2]

theorem eval_pF (G : AbHom B D) (L : AbHom C D) {p : ℕ} (x : CechCochain B C D p)
    (τ : Fin (p + 1) → Bool) (h : allFalse (p + 1) τ = true) :
    evalInD G L x τ = G.toFun x.valU := by
  simp [evalInD, h]

theorem eval_pT (G : AbHom B D) (L : AbHom C D) {p : ℕ} (x : CechCochain B C D p)
    (τ : Fin (p + 1) → Bool) (h : allTrue (p + 1) τ = true) :
    evalInD G L x τ = L.toFun x.valV := by
  have h0 : τ 0 = true := (allTrue_iff _ _).1 h 0
  have h1 : allFalse (p + 1) τ = false := by
    cases hf : allFalse (p + 1) τ
    · rfl
    · have := (allFalse_iff _ _).1 hf 0
      rw [h0] at this; exact absurd this (by decide)
  simp [evalInD, h, h1]

theorem cons_sa {n : ℕ} (a : Bool) (σ : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    (fun i => (Fin.cons a σ : Fin (n + 2) → Bool) ((j.succ).succAbove i)) =
      (Fin.cons a (fun i => σ (j.succAbove i)) : Fin (n + 1) → Bool) := by
  funext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem cons_0 {n : ℕ} (a : Bool) (σ : Fin (n + 1) → Bool) :
    (fun i => (Fin.cons a σ : Fin (n + 2) → Bool) ((0 : Fin (n + 2)).succAbove i)) = σ := by
  funext i; simp

theorem sum_const_alt {M : Type} [AddCommGroup M] (n : ℕ) (a : M) :
    ∑ k : Fin n, ((-1 : ℤ) ^ (k : ℕ)) • a = if n % 2 = 0 then 0 else a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, ih]
    split_ifs <;> first | omega | simp


theorem e_high (G : AbHom B D) (L : AbHom C D) (p : ℕ) (x : CechCochain B C D (p + 2))
    (hx : cechDiff G L (p + 2) x = cechZero B C D (p + 3)) :
    ∃ y : CechCochain B C D (p + 1), cechDiff G L (p + 1) y = x := by
  have hm : ∀ σ, (cechDiff G L (p + 2) x).valMix σ = 0 := fun σ =>
    congrFun (congrArg CechCochain.valMix hx) σ
  have hU : altSum B (p + 2 + 2) (fun _ => x.valU) = 0 := congrArg CechCochain.valU hx
  have hV : altSum C (p + 2 + 2) (fun _ => x.valV) = 0 := congrArg CechCochain.valV hx
  rw [altSum_const] at hU hV
  -- key cocycle relation at `false :: σ`
  have hcons : ∀ σ : Fin (p + 3) → Bool, allFalse (p + 3) σ = false →
      evalInD G L x σ = ∑ j : Fin (p + 3), ((-1 : ℤ) ^ (j : ℕ)) •
        evalInD G L x (Fin.cons false (fun i => σ (j.succAbove i)) : Fin (p + 3) → Bool) := by
    intro σ hF
    have h := hm (Fin.cons false σ : Fin (p + 4) → Bool)
    rw [diff_mix _ _ _ _ _ (by rw [allF_cons, hF]; rfl)
      (by rw [allT_cons]; rfl), Fin.sum_univ_succ] at h
    simp only [cons_0, cons_sa, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, Finset.sum_neg_distrib] at h
    exact add_neg_eq_zero.mp h
  set c := evalInD G L x (Fin.cons false (fun _ => true) : Fin (p + 3) → Bool) with hc
  have hc_even : p % 2 = 0 → c = L.toFun x.valV := by
    intro hp
    have hF1 : allFalse (p + 3) (fun _ => true) = false := by
      cases h : allFalse (p + 3) (fun (_ : Fin (p + 3)) => true)
      · rfl
      · exact absurd ((allFalse_iff _ _).1 h 0) (by decide)
    have h := hcons (fun _ => true) hF1
    rw [eval_pT _ _ _ _ (allT_const _)] at h
    rw [← hc, sum_const_alt] at h
    rw [if_neg (by omega)] at h
    exact h.symm
  let Z : (Fin (p + 1) → Bool) → D.Carrier := fun ρ =>
    if allTrue (p + 1) ρ = true then c - L.toFun x.valV else 0
  let W : (Fin (p + 2) → Bool) → D.Carrier := fun τ =>
    ∑ k : Fin (p + 2), ((-1 : ℤ) ^ (k : ℕ)) • Z (fun i => τ (k.succAbove i))
  let Y : (Fin (p + 2) → Bool) → D.Carrier := fun τ =>
    evalInD G L x (Fin.cons false τ : Fin (p + 3) → Bool) - W τ
  let y : CechCochain B C D (p + 1) :=
    { valU := x.valU
      valV := x.valV
      valMix := fun τ => if allFalse (p + 2) τ || allTrue (p + 2) τ then D.zero else Y τ
      mix_pureU := by simp [allF_const]
      mix_pureV := by simp [allT_const] }
  have hA : ∀ τ, evalInD G L y τ = Y τ := by
    intro τ
    by_cases hF : allFalse (p + 2) τ = true
    · rw [eval_pF _ _ _ _ hF]
      have hτ : τ = fun _ => false := funext ((allFalse_iff _ _).1 hF)
      subst hτ
      have hW : W (fun _ => false) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have : allTrue (p + 1) (fun _ => false) = false := by
          cases h : allTrue (p + 1) (fun (_ : Fin (p + 1)) => false)
          · rfl
          · exact absurd ((allTrue_iff _ _).1 h 0) (by decide)
        simp [Z, this]
      simp only [Y, hW, sub_zero]
      rw [eval_pF _ _ _ _ (by rw [allF_cons]; simp [allF_const])]
    by_cases hT : allTrue (p + 2) τ = true
    · rw [eval_pT _ _ _ _ hT]
      have hτ : τ = fun _ => true := funext ((allTrue_iff _ _).1 hT)
      subst hτ
      have hW : W (fun _ => true) = if p % 2 = 0 then 0 else c - L.toFun x.valV := by
        simp only [W, Z, allT_const, if_true]
        rw [sum_const_alt]
        split_ifs <;> first | omega | rfl
      simp only [Y, hW]
      rw [← hc]
      split_ifs with hp
      · rw [hc_even hp, sub_zero]
      · abel
    · have hF' : allFalse (p + 2) τ = false := by simpa using hF
      have hT' : allTrue (p + 2) τ = false := by simpa using hT
      rw [eval_mix _ _ _ _ hF' hT']
      simp [y, hF', hT']
  refine ⟨y, ?_⟩
  apply cc_ext
  · show altSum B (p + 1 + 2) (fun _ => x.valU) = x.valU
    rw [altSum_const]
    split_ifs with h
    · rw [if_neg (by omega)] at hU; exact hU.symm
    · rfl
  · show altSum C (p + 1 + 2) (fun _ => x.valV) = x.valV
    rw [altSum_const]
    split_ifs with h
    · rw [if_neg (by omega)] at hV; exact hV.symm
    · rfl
  · funext σ
    by_cases hp : allFalse (p + 3) σ = true ∨ allTrue (p + 3) σ = true
    · rw [diff_mix_pure _ _ _ _ _ hp]
      rcases hp with hp | hp
      · have hσ : σ = fun _ => false := funext ((allFalse_iff _ _).1 hp)
        subst hσ; exact x.mix_pureU.symm
      · have hσ : σ = fun _ => true := funext ((allTrue_iff _ _).1 hp)
        subst hσ; exact x.mix_pureV.symm
    · push Not at hp
      have hF' : allFalse (p + 3) σ = false := by simpa using hp.1
      have hT' : allTrue (p + 3) σ = false := by simpa using hp.2
      rw [diff_mix _ _ _ _ _ hF' hT']
      simp only [hA, Y, W, smul_sub, Finset.sum_sub_distrib]
      rw [dsq p Z σ, sub_zero, ← hcons σ hF', eval_mix _ _ _ _ hF' hT']

end cech


theorem cech (B C D : AbGrp) (G : AbHom B D) (L : AbHom C D) :
      (∀ (p : Nat) (x : CechCochain B C D p),
        cechDiff G L (p + 1) (cechDiff G L p x) = cechZero B C D (p + 2)) ∧
      (∀ (x : CechCochain B C D 0),
        descentProj1 (cechDiff G L 0 x) = twoTermDiff G L (descentProj0 x)) ∧
      (∀ (bc : B.Carrier × C.Carrier),
        descentProj0 (altIncl0 (D := D) bc) = bc ∧
        cechDiff G L 0 (altIncl0 (D := D) bc) = altIncl1 (twoTermDiff G L bc)) ∧
      (∀ (d : D.Carrier),
        descentProj1 (altIncl1 (B := B) (C := C) d) = d ∧
        cechDiff G L 1 (altIncl1 (B := B) (C := C) d) = cechZero B C D 2) ∧
      (∀ (x : CechCochain B C D 0),
        cechDiff G L 0 x = cechZero B C D 1 ↔ twoTermDiff G L (descentProj0 x) = D.zero) ∧
      (∀ (x : CechCochain B C D 1),
        cechDiff G L 1 x = cechZero B C D 2 →
        x = altIncl1 (descentProj1 x) ∧
        ((∃ bc : B.Carrier × C.Carrier, twoTermDiff G L bc = descentProj1 x) ↔
         (∃ y : CechCochain B C D 0, cechDiff G L 0 y = x))) ∧
      (∀ (p : Nat) (x : CechCochain B C D (p + 2)),
        cechDiff G L (p + 2) x = cechZero B C D (p + 3) →
        ∃ y : CechCochain B C D (p + 1), cechDiff G L (p + 1) y = x) := by
  exact ⟨cech_dd G L, b1 G L, fun bc => ⟨rfl, b2 G L bc⟩, b3 G L, c1 G L,
    fun x hx => ⟨d1 G L x hx, d2 G L x hx⟩, e_high G L⟩

end OMA.X512149

theorem OMA.solution : type_of% @OMA.S_mo_512149.main :=
  ⟨fun _ _ _ _ _ => ⟨OMA.X512149.hfp_dd, OMA.X512149.hfp_did, OMA.X512149.hfp_idc,
      OMA.X512149.hfp_cid, OMA.X512149.hfp_assoc, OMA.X512149.hfp_leib⟩,
    fun _ _ _ _ _ E₁ E₂ i => ⟨OMA.X512149.phi_diff E₁ E₂ i, OMA.X512149.hfp_cocycle E₁ E₂ i⟩,
    OMA.X512149.cech⟩
