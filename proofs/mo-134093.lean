import OMAStatements.S_mo_134093

namespace OMA.P_mo_134093

open OMA.S_mo_134093

/-! ### Part 1: Prefix Agreement, Binary Codes, and Tree Automorphisms -/

private def agree (a b : Nat → Bool) (d : Nat) : Prop :=
  ∀ t, t < d → a t = b t

private theorem agree_refl (a : Nat → Bool) (d : Nat) : agree a a d :=
  fun _ _ => rfl

private theorem agree_symm {a b : Nat → Bool} {d : Nat} (h : agree a b d) : agree b a d :=
  fun t ht => (h t ht).symm

private theorem agree_trans {a b c : Nat → Bool} {d : Nat}
    (h1 : agree a b d) (h2 : agree b c d) : agree a c d :=
  fun t ht => (h1 t ht).trans (h2 t ht)

private def rpref (a : Nat → Bool) : Nat → List Bool
  | 0 => []
  | d + 1 => a d :: rpref a d

private theorem rpref_length (a : Nat → Bool) : ∀ d, (rpref a d).length = d
  | 0 => rfl
  | d + 1 => by simp [rpref, rpref_length a d]

private theorem rpref_eq_iff_agree (a b : Nat → Bool) :
    ∀ d, rpref a d = rpref b d ↔ agree a b d
  | 0 => ⟨fun _ _ ht => absurd ht (Nat.not_lt_zero _), fun _ => rfl⟩
  | d + 1 => by
    constructor
    · intro h t ht
      simp only [rpref, List.cons.injEq] at h
      by_cases htd : t < d
      · exact (rpref_eq_iff_agree a b d).mp h.2 t htd
      · have hteq : t = d := by omega
        subst hteq
        exact h.1
    · intro h
      simp only [rpref, List.cons.injEq]
      exact ⟨h d (Nat.lt_succ_self d),
        (rpref_eq_iff_agree a b d).mpr (fun t ht => h t (Nat.lt_succ_of_lt ht))⟩

private def act (σ : List Bool → Bool) (a : Nat → Bool) (d : Nat) : Bool :=
  Bool.xor (σ (rpref a d)) (a d)

private theorem xor_inj_left (c x y : Bool) : Bool.xor c x = Bool.xor c y ↔ x = y := by
  cases c <;> cases x <;> cases y <;> decide

private theorem xor_cancel_left (x y : Bool) : Bool.xor (Bool.xor x y) x = y := by
  cases x <;> cases y <;> decide

private theorem agree_act_iff (σ : List Bool → Bool) (a b : Nat → Bool) :
    ∀ d, agree (act σ a) (act σ b) d ↔ agree a b d
  | 0 => ⟨fun _ _ ht => absurd ht (Nat.not_lt_zero _), fun _ _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | d + 1 => by
    constructor
    · intro h t ht
      have hd : agree a b d :=
        (agree_act_iff σ a b d).mp (fun s hs => h s (Nat.lt_succ_of_lt hs))
      by_cases htd : t < d
      · exact hd t htd
      · have hteq : t = d := by omega
        rw [hteq]
        have hact := h d (Nat.lt_succ_self d)
        unfold act at hact
        rw [(rpref_eq_iff_agree a b d).mpr hd] at hact
        exact (xor_inj_left _ _ _).mp hact
    · intro h t ht
      have hd : agree a b d := fun s hs => h s (Nat.lt_succ_of_lt hs)
      by_cases htd : t < d
      · exact (agree_act_iff σ a b d).mpr hd t htd
      · have hteq : t = d := by omega
        rw [hteq]
        unfold act
        rw [(rpref_eq_iff_agree a b d).mpr hd, h d (Nat.lt_succ_self d)]

private def findMatch : ∀ {n : Nat}, (Fin n → (Nat → Bool)) → List Bool → Option (Fin n)
  | 0, _, _ => none
  | n + 1, z, p =>
    if rpref (z ⟨0, Nat.zero_lt_succ n⟩) p.length = p then
      some ⟨0, Nat.zero_lt_succ n⟩
    else
      (findMatch (fun i : Fin n => z i.succ) p).map Fin.succ

private theorem findMatch_some {n : Nat} (z : Fin n → (Nat → Bool)) (p : List Bool)
    {k : Fin n} (h : findMatch z p = some k) : rpref (z k) p.length = p := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    unfold findMatch at h
    split at h
    · rename_i heq
      cases h
      exact heq
    · cases hfm : findMatch (fun i : Fin m => z i.succ) p with
      | none => rw [hfm] at h; cases h
      | some j =>
        rw [hfm] at h
        cases h
        exact ih (fun i => z i.succ) hfm

private theorem findMatch_isSome {n : Nat} (z : Fin n → (Nat → Bool)) (p : List Bool)
    (k : Fin n) (hk : rpref (z k) p.length = p) : ∃ j : Fin n, findMatch z p = some j := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    unfold findMatch
    split
    · exact ⟨⟨0, Nat.zero_lt_succ m⟩, rfl⟩
    · rename_i hne
      cases k using Fin.cases with
      | zero => exact absurd hk hne
      | succ k' =>
        rcases ih (fun i => z i.succ) k' hk with ⟨j, hj⟩
        exact ⟨j.succ, by rw [hj]; rfl⟩

private def alignAut {n : Nat} (y z : Fin n → (Nat → Bool)) (p : List Bool) : Bool :=
  match findMatch z p with
  | some k => Bool.xor (z k p.length) (y k p.length)
  | none => false

private theorem act_alignAut {n : Nat} (y z : Fin n → (Nat → Bool))
    (hiso : ∀ j k d, agree (y j) (y k) d ↔ agree (z j) (z k) d) (k : Fin n) :
    act (alignAut y z) (z k) = y k := by
  funext d
  unfold act alignAut
  have hlen : (rpref (z k) d).length = d := rpref_length (z k) d
  have hex : ∃ j : Fin n, findMatch z (rpref (z k) d) = some j :=
    findMatch_isSome z (rpref (z k) d) k (by rw [hlen])
  rcases hex with ⟨j, hj⟩
  rw [hj, hlen]
  have hpref : rpref (z j) d = rpref (z k) d := by
    have := findMatch_some z (rpref (z k) d) hj
    rwa [hlen] at this
  have hzd : agree (z j) (z k) d := (rpref_eq_iff_agree (z j) (z k) d).mp hpref
  have hyd : agree (y j) (y k) d := (hiso j k d).mpr hzd
  have hbit : z j d = z k d ↔ y j d = y k d := by
    constructor
    · intro hzeq
      have hz1 : agree (z j) (z k) (d + 1) := by
        intro t ht
        by_cases htd : t < d
        · exact hzd t htd
        · have : t = d := by omega
          subst this; exact hzeq
      exact ((hiso j k (d + 1)).mpr hz1) d (Nat.lt_succ_self d)
    · intro hyeq
      have hy1 : agree (y j) (y k) (d + 1) := by
        intro t ht
        by_cases htd : t < d
        · exact hyd t htd
        · have : t = d := by omega
          subst this; exact hyeq
      exact ((hiso j k (d + 1)).mp hy1) d (Nat.lt_succ_self d)
  have hxor : Bool.xor (z j d) (y j d) = Bool.xor (z k d) (y k d) := by
    cases hzj : z j d <;> cases hzk : z k d <;> cases hyj : y j d <;> cases hyk : y k d <;>
      simp [hzj, hzk, hyj, hyk] at hbit ⊢
  dsimp only
  rw [hxor]
  exact xor_cancel_left (z k d) (y k d)

/-! ### Part 2: Finitary Labeled Branch Category `branchSite I` -/

private structure BranchObj (I : Type) where
  n : Nat
  br : Fin n → (Nat → Bool)
  lbl : Fin n → I
  distinct : ∀ j k : Fin n, j ≠ k → ∃ d : Nat, br j d ≠ br k d

private structure BranchHom {I : Type} (X Y : BranchObj I) where
  fn : Fin X.n → Fin Y.n
  lbl_eq : ∀ k : Fin X.n, Y.lbl (fn k) = X.lbl k
  agree_iff : ∀ j k : Fin X.n, ∀ d : Nat,
    agree (Y.br (fn j)) (Y.br (fn k)) d ↔ agree (X.br j) (X.br k) d

private theorem branchHom_ext {I : Type} {X Y : BranchObj I} {f g : BranchHom X Y}
    (h : f.fn = g.fn) : f = g := by
  cases f; cases g; dsimp at h; subst h; rfl

private theorem branchHom_inj {I : Type} {X Y : BranchObj I} (f : BranchHom X Y)
    {j k : Fin X.n} (h : f.fn j = f.fn k) : j = k := by
  by_contra hne
  rcases X.distinct j k hne with ⟨d, hd⟩
  have hY : agree (Y.br (f.fn j)) (Y.br (f.fn k)) (d + 1) := by
    rw [h]; exact agree_refl _ _
  have hX : agree (X.br j) (X.br k) (d + 1) := (f.agree_iff j k (d + 1)).mp hY
  exact hd (hX d (Nat.lt_succ_self d))

private def branchId {I : Type} (X : BranchObj I) : BranchHom X X where
  fn := id
  lbl_eq := fun _ => rfl
  agree_iff := fun _ _ _ => Iff.rfl

private def branchComp {I : Type} {X Y Z : BranchObj I}
    (g : BranchHom Y Z) (f : BranchHom X Y) : BranchHom X Z where
  fn := fun k => g.fn (f.fn k)
  lbl_eq := fun k => (g.lbl_eq (f.fn k)).trans (f.lbl_eq k)
  agree_iff := fun j k d => (g.agree_iff (f.fn j) (f.fn k) d).trans (f.agree_iff j k d)

/-- The opposite category `B_I^op`, forming a connected atomic site. -/
private def branchSite (I : Type) : SmallCat where
  Ob := BranchObj I
  Hom := fun X Y => BranchHom Y X
  id := fun X => branchId X
  comp := fun g f => branchComp f g
  id_comp := fun _ => branchHom_ext rfl
  comp_id := fun _ => branchHom_ext rfl
  comp_assoc := fun _ _ _ => branchHom_ext rfl

private def emptyObj (I : Type) : BranchObj I where
  n := 0
  br := Fin.elim0
  lbl := Fin.elim0
  distinct := fun j => Fin.elim0 j

private def singleObj {I : Type} (i : I) : BranchObj I where
  n := 1
  br := fun _ _ => false
  lbl := fun _ => i
  distinct := fun j k hne => by
    exfalso
    apply hne
    apply Fin.ext
    have hj := j.isLt
    have hk := k.isLt
    omega

private theorem branchSite_two_objects {I : Type} (i : I) :
    ∃ x y : (branchSite I).Ob, x ≠ y := by
  refine ⟨emptyObj I, singleObj i, ?_⟩
  intro h
  have hn : (emptyObj I).n = (singleObj i).n := congrArg BranchObj.n h
  cases hn

private theorem exists_sep_bound_aux :
    ∀ (m : Nat) (br : Fin m → (Nat → Bool)),
      (∀ j k : Fin m, j ≠ k → ∃ d : Nat, br j d ≠ br k d) →
      ∃ D : Nat, ∀ j k : Fin m, j ≠ k → ∃ t : Nat, t < D ∧ br j t ≠ br k t
  | 0, _, _ => ⟨0, fun j => Fin.elim0 j⟩
  | m + 1, br, hdist => by
    have hsub : ∃ D0 : Nat, ∀ j k : Fin m, j ≠ k → ∃ t, t < D0 ∧ br j.succ t ≠ br k.succ t :=
      exists_sep_bound_aux m (fun i => br i.succ) (fun j k hjk => hdist j.succ k.succ (fun h => hjk (Fin.succ_inj.mp h)))
    have h0 : ∀ (r : Nat) (hr : r ≤ m),
        ∃ D1 : Nat, ∀ (k : Fin m), k.val < r → ∃ t, t < D1 ∧ br ⟨0, Nat.zero_lt_succ m⟩ t ≠ br k.succ t := by
      intro r
      induction r with
      | zero => intro _; exact ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ r' ih =>
        intro hr
        rcases ih (Nat.le_of_succ_le hr) with ⟨D1, hD1⟩
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ (⟨r', hr⟩ : Fin m).succ := by
          intro heq
          have := congrArg Fin.val heq
          simp at this
        rcases hdist ⟨0, Nat.zero_lt_succ m⟩ (⟨r', hr⟩ : Fin m).succ hne with ⟨d0, hd0⟩
        refine ⟨Nat.max D1 (d0 + 1), fun k hk => ?_⟩
        by_cases hkr : k.val < r'
        · rcases hD1 k hkr with ⟨t, ht, hneq⟩
          exact ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_max_left _ _), hneq⟩
        · have hkeq : k = ⟨r', hr⟩ := Fin.ext (by dsimp; omega)
          subst hkeq
          exact ⟨d0, Nat.lt_of_lt_of_le (Nat.lt_succ_self d0) (Nat.le_max_right _ _), hd0⟩
    rcases hsub with ⟨D0, hD0⟩
    rcases h0 m (Nat.le_refl m) with ⟨D1, hD1⟩
    refine ⟨Nat.max D0 D1, fun j k hjk => ?_⟩
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact absurd rfl hjk
      | succ k' =>
        rcases hD1 k' k'.isLt with ⟨t, ht, hneq⟩
        exact ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _), hneq⟩
    | succ j' =>
      cases k using Fin.cases with
      | zero =>
        rcases hD1 j' j'.isLt with ⟨t, ht, hneq⟩
        exact ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _), Ne.symm hneq⟩
      | succ k' =>
        rcases hD0 j' k' (fun h => hjk (congrArg Fin.succ h)) with ⟨t, ht, hneq⟩
        exact ⟨t, Nat.lt_of_lt_of_le ht (Nat.le_max_left _ _), hneq⟩

private theorem exists_sep_bound {I : Type} (X : BranchObj I) :
    ∃ D : Nat, ∀ j k : Fin X.n, j ≠ k → ∃ t : Nat, t < D ∧ X.br j t ≠ X.br k t :=
  exists_sep_bound_aux X.n X.br X.distinct

private def clip (D : Nat) (b : Bool) (a : Nat → Bool) (t : Nat) : Bool :=
  if t < D then a t else b

private theorem agree_clip_iff {D : Nat} {a a' c c' : Nat → Bool}
    (ha : ∀ t, t < D → c t = a t) (ha' : ∀ t, t < D → c' t = a' t)
    (hsep : ∃ t, t < D ∧ a t ≠ a' t) (d : Nat) :
    agree c c' d ↔ agree a a' d := by
  rcases hsep with ⟨t0, ht0D, hne0⟩
  constructor
  · intro hc t ht
    by_cases htD : t < D
    · rw [← ha t htD, ← ha' t htD]
      exact hc t ht
    · exfalso
      have ht0d : t0 < d := by omega
      have := hc t0 ht0d
      rw [ha t0 ht0D, ha' t0 ht0D] at this
      exact hne0 this
  · intro haa t ht
    by_cases htD : t < D
    · rw [ha t htD, ha' t htD]
      exact haa t ht
    · exfalso
      have ht0d : t0 < d := by omega
      exact hne0 (haa t0 ht0d)

private theorem branchSite_connected (I : Type) : IsConnectedCat (branchSite I) := by
  refine ⟨⟨emptyObj I⟩, fun X Y => ?_⟩
  rcases exists_sep_bound X with ⟨DX, hDX⟩
  rcases exists_sep_bound Y with ⟨DY, hDY⟩
  let D := Nat.max DX DY
  let brZ : Fin (X.n + Y.n) → (Nat → Bool) := fun i =>
    if h : i.val < X.n then
      clip D false (X.br ⟨i.val, h⟩)
    else
      clip D true (Y.br ⟨i.val - X.n, by omega⟩)
  let lblZ : Fin (X.n + Y.n) → I := fun i =>
    if h : i.val < X.n then
      X.lbl ⟨i.val, h⟩
    else
      Y.lbl ⟨i.val - X.n, by omega⟩
  have hdistZ : ∀ j k : Fin (X.n + Y.n), j ≠ k → ∃ d, brZ j d ≠ brZ k d := by
    intro j k hjk
    by_cases hj : j.val < X.n <;> by_cases hk : k.val < X.n
    · have hne : (⟨j.val, hj⟩ : Fin X.n) ≠ ⟨k.val, hk⟩ := fun h => hjk (Fin.ext (by simpa using congrArg Fin.val h))
      rcases hDX ⟨j.val, hj⟩ ⟨k.val, hk⟩ hne with ⟨t, ht, hneq⟩
      have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_left _ _)
      exact ⟨t, by simp [brZ, hj, hk, clip, htD, hneq]⟩
    · refine ⟨D, ?_⟩
      simp [brZ, hj, hk, clip]
    · refine ⟨D, ?_⟩
      simp [brZ, hj, hk, clip]
    · have hne : (⟨j.val - X.n, by omega⟩ : Fin Y.n) ≠ ⟨k.val - X.n, by omega⟩ := by
        intro h
        apply hjk
        apply Fin.ext
        have := congrArg Fin.val h
        dsimp at this
        omega
      rcases hDY ⟨j.val - X.n, by omega⟩ ⟨k.val - X.n, by omega⟩ hne with ⟨t, ht, hneq⟩
      have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _)
      exact ⟨t, by simp [brZ, hj, hk, clip, htD, hneq]⟩
  let Z : BranchObj I := ⟨X.n + Y.n, brZ, lblZ, hdistZ⟩
  let fX : BranchHom X Z :=
    { fn := fun i => ⟨i.val, show i.val < X.n + Y.n by omega⟩
      lbl_eq := fun i => by simp [Z, lblZ, i.isLt]
      agree_iff := fun j k d => by
        by_cases hjk : j = k
        · subst hjk; exact ⟨fun _ => agree_refl _ _, fun _ => agree_refl _ _⟩
        · rcases hDX j k hjk with ⟨t, ht, hneq⟩
          have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_left _ _)
          exact agree_clip_iff (D := D)
            (fun s hs => by simp [Z, brZ, j.isLt, clip, hs])
            (fun s hs => by simp [Z, brZ, k.isLt, clip, hs])
            ⟨t, htD, hneq⟩ d }
  let fY : BranchHom Y Z :=
    { fn := fun i => ⟨X.n + i.val, show X.n + i.val < X.n + Y.n by omega⟩
      lbl_eq := fun i => by
        have hlt : ¬ (X.n + i.val < X.n) := by omega
        simp [Z, lblZ, hlt]
      agree_iff := fun j k d => by
        by_cases hjk : j = k
        · subst hjk; exact ⟨fun _ => agree_refl _ _, fun _ => agree_refl _ _⟩
        · rcases hDY j k hjk with ⟨t, ht, hneq⟩
          have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _)
          have hltj : ¬ (X.n + j.val < X.n) := by omega
          have hltk : ¬ (X.n + k.val < X.n) := by omega
          exact agree_clip_iff (D := D)
            (fun s hs => by simp [Z, brZ, hltj, clip, hs])
            (fun s hs => by simp [Z, brZ, hltk, clip, hs])
            ⟨t, htD, hneq⟩ d }
  exact ⟨Z, ⟨fX⟩, ⟨fY⟩⟩

/-! ### Part 3: Right Ore Condition (Amalgamation Property of `B_I`) -/

private def findPre : ∀ {m n : Nat}, (Fin m → Fin n) → Fin n → Option (Fin m)
  | 0, _, _, _ => none
  | m + 1, _, h, k =>
    if h ⟨0, Nat.zero_lt_succ m⟩ = k then
      some ⟨0, Nat.zero_lt_succ m⟩
    else
      (findPre (fun i : Fin m => h i.succ) k).map Fin.succ

private theorem findPre_some {m n : Nat} (h : Fin m → Fin n) {k : Fin n} {x : Fin m}
    (hp : findPre h k = some x) : h x = k := by
  induction m with
  | zero => exact Fin.elim0 x
  | succ m' ih =>
    unfold findPre at hp
    split at hp
    · rename_i heq; cases hp; exact heq
    · cases hf : findPre (fun i : Fin m' => h i.succ) k with
      | none => rw [hf] at hp; cases hp
      | some x' => rw [hf] at hp; cases hp; exact ih (fun i => h i.succ) hf

private theorem findPre_isSome {m n : Nat} (h : Fin m → Fin n) {k : Fin n} (x : Fin m)
    (hx : h x = k) : ∃ x' : Fin m, findPre h k = some x' := by
  induction m with
  | zero => exact Fin.elim0 x
  | succ m' ih =>
    unfold findPre
    split
    · exact ⟨⟨0, Nat.zero_lt_succ m'⟩, rfl⟩
    · rename_i hne
      cases x using Fin.cases with
      | zero => exact absurd hx hne
      | succ x' =>
        rcases ih (fun i => h i.succ) x' hx with ⟨y, hy⟩
        exact ⟨y.succ, by rw [hy]; rfl⟩

private theorem findPre_none {m n : Nat} (h : Fin m → Fin n) {k : Fin n}
    (hp : findPre h k = none) (x : Fin m) : h x ≠ k := by
  intro hx
  rcases findPre_isSome h x hx with ⟨x', hx'⟩
  rw [hp] at hx'
  cases hx'

private def nonImgList {m n : Nat} (h : Fin m → Fin n) : (r : Nat) → r ≤ n → List (Fin n)
  | 0, _ => []
  | r + 1, hr =>
    let rest := nonImgList h r (Nat.le_of_succ_le hr)
    match findPre h ⟨r, hr⟩ with
    | none => ⟨r, hr⟩ :: rest
    | some _ => rest

private theorem nonImgList_bound {m n : Nat} (h : Fin m → Fin n) :
    ∀ (r : Nat) (hr : r ≤ n) (k : Fin n), k ∈ nonImgList h r hr → k.val < r ∧ findPre h k = none
  | 0, _, _, hk => by cases hk
  | r + 1, hr, k, hk => by
    unfold nonImgList at hk
    cases hp : findPre h ⟨r, hr⟩ with
    | none =>
      rw [hp] at hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hmem
      · exact ⟨Nat.lt_succ_self r, hp⟩
      · rcases nonImgList_bound h r (Nat.le_of_succ_le hr) k hmem with ⟨hlt, hnone⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hnone⟩
    | some x =>
      rw [hp] at hk
      rcases nonImgList_bound h r (Nat.le_of_succ_le hr) k hk with ⟨hlt, hnone⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hnone⟩

private theorem nonImgList_mem {m n : Nat} (h : Fin m → Fin n) :
    ∀ (r : Nat) (hr : r ≤ n) (k : Fin n), k.val < r → findPre h k = none → k ∈ nonImgList h r hr
  | 0, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | r + 1, hr, k, hlt, hnone => by
    unfold nonImgList
    by_cases hkr : k.val < r
    · have hmem := nonImgList_mem h r (Nat.le_of_succ_le hr) k hkr hnone
      cases hp : findPre h ⟨r, hr⟩ with
      | none => exact List.mem_cons_of_mem _ hmem
      | some _ => exact hmem
    · have hkeq : k = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
      subst hkeq
      rw [hnone]
      exact List.mem_cons_self ..

private theorem nonImgList_nodup {m n : Nat} (h : Fin m → Fin n) :
    ∀ (r : Nat) (hr : r ≤ n), (nonImgList h r hr).Nodup
  | 0, _ => List.nodup_nil
  | r + 1, hr => by
    unfold nonImgList
    have ih := nonImgList_nodup h r (Nat.le_of_succ_le hr)
    cases hp : findPre h ⟨r, hr⟩ with
    | none =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      have hlt := (nonImgList_bound h r (Nat.le_of_succ_le hr) ⟨r, hr⟩ hmem).1
      exact Nat.lt_irrefl r hlt
    | some _ => exact ih

private def indexOfMem {α : Type} [DecidableEq α] : (l : List α) → (a : α) → a ∈ l → Fin l.length
  | [], _, h => absurd h (by simp)
  | x :: xs, a, h =>
    if hax : a = x then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      let hmem : a ∈ xs := by
        simp only [List.mem_cons] at h
        exact h.resolve_left hax
      (indexOfMem xs a hmem).succ

private theorem get_indexOfMem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α) (h : a ∈ l), l[(indexOfMem l a h).val]'(indexOfMem l a h).isLt = a
  | [], _, h => by cases h
  | x :: xs, a, h => by
    unfold indexOfMem
    split
    · rename_i hax; exact hax.symm
    · exact get_indexOfMem xs a _

private theorem nodup_get_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ (i j : Fin l.length), l[i.val]'i.isLt = l[j.val]'j.isLt → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, hnd, i, j, heq => by
    rw [List.nodup_cons] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        apply hnd.1
        have hmem : xs[j'.val]'j'.isLt ∈ xs := List.getElem_mem j'.isLt
        simp at heq
        rw [← heq] at hmem
        exact hmem
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        apply hnd.1
        have hmem : xs[i'.val]'i'.isLt ∈ xs := List.getElem_mem i'.isLt
        simp at heq
        rw [heq] at hmem
        exact hmem
      | succ j' =>
        exact congrArg Fin.succ (nodup_get_inj hnd.2 i' j' heq)

private theorem branchSite_rightOre (I : Type) : IsRightOre (branchSite I) := by
  intro X Y Z f g
  -- Step 1: Align Z's branches along g(X) with Y's branches along f(X) via tree automorphism σ.
  let yX : Fin X.n → (Nat → Bool) := fun x => Y.br (f.fn x)
  let zX : Fin X.n → (Nat → Bool) := fun x => Z.br (g.fn x)
  have hiso : ∀ j k d, agree (yX j) (yX k) d ↔ agree (zX j) (zX k) d := fun j k d =>
    (f.agree_iff j k d).trans (g.agree_iff j k d).symm
  let σ : List Bool → Bool := alignAut yX zX
  let brZ' : Fin Z.n → (Nat → Bool) := fun k => act σ (Z.br k)
  have hZ'_agree : ∀ j k d, agree (brZ' j) (brZ' k) d ↔ agree (Z.br j) (Z.br k) d :=
    fun j k d => agree_act_iff σ (Z.br j) (Z.br k) d
  have hZ'_align : ∀ x : Fin X.n, brZ' (g.fn x) = Y.br (f.fn x) :=
    fun x => act_alignAut yX zX hiso x
  have hZ'_dist : ∀ j k : Fin Z.n, j ≠ k → ∃ d, brZ' j d ≠ brZ' k d := by
    intro j k hjk
    rcases Z.distinct j k hjk with ⟨d, hd⟩
    by_contra hall
    have hA : agree (brZ' j) (brZ' k) (d + 1) := by
      intro t _
      by_contra hne
      exact hall ⟨t, hne⟩
    exact hd (((hZ'_agree j k (d + 1)).mp hA) d (Nat.lt_succ_self d))
  let Z' : BranchObj I := ⟨Z.n, brZ', Z.lbl, hZ'_dist⟩
  -- Step 2: Compute common separation depth D for Y and Z'.
  rcases exists_sep_bound Y with ⟨DY, hDY⟩
  rcases exists_sep_bound Z' with ⟨DZ, hDZ⟩
  let D := Nat.max DY DZ
  -- Step 3: Collect indices of Z' not in the image of g.fn.
  let rem : List (Fin Z.n) := nonImgList g.fn Z.n (Nat.le_refl Z.n)
  have hrem_nodup : rem.Nodup := nonImgList_nodup g.fn Z.n (Nat.le_refl Z.n)
  have hrem_none : ∀ (r : Fin rem.length), findPre g.fn (rem[r.val]'r.isLt) = none := fun r =>
    (nonImgList_bound g.fn Z.n (Nat.le_refl Z.n) (rem[r.val]'r.isLt) (List.getElem_mem r.isLt)).2
  -- Step 4: Build amalgamated object W of size Y.n + rem.length.
  let brW : Fin (Y.n + rem.length) → (Nat → Bool) := fun i =>
    if h : i.val < Y.n then
      match findPre f.fn ⟨i.val, h⟩ with
      | some _ => Y.br ⟨i.val, h⟩
      | none => clip D false (Y.br ⟨i.val, h⟩)
    else
      clip D true (brZ' (rem[i.val - Y.n]'(by omega)))
  let lblW : Fin (Y.n + rem.length) → I := fun i =>
    if h : i.val < Y.n then
      Y.lbl ⟨i.val, h⟩
    else
      Z.lbl (rem[i.val - Y.n]'(by omega))
  have hbrW_Y_lt : ∀ (i : Fin Y.n) (t : Nat), t < D →
      brW ⟨i.val, by omega⟩ t = Y.br i t := by
    intro i t ht
    simp only [brW, i.isLt, dite_true]
    cases findPre f.fn i <;> simp [clip, ht]
  have hbrW_rem_lt : ∀ (r : Fin rem.length) (t : Nat), t < D →
      brW ⟨Y.n + r.val, by omega⟩ t = brZ' (rem[r.val]'r.isLt) t := by
    intro r t ht
    have hlt : ¬ (Y.n + r.val < Y.n) := by omega
    simp [brW, hlt, clip, ht]
  have hdistW : ∀ j k : Fin (Y.n + rem.length), j ≠ k → ∃ d, brW j d ≠ brW k d := by
    intro j k hjk
    by_cases hj : j.val < Y.n <;> by_cases hk : k.val < Y.n
    · have hne : (⟨j.val, hj⟩ : Fin Y.n) ≠ ⟨k.val, hk⟩ := fun h => hjk (Fin.ext (by simpa using congrArg Fin.val h))
      rcases hDY ⟨j.val, hj⟩ ⟨k.val, hk⟩ hne with ⟨t, ht, hneq⟩
      have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_left _ _)
      refine ⟨t, ?_⟩
      have h1 := hbrW_Y_lt ⟨j.val, hj⟩ t htD
      have h2 := hbrW_Y_lt ⟨k.val, hk⟩ t htD
      change brW ⟨j.val, j.isLt⟩ t ≠ brW ⟨k.val, k.isLt⟩ t
      rw [h1, h2]; exact hneq
    · let r : Fin rem.length := ⟨k.val - Y.n, by omega⟩
      cases hpf : findPre f.fn ⟨j.val, hj⟩ with
      | none =>
        refine ⟨D, ?_⟩
        simp [brW, hj, hk, hpf, clip]
      | some x =>
        have hfx : f.fn x = ⟨j.val, hj⟩ := findPre_some f.fn hpf
        have hneZ : g.fn x ≠ rem[r.val]'r.isLt := findPre_none g.fn (hrem_none r) x
        rcases hDZ (g.fn x) (rem[r.val]'r.isLt) hneZ with ⟨t, ht, hneq⟩
        have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _)
        refine ⟨t, ?_⟩
        have h1 : brW j t = Y.br ⟨j.val, hj⟩ t := hbrW_Y_lt ⟨j.val, hj⟩ t htD
        have h2 : brW k t = brZ' (rem[r.val]'r.isLt) t := by
          have hk' : k = ⟨Y.n + r.val, by omega⟩ := Fin.ext (by simp [r]; omega)
          rw [hk']; exact hbrW_rem_lt r t htD
        rw [h1, h2, ← hfx, ← hZ'_align x]
        exact hneq
    · let r : Fin rem.length := ⟨j.val - Y.n, by omega⟩
      cases hpf : findPre f.fn ⟨k.val, hk⟩ with
      | none =>
        refine ⟨D, ?_⟩
        simp [brW, hj, hk, hpf, clip]
      | some x =>
        have hfx : f.fn x = ⟨k.val, hk⟩ := findPre_some f.fn hpf
        have hneZ : rem[r.val]'r.isLt ≠ g.fn x := Ne.symm (findPre_none g.fn (hrem_none r) x)
        rcases hDZ (rem[r.val]'r.isLt) (g.fn x) hneZ with ⟨t, ht, hneq⟩
        have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _)
        refine ⟨t, ?_⟩
        have h1 : brW j t = brZ' (rem[r.val]'r.isLt) t := by
          have hj' : j = ⟨Y.n + r.val, by omega⟩ := Fin.ext (by simp [r]; omega)
          rw [hj']; exact hbrW_rem_lt r t htD
        have h2 : brW k t = Y.br ⟨k.val, hk⟩ t := hbrW_Y_lt ⟨k.val, hk⟩ t htD
        rw [h1, h2, ← hfx, ← hZ'_align x]
        exact hneq
    · let rj : Fin rem.length := ⟨j.val - Y.n, by omega⟩
      let rk : Fin rem.length := ⟨k.val - Y.n, by omega⟩
      have hner : rj ≠ rk := by
        intro h
        apply hjk
        apply Fin.ext
        have := congrArg Fin.val h
        simp [rj, rk] at this
        omega
      have hneZ : rem[rj.val]'rj.isLt ≠ rem[rk.val]'rk.isLt :=
        fun h => hner (nodup_get_inj hrem_nodup rj rk h)
      rcases hDZ (rem[rj.val]'rj.isLt) (rem[rk.val]'rk.isLt) hneZ with ⟨t, ht, hneq⟩
      have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _)
      refine ⟨t, ?_⟩
      have h1 : brW j t = brZ' (rem[rj.val]'rj.isLt) t := by
        have hj' : j = ⟨Y.n + rj.val, by omega⟩ := Fin.ext (by simp [rj]; omega)
        rw [hj']; exact hbrW_rem_lt rj t htD
      have h2 : brW k t = brZ' (rem[rk.val]'rk.isLt) t := by
        have hk' : k = ⟨Y.n + rk.val, by omega⟩ := Fin.ext (by simp [rk]; omega)
        rw [hk']; exact hbrW_rem_lt rk t htD
      rw [h1, h2]; exact hneq
  let W : BranchObj I := ⟨Y.n + rem.length, brW, lblW, hdistW⟩
  -- Step 5: Construct u : BranchHom Y W and v : BranchHom Z W.
  let u : BranchHom Y W :=
    { fn := fun i => ⟨i.val, show i.val < Y.n + rem.length by omega⟩
      lbl_eq := fun i => by simp [W, lblW, i.isLt]
      agree_iff := fun j k d => by
        by_cases hjk : j = k
        · subst hjk; exact ⟨fun _ => agree_refl _ _, fun _ => agree_refl _ _⟩
        · rcases hDY j k hjk with ⟨t, ht, hneq⟩
          have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_left _ _)
          exact agree_clip_iff (D := D) (hbrW_Y_lt j) (hbrW_Y_lt k) ⟨t, htD, hneq⟩ d }
  let vfn : Fin Z.n → Fin (Y.n + rem.length) := fun k =>
    match hp : findPre g.fn k with
    | some x => ⟨(f.fn x).val, by omega⟩
    | none =>
      let hmem : k ∈ rem := nonImgList_mem g.fn Z.n (Nat.le_refl Z.n) k k.isLt hp
      ⟨Y.n + (indexOfMem rem k hmem).val, by omega⟩
  have hv_lt : ∀ (k : Fin Z.n) (t : Nat), t < D → brW (vfn k) t = brZ' k t := by
    intro k t ht
    unfold vfn
    split
    · rename_i x hx
      have hgx : g.fn x = k := findPre_some g.fn hx
      rw [hbrW_Y_lt (f.fn x) t ht, ← hZ'_align x, hgx]
    · rename_i hnone
      let hmem : k ∈ rem := nonImgList_mem g.fn Z.n (Nat.le_refl Z.n) k k.isLt hnone
      rw [hbrW_rem_lt (indexOfMem rem k hmem) t ht, get_indexOfMem rem k hmem]
  let v : BranchHom Z W :=
    { fn := vfn
      lbl_eq := fun k => by
        dsimp only [W, lblW, vfn]
        split
        · rename_i x hx
          have hgx : g.fn x = k := findPre_some g.fn hx
          simp only [(f.fn x).isLt, dite_true]
          rw [f.lbl_eq x, ← g.lbl_eq x, hgx]
        · rename_i hnone
          let hmem : k ∈ rem := nonImgList_mem g.fn Z.n (Nat.le_refl Z.n) k k.isLt hnone
          have hlt : ¬ (Y.n + (indexOfMem rem k hmem).val < Y.n) := by omega
          simp only [hlt, dite_false]
          have hsub : Y.n + (indexOfMem rem k hmem).val - Y.n = (indexOfMem rem k hmem).val := by omega
          simp only [hsub, get_indexOfMem rem k hmem]
      agree_iff := fun j k d => by
        by_cases hjk : j = k
        · subst hjk; exact ⟨fun _ => agree_refl _ _, fun _ => agree_refl _ _⟩
        · rcases hDZ j k hjk with ⟨t, ht, hneq⟩
          have htD : t < D := Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _)
          exact (agree_clip_iff (D := D) (hv_lt j) (hv_lt k) ⟨t, htD, hneq⟩ d).trans
            (hZ'_agree j k d) }
  -- Step 6: Verify branchComp u f = branchComp v g.
  refine ⟨W, u, v, branchHom_ext ?_⟩
  funext x
  dsimp only [branchSite, branchComp, u, v, vfn]
  split
  · rename_i x' hx'
    have hgx' : g.fn x' = g.fn x := findPre_some g.fn hx'
    have hxx' : x' = x := branchHom_inj g hgx'
    subst hxx'
    rfl
  · rename_i hnone
    exact absurd rfl (findPre_none g.fn hnone x)

/-! ### Part 4: Pointlessness of the Malitz–Gregory Site -/

private def pow2 : Nat → Nat
  | 0 => 1
  | d + 1 => 2 * pow2 d

private theorem pow2_pos : ∀ d, 0 < pow2 d
  | 0 => Nat.zero_lt_one
  | d + 1 => by unfold pow2; have := pow2_pos d; omega

private def rprefCode (a : Nat → Bool) : (d : Nat) → Fin (pow2 d)
  | 0 => ⟨0, Nat.zero_lt_one⟩
  | d + 1 =>
    ⟨2 * (rprefCode a d).val + (if a d then 1 else 0), by
      have h := (rprefCode a d).isLt
      unfold pow2
      cases a d <;> simp <;> omega⟩

private theorem rprefCode_eq_iff_agree (a b : Nat → Bool) :
    ∀ d, rprefCode a d = rprefCode b d ↔ agree a b d
  | 0 => ⟨fun _ _ ht => absurd ht (Nat.not_lt_zero _), fun _ => Fin.ext rfl⟩
  | d + 1 => by
    constructor
    · intro h
      have hv : 2 * (rprefCode a d).val + (if a d then 1 else 0) =
          2 * (rprefCode b d).val + (if b d then 1 else 0) := congrArg Fin.val h
      have hbit : a d = b d := by
        cases ha : a d <;> cases hb : b d <;> simp [ha, hb] at hv ⊢ <;> omega
      have hprev : (rprefCode a d).val = (rprefCode b d).val := by
        cases ha : a d <;> cases hb : b d <;> simp [ha, hb] at hv hbit <;> omega
      have hd := (rprefCode_eq_iff_agree a b d).mp (Fin.ext hprev)
      intro t ht
      by_cases htd : t < d
      · exact hd t htd
      · have : t = d := by omega
        subst this; exact hbit
    · intro h
      have hd := (rprefCode_eq_iff_agree a b d).mpr (fun t ht => h t (Nat.lt_succ_of_lt ht))
      have hbit : a d = b d := h d (Nat.lt_succ_self d)
      apply Fin.ext
      simp only [rprefCode, congrArg Fin.val hd, hbit]

private theorem fin_pigeonhole :
    ∀ {k : Nat} (φ : Fin (k + 1) → Fin k), ∃ a b : Fin (k + 1), a ≠ b ∧ φ a = φ b
  | 0, φ => Fin.elim0 (φ ⟨0, Nat.zero_lt_one⟩)
  | k + 1, φ => by
    let last : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self _⟩
    by_cases hhit : ∃ i : Fin (k + 1), φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = φ last
    · rcases hhit with ⟨i, hi⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
      intro heq
      have := congrArg Fin.val heq
      simp [last] at this
      omega
    · let ψ : Fin (k + 1) → Fin k := fun i =>
        let y := φ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hy : y.val < (φ last).val then
          ⟨y.val, by have := (φ last).isLt; omega⟩
        else
          ⟨y.val - 1, by
            have hne : y ≠ φ last := fun heq => hhit ⟨i, heq⟩
            have hvne : y.val ≠ (φ last).val := fun h => hne (Fin.ext h)
            have := y.isLt
            omega⟩
      rcases fin_pigeonhole ψ with ⟨a, b, hab, hψ⟩
      refine ⟨⟨a.val, Nat.lt_succ_of_lt a.isLt⟩, ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩,
        fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)), ?_⟩
      have hψv : (ψ a).val = (ψ b).val := congrArg Fin.val hψ
      have hnea : (φ ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val ≠ (φ last).val :=
        fun h => hhit ⟨a, Fin.ext h⟩
      have hneb : (φ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val ≠ (φ last).val :=
        fun h => hhit ⟨b, Fin.ext h⟩
      apply Fin.ext
      dsimp only [ψ] at hψv
      split at hψv <;> split at hψv <;> simp at hψv <;> omega

private abbrev LabelType : Type := (∀ d : Nat, Fin (pow2 d)) → Bool

private theorem branchSite_pointless : IsEmpty (AtomicPoint (branchSite LabelType)) := by
  refine ⟨fun P => ?_⟩
  -- Step 1: Pick a base element in P(emptyObj) and lift it to every singleton S_i.
  rcases P.nonempty with ⟨X0, ⟨x0⟩⟩
  let emptyTo : ∀ (X : BranchObj LabelType), BranchHom (emptyObj LabelType) X := fun X =>
    { fn := Fin.elim0
      lbl_eq := fun j => Fin.elim0 j
      agree_iff := fun j => Fin.elim0 j }
  let e0 : P.obj (emptyObj LabelType) := P.map (emptyTo X0) x0
  have hs_ex : ∀ i : LabelType, ∃ s : P.obj (singleObj i), P.map (emptyTo (singleObj i)) s = e0 :=
    fun i => P.continuous (emptyTo (singleObj i)) e0
  let s : ∀ i : LabelType, P.obj (singleObj i) := fun i => Classical.choose (hs_ex i)
  -- Helper: monomorphicity in B_I implies uniqueness of witnesses via P.equalizer.
  have hmono : ∀ {X Y : BranchObj LabelType} (f g : BranchHom Y X) (x : P.obj X),
      P.map f x = P.map g x → f = g := by
    intro X Y f g x hmap
    rcases P.equalizer f g x hmap with ⟨W, h, _, heq, _⟩
    apply branchHom_ext
    funext k
    have hk : h.fn (f.fn k) = h.fn (g.fn k) :=
      congrArg (fun m : BranchHom Y W => m.fn k) heq
    exact branchHom_inj h hk
  -- Step 2: Define depth-d equivalence relation rel d on LabelType.
  let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  let rel : Nat → LabelType → LabelType → Prop := fun d i j =>
    ∃ (Z : BranchObj LabelType) (f : BranchHom (singleObj i) Z) (g : BranchHom (singleObj j) Z)
      (z : P.obj Z), P.map f z = s i ∧ P.map g z = s j ∧ agree (Z.br (f.fn z0)) (Z.br (g.fn z0)) d
  have hrel_refl : ∀ d i, rel d i i := fun d i =>
    ⟨singleObj i, branchId _, branchId _, s i, P.map_id _, P.map_id _, agree_refl _ _⟩
  have hrel_symm : ∀ {d i j}, rel d i j → rel d j i := by
    rintro d i j ⟨Z, f, g, z, hf, hg, ha⟩
    exact ⟨Z, g, f, z, hg, hf, agree_symm ha⟩
  have hrel_trans : ∀ {d i j k}, rel d i j → rel d j k → rel d i k := by
    rintro d i j k ⟨Z1, f1, g1, z1, hf1, hg1, ha1⟩ ⟨Z2, f2, g2, z2, hf2, hg2, ha2⟩
    rcases P.cofiltered z1 z2 with ⟨W, u1, u2, w, hu1, hu2⟩
    have hmid : branchComp u1 g1 = branchComp u2 f2 := by
      apply hmono (branchComp u1 g1) (branchComp u2 f2) w
      have h1 : P.map (branchComp u1 g1) w = s j :=
        (P.map_comp g1 u1 w).trans ((congrArg (P.map g1) hu1).trans hg1)
      have h2 : P.map (branchComp u2 f2) w = s j :=
        (P.map_comp f2 u2 w).trans ((congrArg (P.map f2) hu2).trans hf2)
      exact h1.trans h2.symm
    have ha1' : agree (W.br (u1.fn (f1.fn z0))) (W.br (u1.fn (g1.fn z0))) d :=
      (u1.agree_iff (f1.fn z0) (g1.fn z0) d).mpr ha1
    have ha2' : agree (W.br (u2.fn (f2.fn z0))) (W.br (u2.fn (g2.fn z0))) d :=
      (u2.agree_iff (f2.fn z0) (g2.fn z0) d).mpr ha2
    have hfn_eq : u1.fn (g1.fn z0) = u2.fn (f2.fn z0) :=
      congrArg (fun m => m.fn z0) hmid
    rw [hfn_eq] at ha1'
    refine ⟨W, branchComp u1 f1, branchComp u2 g2, w, ?_, ?_, agree_trans ha1' ha2'⟩
    · exact (P.map_comp f1 u1 w).trans ((congrArg (P.map f1) hu1).trans hf1)
    · exact (P.map_comp g2 u2 w).trans ((congrArg (P.map g2) hu2).trans hg2)
  have hrel_sep : ∀ {i j : LabelType}, i ≠ j → ∃ d : Nat, ¬ rel d i j := by
    intro i j hij
    rcases P.cofiltered (s i) (s j) with ⟨Z, f, g, z, hf, hg⟩
    have hne : f.fn z0 ≠ g.fn z0 := by
      intro heq
      apply hij
      have h1 : Z.lbl (f.fn z0) = i := f.lbl_eq z0
      have h2 : Z.lbl (g.fn z0) = j := g.lbl_eq z0
      rw [heq] at h1
      exact h1.symm.trans h2
    rcases Z.distinct (f.fn z0) (g.fn z0) hne with ⟨d, hd⟩
    refine ⟨d + 1, ?_⟩
    rintro ⟨Z', f', g', z', hf', hg', ha'⟩
    rcases P.cofiltered z z' with ⟨W, u, u', w, hu, hu'⟩
    have hfu : branchComp u f = branchComp u' f' := by
      apply hmono _ _ w
      exact ((P.map_comp f u w).trans ((congrArg (P.map f) hu).trans hf)).trans
        ((P.map_comp f' u' w).trans ((congrArg (P.map f') hu').trans hf')).symm
    have hgu : branchComp u g = branchComp u' g' := by
      apply hmono _ _ w
      exact ((P.map_comp g u w).trans ((congrArg (P.map g) hu).trans hg)).trans
        ((P.map_comp g' u' w).trans ((congrArg (P.map g') hu').trans hg')).symm
    have haW : agree (W.br (u'.fn (f'.fn z0))) (W.br (u'.fn (g'.fn z0))) (d + 1) :=
      (u'.agree_iff (f'.fn z0) (g'.fn z0) (d + 1)).mpr ha'
    have hfeq : u.fn (f.fn z0) = u'.fn (f'.fn z0) := congrArg (fun m => m.fn z0) hfu
    have hgeq : u.fn (g.fn z0) = u'.fn (g'.fn z0) := congrArg (fun m => m.fn z0) hgu
    rw [← hfeq, ← hgeq] at haW
    have haZ : agree (Z.br (f.fn z0)) (Z.br (g.fn z0)) (d + 1) :=
      (u.agree_iff (f.fn z0) (g.fn z0) (d + 1)).mp haW
    exact hd (haZ d (Nat.lt_succ_self d))
  -- Step 3: Finite joint amalgamation in P, yielding the 2^d pigeonhole bound on rel d.
  have hjoint : ∀ (m : Nat) (xs : Fin m → LabelType),
      ∃ (Z : BranchObj LabelType) (z : P.obj Z) (fs : ∀ k : Fin m, BranchHom (singleObj (xs k)) Z),
        ∀ k : Fin m, P.map (fs k) z = s (xs k) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨emptyObj LabelType, e0, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
    | succ m' ih =>
      intro xs
      rcases ih (fun k => xs k.succ) with ⟨Z1, z1, fs1, hfs1⟩
      rcases P.cofiltered (s (xs ⟨0, Nat.zero_lt_succ m'⟩)) z1 with ⟨W, u0, u1, w, hu0, hu1⟩
      refine ⟨W, w, fun k => k.cases u0 (fun k' => branchComp u1 (fs1 k')), fun k => ?_⟩
      cases k using Fin.cases with
      | zero => exact hu0
      | succ k' =>
        exact (P.map_comp (fs1 k') u1 w).trans ((congrArg (P.map (fs1 k')) hu1).trans (hfs1 k'))
  have hpigeon : ∀ (d : Nat) (xs : Fin (pow2 d + 1) → LabelType),
      ∃ a b : Fin (pow2 d + 1), a ≠ b ∧ rel d (xs a) (xs b) := by
    intro d xs
    rcases hjoint (pow2 d + 1) xs with ⟨Z, z, fs, hfs⟩
    let φ : Fin (pow2 d + 1) → Fin (pow2 d) := fun k => rprefCode (Z.br ((fs k).fn z0)) d
    rcases fin_pigeonhole φ with ⟨a, b, hab, hφ⟩
    have ha : agree (Z.br ((fs a).fn z0)) (Z.br ((fs b).fn z0)) d :=
      (rprefCode_eq_iff_agree _ _ d).mp hφ
    exact ⟨a, b, hab, ⟨Z, fs a, fs b, z, hfs a, hfs b, ha⟩⟩
  -- Step 4: Every rel d has a covering list of representatives of length ≤ pow2 d.
  have hcover : ∀ d : Nat, ∃ reps : List LabelType,
      reps.length ≤ pow2 d ∧ ∀ i : LabelType, ∃ idx : Fin reps.length, rel d i (reps[idx.val]'idx.isLt) := by
    intro d
    -- Build pairwise inequivalent lists up to length pow2 d; by hpigeon no list of length pow2 d + 1 exists.
    have hstep : ∀ (rem : Nat) (reps : List LabelType),
        reps.length + rem = pow2 d + 1 →
        (∀ a b : Fin reps.length, a ≠ b → ¬ rel d (reps[a.val]'a.isLt) (reps[b.val]'b.isLt)) →
        ∃ reps' : List LabelType, reps'.length ≤ pow2 d ∧
          ∀ i : LabelType, ∃ idx : Fin reps'.length, rel d i (reps'[idx.val]'idx.isLt) := by
      intro rem
      induction rem with
      | zero =>
        intro reps hlen hpair
        exfalso
        have hlen' : reps.length = pow2 d + 1 := by omega
        let xs : Fin (pow2 d + 1) → LabelType := fun k => reps[k.val]'(by omega)
        rcases hpigeon d xs with ⟨a, b, hab, hrel⟩
        let a' : Fin reps.length := ⟨a.val, by omega⟩
        let b' : Fin reps.length := ⟨b.val, by omega⟩
        exact hpair a' b' (fun h => hab (Fin.ext (by simpa [a', b'] using congrArg Fin.val h))) hrel
      | succ rem' ih =>
        intro reps hlen hpair
        by_cases hcov : ∀ i : LabelType, ∃ idx : Fin reps.length, rel d i (reps[idx.val]'idx.isLt)
        · exact ⟨reps, by omega, hcov⟩
        · have hex : ∃ i : LabelType, ∀ idx : Fin reps.length, ¬ rel d i (reps[idx.val]'idx.isLt) := by
            by_contra hall
            apply hcov
            intro i
            by_contra hni
            exact hall ⟨i, fun idx hrel => hni ⟨idx, hrel⟩⟩
          rcases hex with ⟨i0, hi0⟩
          refine ih (i0 :: reps) (by simp; omega) ?_
          intro a b hab
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => exact absurd rfl hab
            | succ b' => exact hi0 b'
          | succ a' =>
            cases b using Fin.cases with
            | zero => exact fun h => hi0 a' (hrel_symm h)
            | succ b' => exact hpair a' b' (fun h => hab (congrArg Fin.succ h))
    exact hstep (pow2 d + 1) [] (by simp) (fun a => Fin.elim0 a)
  -- Step 5: Construct an injection code : LabelType → (∀ d, Fin (pow2 d)) and diagonalize.
  let reps : ∀ d : Nat, List LabelType := fun d => Classical.choose (hcover d)
  have hreps_len : ∀ d, (reps d).length ≤ pow2 d := fun d => (Classical.choose_spec (hcover d)).1
  have hreps_cov : ∀ d (i : LabelType), ∃ idx : Fin (reps d).length, rel d i ((reps d)[idx.val]'idx.isLt) :=
    fun d => (Classical.choose_spec (hcover d)).2
  let code : LabelType → (∀ d : Nat, Fin (pow2 d)) := fun i d =>
    let idx := Classical.choose (hreps_cov d i)
    ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (hreps_len d)⟩
  have hcode_inj : ∀ i j : LabelType, code i = code j → i = j := by
    intro i j hcij
    by_contra hij
    rcases hrel_sep hij with ⟨d, hnd⟩
    have hd : (code i d).val = (code j d).val := congrArg (fun f => (f d).val) hcij
    let idxi := Classical.choose (hreps_cov d i)
    let idxj := Classical.choose (hreps_cov d j)
    have hidx : idxi = idxj := Fin.ext hd
    have hi : rel d i ((reps d)[idxi.val]'idxi.isLt) := Classical.choose_spec (hreps_cov d i)
    have hj : rel d j ((reps d)[idxj.val]'idxj.isLt) := Classical.choose_spec (hreps_cov d j)
    rw [← hidx] at hj
    exact hnd (hrel_trans hi (hrel_symm hj))
  -- Cantor diagonalization on LabelType = (∀ d, Fin (pow2 d)) → Bool.
  let _ : ∀ c, Decidable (∃ i : LabelType, code i = c) := fun _ => Classical.propDecidable _
  let diag : LabelType := fun c =>
    if h : ∃ i : LabelType, code i = c then !(Classical.choose h c) else false
  have hdiag_ex : ∃ i : LabelType, code i = code diag := ⟨diag, rfl⟩
  have hch : Classical.choose hdiag_ex = diag := hcode_inj _ _ (Classical.choose_spec hdiag_ex)
  have hcontra : diag (code diag) = !(diag (code diag)) := by
    have h1 : diag (code diag) = !(Classical.choose hdiag_ex (code diag)) := dif_pos hdiag_ex
    rw [hch] at h1
    exact h1
  cases hb : diag (code diag) <;> rw [hb] at hcontra <;> cases hcontra

/-! ### Part 5: Pointed Connected Atomic Site Contrasts -/

private def indiscreteBoolCat : SmallCat where
  Ob := Bool
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

private def indiscreteBoolPoint : AtomicPoint indiscreteBoolCat where
  obj := fun _ => Unit
  map := fun _ _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl
  nonempty := ⟨false, ⟨()⟩⟩
  cofiltered := fun _ _ => ⟨false, (), (), (), rfl, rfl⟩
  equalizer := fun _ _ _ _ => ⟨false, (), (), rfl, rfl⟩
  continuous := fun _ _ => ⟨(), rfl⟩

private def groupZ2Cat : SmallCat where
  Ob := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => Bool.xor g f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

private def groupZ2Point : AtomicPoint groupZ2Cat where
  obj := fun _ => Bool
  map := fun g x => Bool.xor g x
  map_id := fun x => by cases x <;> rfl
  map_comp := fun g f x => by cases g <;> cases f <;> cases x <;> rfl
  nonempty := ⟨(), ⟨false⟩⟩
  cofiltered := fun x y => ⟨(), x, y, false, by cases x <;> rfl, by cases y <;> rfl⟩
  equalizer := fun f g x h => by
    have hfg : f = g := by cases f <;> cases g <;> cases x <;> simp_all <;> rfl
    subst hfg
    exact ⟨(), false, x, rfl, by cases x <;> rfl⟩
  continuous := fun f y => ⟨Bool.xor f y, by cases f <;> cases y <;> rfl⟩

end OMA.P_mo_134093

open OMA.S_mo_134093 in
theorem OMA.solution : type_of% @OMA.S_mo_134093.main :=
  ⟨⟨OMA.P_mo_134093.branchSite OMA.P_mo_134093.LabelType,
    OMA.P_mo_134093.branchSite_connected OMA.P_mo_134093.LabelType,
    OMA.P_mo_134093.branchSite_rightOre OMA.P_mo_134093.LabelType,
    OMA.P_mo_134093.branchSite_two_objects (fun _ => false),
    OMA.P_mo_134093.branchSite_pointless⟩,
   ⟨OMA.P_mo_134093.indiscreteBoolCat,
    ⟨⟨false⟩, fun _ _ => ⟨false, ⟨()⟩, ⟨()⟩⟩⟩,
    fun _ _ => ⟨false, (), (), rfl⟩,
    ⟨false, true, Bool.false_ne_true⟩,
    ⟨OMA.P_mo_134093.indiscreteBoolPoint⟩⟩,
   ⟨OMA.P_mo_134093.groupZ2Cat,
    ⟨⟨()⟩, fun _ _ => ⟨(), ⟨false⟩, ⟨false⟩⟩⟩,
    fun f g => ⟨(), f, g, by cases f <;> cases g <;> rfl⟩,
    ⟨(), true, fun h => Bool.noConfusion h⟩,
    ⟨OMA.P_mo_134093.groupZ2Point⟩⟩⟩
