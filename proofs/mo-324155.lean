import OMAStatements.S_mo_324155

/-!
# Proof of MathOverflow 324155: Madsen–Tillmann Spectrum `MTE` of the Freed–Hopkins Group `E`

All helper definitions and lemmas are marked `private` and are reachable from `OMA.solution`.
-/

namespace OMA.S_mo_324155_Proof

open OMA.S_mo_324155

/-! ### Part 1: Group-Theoretic Structure of the Freed–Hopkins Group `E(d)` -/

private theorem part1_ses_Z2 (S : OrthSystem) (d : Nat) :
    IsShortExact (inclZ2_FH S d) (projO_FH S d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h2 : inclZ2Z4.toFun a = inclZ2Z4.toFun b :=
      congrArg (fun p => p.1.2) hab
    cases a <;> cases b <;> first | rfl | cases h2
  · intro A
    cases hdet : (S.det d).toFun A
    · exact ⟨⟨(A, .e0), by rw [hdet]; rfl⟩, rfl⟩
    · exact ⟨⟨(A, .e1), by rw [hdet]; rfl⟩, rfl⟩
  · intro p
    constructor
    · intro hp1
      change p.1.1 = (S.O d).one at hp1
      have hsq : sqZ4.toFun p.1.2 = false := by
        rw [← p.2, hp1, (S.det d).map_one]
        rfl
      cases hj : p.1.2 with
      | e0 =>
        refine ⟨false, Subtype.ext (Prod.ext hp1.symm ?_)⟩
        exact hj.symm
      | e1 =>
        rw [hj] at hsq
        cases hsq
      | e2 =>
        refine ⟨true, Subtype.ext (Prod.ext hp1.symm ?_)⟩
        exact hj.symm
      | e3 =>
        rw [hj] at hsq
        cases hsq
    · rintro ⟨b, rfl⟩
      rfl

private theorem part1_ses_SO (S : OrthSystem) (d : Nat) (hd : d ≥ 1) :
    IsShortExact (inclSO_FH S d) (projZ4_FH S d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (congrArg (fun p => p.1.1) hab)
  · intro j
    cases d with
    | zero => omega
    | succ m =>
      refine ⟨⟨(S.blockDiag m (S.O m).one (sqZ4.toFun j), j), ?_⟩, rfl⟩
      rw [S.blockDiag_det, (S.det m).map_one]
      cases sqZ4.toFun j <;> rfl
  · intro p
    constructor
    · intro hp2
      change p.1.2 = Z4.one at hp2
      have hdet : (S.det d).toFun p.1.1 = false := by
        rw [p.2, hp2]; rfl
      refine ⟨⟨p.1.1, hdet⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      exact hp2.symm
    · rintro ⟨a, rfl⟩
      rfl

private theorem part1_phi_inj (S : OrthSystem) (d : Nat) :
    IsInjective (phiFH S d) := by
  intro p q hpq
  have h1 : S.blockDiag d p.1.1 (sqZ4.toFun p.2) = S.blockDiag d q.1.1 (sqZ4.toFun q.2) :=
    congrArg (fun r => r.1.1) hpq
  have h2 : p.2 = q.2 := congrArg (fun r => r.1.2) hpq
  have hA : p.1.1 = q.1.1 := (S.blockDiag_inj d _ _ _ _ h1).1
  exact Prod.ext (Subtype.ext hA) h2

private theorem part1_rot_conj (S : OrthSystem) (d : Nat)
    (A : (SO S d).Carrier) (j : Z4.Carrier) :
    (FHGroup S (d + 2)).mul (rotFH S d)
      ((FHGroup S (d + 2)).mul ((stabFH S (d + 1)).toFun ((phiFH S d).toFun (A, j)))
        ((FHGroup S (d + 2)).inv (rotFH S d))) =
      (phiFH S (d + 1)).toFun ((stabSO S d).toFun A, j) := by
  apply Subtype.ext
  apply Prod.ext
  · exact S.rot_conj_blockDiag d A.1 (sqZ4.toFun j)
  · cases j <;> rfl

private theorem part1_group_structure (S : OrthSystem) (d : Nat) :
    IsShortExact (inclZ2_FH S d) (projO_FH S d) ∧
    (d ≥ 1 → IsShortExact (inclSO_FH S d) (projZ4_FH S d)) ∧
    IsInjective (phiFH S d) ∧
    (∀ (A : (SO S d).Carrier) (j : Z4.Carrier),
      (projO_FH S (d + 1)).toFun ((phiFH S d).toFun (A, j)) =
        S.blockDiag d ((inclSO S d).toFun A) (sqZ4.toFun j)) ∧
    (∀ (A : (SO S d).Carrier) (j : Z4.Carrier),
      (FHGroup S (d + 2)).mul (rotFH S d)
        ((FHGroup S (d + 2)).mul ((stabFH S (d + 1)).toFun ((phiFH S d).toFun (A, j)))
          ((FHGroup S (d + 2)).inv (rotFH S d))) =
        (phiFH S (d + 1)).toFun ((stabSO S d).toFun A, j)) :=
  ⟨part1_ses_Z2 S d, part1_ses_SO S d, part1_phi_inj S d,
   fun _ _ => rfl, part1_rot_conj S d⟩

/-! ### Part 2: Concrete Non-Vacuity Witness — Signed Permutation Orthogonal Groups `O_sp(d)` -/

private structure Perm (d : Nat) where
  f : Fin d → Fin d
  inv : Fin d → Fin d
  left_inv : ∀ i, inv (f i) = i
  right_inv : ∀ i, f (inv i) = i

private theorem perm_ext {d : Nat} {p q : Perm d} (h : ∀ i, p.f i = q.f i) : p = q := by
  cases p with | mk pf pinv pl pr =>
  cases q with | mk qf qinv ql qr =>
  have hf : pf = qf := funext h
  subst hf
  have hinv : pinv = qinv := funext fun i => by
    calc pinv i = pinv (pf (qinv i)) := by rw [qr]
      _ = qinv i := pl (qinv i)
  subst hinv
  rfl

private def permId (d : Nat) : Perm d where
  f i := i
  inv i := i
  left_inv _ := rfl
  right_inv _ := rfl

private def permComp {d : Nat} (p q : Perm d) : Perm d where
  f i := p.f (q.f i)
  inv i := q.inv (p.inv i)
  left_inv i := by rw [p.left_inv, q.left_inv]
  right_inv i := by rw [q.right_inv, p.right_inv]

private def permInv {d : Nat} (p : Perm d) : Perm d where
  f := p.inv
  inv := p.f
  left_inv := p.right_inv
  right_inv := p.left_inv

private def swapFn {d : Nat} (a b i : Fin d) : Fin d :=
  if i = a then b else if i = b then a else i

private theorem swapFn_invol {d : Nat} (a b i : Fin d) :
    swapFn a b (swapFn a b i) = i := by
  unfold swapFn
  refine dite (i = a) (fun h1 => ?_) (fun h1 => ?_)
  · subst h1
    simp only [↓reduceIte]
    refine dite (b = i) (fun h2 => ?_) (fun h2 => ?_)
    · subst h2; simp only [↓reduceIte]
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    refine dite (i = b) (fun h2 => ?_) (fun h2 => ?_)
    · subst h2; simp only [↓reduceIte]
    · simp only [h2, ↓reduceIte, h1]

private def swapPerm {d : Nat} (a b : Fin d) : Perm d where
  f := swapFn a b
  inv := swapFn a b
  left_inv := swapFn_invol a b
  right_inv := swapFn_invol a b

private def adjSwap {d : Nat} (k : Nat) (hk : k + 1 < d) : Perm d :=
  swapPerm ⟨k, by omega⟩ ⟨k + 1, hk⟩

/-- XOR sum over `Fin d`. -/
private def xorFin : ∀ {d : Nat}, (Fin d → Bool) → Bool
  | 0, _ => false
  | d + 1, g => xor (g ⟨d, Nat.lt_succ_self d⟩) (xorFin (fun i : Fin d => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩))

private theorem xor_comm' (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_self' (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem xor_false' (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem false_xor' (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem xorFin_congr {d : Nat} {g₁ g₂ : Fin d → Bool} (h : ∀ i, g₁ i = g₂ i) :
    xorFin g₁ = xorFin g₂ := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [xorFin]
    rw [h ⟨n, Nat.lt_succ_self n⟩]
    congr 1
    exact ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

private theorem xorFin_false {d : Nat} : xorFin (fun _ : Fin d => false) = false := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [xorFin, ih]; rfl

private theorem xorFin_xor {d : Nat} (g₁ g₂ : Fin d → Bool) :
    xorFin (fun i => xor (g₁ i) (g₂ i)) = xor (xorFin g₁) (xorFin g₂) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [xorFin]
    rw [ih]
    cases g₁ ⟨n, Nat.lt_succ_self n⟩ <;> cases g₂ ⟨n, Nat.lt_succ_self n⟩ <;>
    cases xorFin (fun i : Fin n => g₁ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;>
    cases xorFin (fun i : Fin n => g₂ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) <;> rfl

private theorem xorFin_single {d : Nat} (a : Fin d) (v : Bool) :
    xorFin (fun i : Fin d => if i = a then v else false) = v := by
  induction d with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [xorFin]
    refine dite ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = a) (fun h => ?_) (fun h => ?_)
    · subst h
      simp only [↓reduceIte]
      have hrest : xorFin (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then v else false) = false := by
        rw [xorFin_congr (g₂ := fun _ => false)]
        · exact xorFin_false
        · intro i
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have : i.1 = n := congrArg Fin.val heq
            omega
          simp only [hne, ↓reduceIte]
      rw [hrest, xor_false']
    · simp only [h, ↓reduceIte, false_xor']
      have ha : a.1 < n := by
        have := a.2
        have hne : a.1 ≠ n := fun heq => h (Fin.ext heq.symm)
        omega
      let a' : Fin n := ⟨a.1, ha⟩
      rw [xorFin_congr (g₂ := fun i : Fin n => if i = a' then v else false)]
      · exact ih a'
      · intro i
        refine dite (i = a') (fun hi => ?_) (fun hi => ?_)
        · subst hi
          have heq : (⟨a'.1, Nat.lt_succ_of_lt a'.2⟩ : Fin (n + 1)) = a := Fin.ext rfl
          simp only [heq, ↓reduceIte]
        · have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ a := fun heq =>
            hi (Fin.ext (show i.1 = a'.1 from congrArg (fun x : Fin (n + 1) => x.1) heq))
          simp only [hne, hi, ↓reduceIte]

private theorem xorFin_swap_last {n : Nat} (g : Fin (n + 1) → Bool) (a : Fin (n + 1)) :
    xorFin (fun i => g (swapFn a ⟨n, Nat.lt_succ_self n⟩ i)) = xorFin g := by
  refine dite (a = ⟨n, Nat.lt_succ_self n⟩) (fun ha => ?_) (fun ha => ?_)
  · subst ha
    apply xorFin_congr; intro i; unfold swapFn
    cases decEq i ⟨n, Nat.lt_succ_self n⟩ with | isTrue hi => simp only [hi, ↓reduceIte] | isFalse hi => simp only [hi, ↓reduceIte]
  · have hlt : a.1 < n := by
      have := a.2
      have hne : a.1 ≠ n := fun heq => ha (Fin.ext heq)
      omega
    let a' : Fin n := ⟨a.1, hlt⟩
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hdiff : ∀ i : Fin n,
        xor (g (swapFn a last ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
            (g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
        if i = a' then xor (g last) (g a) else false := by
      intro i
      refine dite (i = a') (fun hi => ?_) (fun hi => ?_)
      · subst hi
        have heq : (⟨a'.1, Nat.lt_succ_of_lt a'.2⟩ : Fin (n + 1)) = a := Fin.ext rfl
        simp only [↓reduceIte, heq, swapFn]
      · have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ a := fun heq =>
          hi (Fin.ext (show i.1 = a'.1 from congrArg (fun x : Fin (n + 1) => x.1) heq))
        have hne2 : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ last := by
          intro heq
          have : i.1 = n := congrArg Fin.val heq
          omega
        simp only [hi, ↓reduceIte, swapFn, hne, hne2]
        exact xor_self' _
    have hsum :
        xor (xorFin (fun i : Fin n => g (swapFn a last ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))
            (xorFin (fun i : Fin n => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
        xor (g last) (g a) := by
      rw [← xorFin_xor, xorFin_congr hdiff, xorFin_single]
    simp only [xorFin]
    have htop : swapFn a last last = a := by
      unfold swapFn
      have hne : last ≠ a := fun h => ha h.symm
      simp only [hne, ↓reduceIte]
    rw [htop]
    have hcancel : ∀ x y z w : Bool, xor z w = xor y x → xor x z = xor y w := by
      intro x y z w h
      cases x <;> cases y <;> cases z <;> cases w <;> first | rfl | cases h
    exact hcancel (g a) (g last) _ _ hsum

/-- Restrict a permutation of `Fin (n + 1)` that fixes `last` to `Fin n`. -/
private def restrictPerm {n : Nat} (p : Perm (n + 1))
    (hfix : p.f ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩) : Perm n where
  f i := ⟨(p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1, by
    have hlt := (p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).2
    have hne : (p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 ≠ n := by
      intro heq
      have h1 : p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = p.f ⟨n, Nat.lt_succ_self n⟩ := by
        rw [hfix]; exact Fin.ext heq
      have h2 := congrArg p.inv h1
      rw [p.left_inv, p.left_inv] at h2
      have : i.1 = n := congrArg Fin.val h2
      omega
    omega⟩
  inv i := ⟨(p.inv ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1, by
    have hlt := (p.inv ⟨i.1, Nat.lt_succ_of_lt i.2⟩).2
    have hne : (p.inv ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 ≠ n := by
      intro heq
      have h1 : p.inv ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
      have h2 := congrArg p.f h1
      rw [p.right_inv, hfix] at h2
      have : i.1 = n := congrArg Fin.val h2
      omega
    omega⟩
  left_inv i := by
    apply Fin.ext
    show (p.inv (p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1 = i.1
    rw [p.left_inv]
  right_inv i := by
    apply Fin.ext
    show (p.f (p.inv ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).1 = i.1
    rw [p.right_inv]

private theorem xorFin_perm {d : Nat} (p : Perm d) (g : Fin d → Bool) :
    xorFin (fun i => g (p.f i)) = xorFin g := by
  induction d with
  | zero => rfl
  | succ n ih =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let a := p.f last
    let q := permComp (swapPerm a last) p
    have hqfix : q.f last = last := by
      show swapFn a last a = last
      unfold swapFn
      simp only [↓reduceIte]
    have hstep1 : xorFin (fun i => g (p.f i)) =
        xorFin (fun i => (fun j => g (swapFn a last j)) (q.f i)) := by
      apply xorFin_congr; intro i
      show g (p.f i) = g (swapFn a last (swapFn a last (p.f i)))
      rw [swapFn_invol]
    rw [hstep1]
    let g' := fun j => g (swapFn a last j)
    have hq_step : xorFin (fun i => g' (q.f i)) = xorFin g' := by
      simp only [xorFin]
      rw [hqfix]
      congr 1
      let r := restrictPerm q hqfix
      have hcongr : ∀ i : Fin n,
          g' (q.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
          (fun j : Fin n => g' ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (r.f i) := by
        intro i; rfl
      rw [xorFin_congr hcongr]
      exact ih r (fun j : Fin n => g' ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    rw [hq_step]
    exact xorFin_swap_last g a

/-- Inversion parity of a permutation `p : Perm d`. -/
private def invPair {d : Nat} (f : Fin d → Fin d) (i j : Fin d) : Bool :=
  decide (i.1 < j.1 ∧ (f j).1 < (f i).1)

private def invParity {d : Nat} (p : Perm d) : Bool :=
  xorFin (fun i : Fin d => xorFin (fun j : Fin d => invPair p.f i j))

private theorem invParity_id (d : Nat) : invParity (permId d) = false := by
  unfold invParity
  rw [xorFin_congr (g₂ := fun _ => false)]
  · exact xorFin_false
  · intro i
    rw [xorFin_congr (g₂ := fun _ => false)]
    · exact xorFin_false
    · intro j
      unfold invPair permId
      simp only [decide_eq_false_iff_not]
      omega

private theorem invParity_adjSwap_comp {d : Nat} (k : Nat) (hk : k + 1 < d) (p : Perm d) :
    invParity (permComp (adjSwap k hk) p) = !(invParity p) := by
  let a : Fin d := ⟨k, by omega⟩
  let b : Fin d := ⟨k + 1, hk⟩
  let u : Fin d := p.inv a
  let v : Fin d := p.inv b
  have huv : u ≠ v := by
    intro h
    have h1 := congrArg p.f h
    rw [p.right_inv, p.right_inv] at h1
    have : k = k + 1 := congrArg Fin.val h1
    omega
  let i0 : Fin d := if u.1 < v.1 then u else v
  let j0 : Fin d := if u.1 < v.1 then v else u
  have hi0j0 : i0.1 < j0.1 := by
    refine dite (u.1 < v.1) (fun h => ?_) (fun h => ?_)
    · simp only [i0, j0, h, ↓reduceIte]
    · simp only [i0, j0, h, ↓reduceIte]
      have hne : u.1 ≠ v.1 := fun heq => huv (Fin.ext heq)
      omega
  have hpi0j0 : (p.f i0 = a ∧ p.f j0 = b) ∨ (p.f i0 = b ∧ p.f j0 = a) := by
    refine dite (u.1 < v.1) (fun h => ?_) (fun h => ?_)
    · left; simp only [i0, j0, h, ↓reduceIte, u, v, p.right_inv, and_self]
    · right; simp only [i0, j0, h, ↓reduceIte, u, v, p.right_inv, and_self]
  have hdiff : ∀ i j : Fin d,
      xor (invPair (permComp (adjSwap k hk) p).f i j) (invPair p.f i j) =
      if i = i0 then (if j = j0 then true else false) else false := by
    intro i j
    have hswap : ∀ x : Fin d, (permComp (adjSwap k hk) p).f x = swapFn a b (p.f x) :=
      fun _ => rfl
    refine dite (i = i0 ∧ j = j0) (fun hij => ?_) (fun hij => ?_)
    · rcases hij with ⟨rfl, rfl⟩
      simp only [↓reduceIte, invPair, hswap]
      rcases hpi0j0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        have hs1 : swapFn a b a = b := by unfold swapFn; simp only [↓reduceIte]
        have hs2 : swapFn a b b = a := by
          unfold swapFn
          have hne : b ≠ a := by intro heq; have hv : k + 1 = k := congrArg Fin.val heq; omega
          simp only [hne, ↓reduceIte]
        rw [hs1, hs2]
        have hlt1 : decide (i0.1 < j0.1 ∧ a.1 < b.1) = true :=
          decide_eq_true ⟨hi0j0, by show k < k + 1; omega⟩
        have hlt2 : decide (i0.1 < j0.1 ∧ b.1 < a.1) = false :=
          decide_eq_false (by intro h; have : k + 1 < k := h.2; omega)
        rw [hlt1, hlt2]; rfl
      · rw [h1, h2]
        have hs1 : swapFn a b b = a := by
          unfold swapFn
          have hne : b ≠ a := by intro heq; have hv : k + 1 = k := congrArg Fin.val heq; omega
          simp only [hne, ↓reduceIte]
        have hs2 : swapFn a b a = b := by unfold swapFn; simp only [↓reduceIte]
        rw [hs1, hs2]
        have hlt1 : decide (i0.1 < j0.1 ∧ a.1 < b.1) = true :=
          decide_eq_true ⟨hi0j0, by show k < k + 1; omega⟩
        have hlt2 : decide (i0.1 < j0.1 ∧ b.1 < a.1) = false :=
          decide_eq_false (by intro h; have : k + 1 < k := h.2; omega)
        rw [hlt1, hlt2]; rfl
    · have hrhs : (if i = i0 then (if j = j0 then true else false) else false) = false := by
        refine dite (i = i0) (fun h1 => ?_) (fun h1 => ?_)
        · have h2 : j ≠ j0 := fun h2 => hij ⟨h1, h2⟩
          simp only [h1, h2, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
      rw [hrhs]
      have hsame : invPair (permComp (adjSwap k hk) p).f i j = invPair p.f i j := by
        unfold invPair
        rw [hswap, hswap]
        refine dite (i.1 < j.1) (fun hlt => ?_) (fun hlt => ?_)
        · have hne : p.f i ≠ p.f j := by
            intro heq
            have := congrArg p.inv heq
            rw [p.left_inv, p.left_inv] at this
            have : i.1 = j.1 := congrArg Fin.val this
            omega
          have hnotpair : ¬ ((p.f i = a ∧ p.f j = b) ∨ (p.f i = b ∧ p.f j = a)) := by
            intro hor
            apply hij
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hi' : i = u := by rw [← p.left_inv i, h1]
              have hj' : j = v := by rw [← p.left_inv j, h2]
              have huv' : u.1 < v.1 := by rw [← hi', ← hj']; exact hlt
              exact ⟨by simp only [i0, huv', ↓reduceIte, hi'], by simp only [j0, huv', ↓reduceIte, hj']⟩
            · have hi' : i = v := by rw [← p.left_inv i, h1]
              have hj' : j = u := by rw [← p.left_inv j, h2]
              have huv' : ¬ (u.1 < v.1) := by rw [← hi', ← hj']; omega
              exact ⟨by simp only [i0, huv', ↓reduceIte, hi'], by simp only [j0, huv', ↓reduceIte, hj']⟩
          have hord : (swapFn a b (p.f j)).1 < (swapFn a b (p.f i)).1 ↔ (p.f j).1 < (p.f i).1 := by
            have hswVal : ∀ x : Fin d,
                (swapFn a b x).1 = if x.1 = k then k + 1 else if x.1 = k + 1 then k else x.1 := by
              intro x
              unfold swapFn
              refine dite (x = a) (fun h1 => ?_) (fun h1 => ?_)
              · subst h1
                rw [if_pos rfl]
                change k + 1 = if k = k then k + 1 else if k = k + 1 then k else k
                rw [if_pos rfl]
              · have h1v : x.1 ≠ k := fun heq => h1 (Fin.ext heq)
                refine dite (x = b) (fun h2 => ?_) (fun h2 => ?_)
                · subst h2
                  rw [if_neg h1, if_pos rfl]
                  change k = if k + 1 = k then k + 1 else if k + 1 = k + 1 then k else k + 1
                  have hk1 : k + 1 ≠ k := by omega
                  rw [if_neg hk1, if_pos rfl]
                · have h2v : x.1 ≠ k + 1 := fun heq => h2 (Fin.ext heq)
                  simp only [h1, h2, h1v, h2v, ↓reduceIte]
            rw [hswVal (p.f j), hswVal (p.f i)]
            have hnev : (p.f i).1 ≠ (p.f j).1 := fun h => hne (Fin.ext h)
            have hnp1 : ¬ ((p.f i).1 = k ∧ (p.f j).1 = k + 1) :=
              fun ⟨h1, h2⟩ => hnotpair (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
            have hnp2 : ¬ ((p.f i).1 = k + 1 ∧ (p.f j).1 = k) :=
              fun ⟨h1, h2⟩ => hnotpair (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
            split <;> split <;> try split
            all_goals try split
            all_goals omega
          simp only [hlt, true_and, decide_eq_decide]
          exact hord
        · simp only [hlt, false_and, decide_false]
      rw [hsame, xor_self']
  have hxor : xor (invParity (permComp (adjSwap k hk) p)) (invParity p) = true := by
    unfold invParity
    rw [← xorFin_xor]
    have h1 : ∀ i : Fin d,
        xor (xorFin (fun j => invPair (permComp (adjSwap k hk) p).f i j))
            (xorFin (fun j => invPair p.f i j)) =
        if i = i0 then true else false := by
      intro i
      rw [← xorFin_xor, xorFin_congr (hdiff i)]
      refine dite (i = i0) (fun hi => ?_) (fun hi => ?_)
      · simp only [hi, ↓reduceIte, xorFin_single]
      · simp only [hi, ↓reduceIte, xorFin_false]
    rw [xorFin_congr h1, xorFin_single]
  cases hL : invParity (permComp (adjSwap k hk) p) <;>
  cases hR : invParity p <;>
  rw [hL, hR] at hxor <;>
  first | rfl | cases hxor

/-- Embed a permutation of `Fin n` into `Fin (n + 1)` fixing `last`. -/
private def liftPerm {n : Nat} (p : Perm n) : Perm (n + 1) where
  f i := if h : i.1 < n then ⟨(p.f ⟨i.1, h⟩).1, Nat.lt_succ_of_lt (p.f ⟨i.1, h⟩).2⟩ else ⟨n, Nat.lt_succ_self n⟩
  inv i := if h : i.1 < n then ⟨(p.inv ⟨i.1, h⟩).1, Nat.lt_succ_of_lt (p.inv ⟨i.1, h⟩).2⟩ else ⟨n, Nat.lt_succ_self n⟩
  left_inv i := by
    refine dite (i.1 < n) (fun h => ?_) (fun h => ?_)
    · have hlt : (p.f ⟨i.1, h⟩).1 < n := (p.f ⟨i.1, h⟩).2
      simp only [h, ↓reduceDIte, hlt]
      apply Fin.ext
      show (p.inv (p.f ⟨i.1, h⟩)).1 = i.1
      rw [p.left_inv]
    · have hi : i.1 = n := by have := i.2; omega
      have hnot : ¬ n < n := Nat.lt_irrefl n
      simp only [h, ↓reduceDIte, hnot]
      exact Fin.ext hi.symm
  right_inv i := by
    refine dite (i.1 < n) (fun h => ?_) (fun h => ?_)
    · have hlt : (p.inv ⟨i.1, h⟩).1 < n := (p.inv ⟨i.1, h⟩).2
      simp only [h, ↓reduceDIte, hlt]
      apply Fin.ext
      show (p.f (p.inv ⟨i.1, h⟩)).1 = i.1
      rw [p.right_inv]
    · have hi : i.1 = n := by have := i.2; omega
      have hnot : ¬ n < n := Nat.lt_irrefl n
      simp only [h, ↓reduceDIte, hnot]
      exact Fin.ext hi.symm

/-- Every permutation `p : Perm d` is generated by adjacent transpositions: any predicate
holding on `permId d` and closed under left composition by `adjSwap` holds for all `p`. -/
private theorem perm_adj_ind {d : Nat} (P : Perm d → Prop)
    (hid : P (permId d))
    (hstep : ∀ (k : Nat) (hk : k + 1 < d) (p : Perm d), P p → P (permComp (adjSwap k hk) p)) :
    ∀ p : Perm d, P p := by
  induction d with
  | zero =>
    intro p
    have heq : p = permId 0 := perm_ext (fun i => Fin.elim0 i)
    rw [heq]; exact hid
  | succ n ih =>
    -- First show: if `p.f last = last`, then `P p` by lifting IH on `n`
    have hfix_case : ∀ (q : Perm (n + 1)), q.f ⟨n, Nat.lt_succ_self n⟩ = ⟨n, Nat.lt_succ_self n⟩ → P q := by
      intro q hq
      have hlift : ∀ r : Perm n, P (liftPerm r) := by
        apply ih (fun r => P (liftPerm r))
        · have heq : liftPerm (permId n) = permId (n + 1) := perm_ext fun i => by
            unfold liftPerm permId
            refine dite (i.1 < n) (fun h => ?_) (fun h => ?_)
            · simp only [h, ↓reduceDIte]
            · simp only [h, ↓reduceDIte]; apply Fin.ext; show n = i.1; have hi2 := i.2; omega
          rw [heq]; exact hid
        · intro k hk r hr
          have hcomp : liftPerm (permComp (adjSwap k hk) r) =
              permComp (adjSwap k (Nat.lt_succ_of_lt hk)) (liftPerm r) := perm_ext fun i => by
            apply Fin.ext
            let ak : Fin n := ⟨k, by omega⟩
            let bk : Fin n := ⟨k + 1, hk⟩
            let ak' : Fin (n + 1) := ⟨k, by omega⟩
            let bk' : Fin (n + 1) := ⟨k + 1, Nat.lt_succ_of_lt hk⟩
            unfold liftPerm permComp adjSwap swapPerm swapFn
            refine dite (i.1 < n) (fun h => ?_) (fun h => ?_)
            · simp only [h, ↓reduceDIte]
              let y : Fin n := r.f ⟨i.1, h⟩
              let y' : Fin (n + 1) := ⟨y.1, Nat.lt_succ_of_lt y.2⟩
              change (if y = ak then bk else if y = bk then ak else y).1 =
                     (if y' = ak' then bk' else if y' = bk' then ak' else y').1
              refine dite (y.1 = k) (fun h1 => ?_) (fun h1 => ?_)
              · have hy1 : y = ak := Fin.ext h1
                have hy1' : y' = ak' := Fin.ext h1
                simp only [hy1, hy1', ↓reduceIte, bk, bk']
              · have hy1 : y ≠ ak := fun heq => h1 (congrArg Fin.val heq)
                have hy1' : y' ≠ ak' := fun heq => h1 (congrArg Fin.val heq)
                refine dite (y.1 = k + 1) (fun h2 => ?_) (fun h2 => ?_)
                · have hy2 : y = bk := Fin.ext h2
                  have hy2' : y' = bk' := Fin.ext h2
                  rw [if_neg hy1, if_pos hy2, if_neg hy1', if_pos hy2']
                · have hy2 : y ≠ bk := fun heq => h2 (congrArg Fin.val heq)
                  have hy2' : y' ≠ bk' := fun heq => h2 (congrArg Fin.val heq)
                  simp only [hy1, hy1', hy2, hy2', ↓reduceIte, y']
            · simp only [h, ↓reduceDIte]
              have h1 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ak' := by
                intro heq; have hv : n = k := congrArg Fin.val heq; omega
              have h2 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ bk' := by
                intro heq; have hv : n = k + 1 := congrArg Fin.val heq; omega
              change n = (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ak' then bk'
                          else if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = bk' then ak'
                          else ⟨n, Nat.lt_succ_self n⟩).1
              simp only [h1, h2, ↓reduceIte]
          rw [hcomp]
          exact hstep k (Nat.lt_succ_of_lt hk) (liftPerm r) hr
      have heq : q = liftPerm (restrictPerm q hq) := perm_ext fun i => by
        unfold liftPerm restrictPerm
        refine dite (i.1 < n) (fun h => ?_) (fun h => ?_)
        · simp only [h, ↓reduceDIte]
        · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := by
            apply Fin.ext; show i.1 = n; have hi2 := i.2; omega
          rw [hi, hq]
          simp only [Nat.lt_irrefl, ↓reduceDIte]
      rw [heq]
      exact hlift (restrictPerm q hq)
    -- Now prove by induction on `m = n - (p.f last).1` that `P p`
    suffices hgen : ∀ (m : Nat) (p : Perm (n + 1)), n - (p.f ⟨n, Nat.lt_succ_self n⟩).1 = m → P p by
      intro p; exact hgen (n - (p.f ⟨n, Nat.lt_succ_self n⟩).1) p rfl
    intro m
    induction m with
    | zero =>
      intro p hm
      apply hfix_case p
      apply Fin.ext; show (p.f ⟨n, Nat.lt_succ_self n⟩).1 = n; have hp2 := (p.f ⟨n, Nat.lt_succ_self n⟩).2; omega
    | succ m' ihm =>
      intro p hm
      let k := (p.f ⟨n, Nat.lt_succ_self n⟩).1
      have hk : k + 1 < n + 1 := by have := (p.f ⟨n, Nat.lt_succ_self n⟩).2; omega
      let q := permComp (adjSwap k hk) p
      have hqval : (q.f ⟨n, Nat.lt_succ_self n⟩).1 = k + 1 := by
        show (swapFn ⟨k, by omega⟩ ⟨k + 1, hk⟩ (p.f ⟨n, Nat.lt_succ_self n⟩)).1 = k + 1
        unfold swapFn
        have heq : p.f ⟨n, Nat.lt_succ_self n⟩ = ⟨k, by omega⟩ := Fin.ext rfl
        simp only [heq, ↓reduceIte]
      have hq : P q := ihm q (by rw [hqval]; omega)
      have hp : p = permComp (adjSwap k hk) q := perm_ext fun i => by
        show p.f i = swapFn ⟨k, by omega⟩ ⟨k + 1, hk⟩ (swapFn ⟨k, by omega⟩ ⟨k + 1, hk⟩ (p.f i))
        rw [swapFn_invol]
      rw [hp]
      exact hstep k hk q hq

private theorem invParity_comp {d : Nat} (p q : Perm d) :
    invParity (permComp p q) = xor (invParity p) (invParity q) := by
  have hP : ∀ r : Perm d, invParity (permComp r q) = xor (invParity r) (invParity q) := by
    apply perm_adj_ind (fun r => invParity (permComp r q) = xor (invParity r) (invParity q))
    · have h1 : permComp (permId d) q = q := perm_ext (fun _ => rfl)
      rw [h1, invParity_id, false_xor']
    · intro k hk r hr
      have hassoc : permComp (permComp (adjSwap k hk) r) q =
          permComp (adjSwap k hk) (permComp r q) := perm_ext (fun _ => rfl)
      rw [hassoc, invParity_adjSwap_comp, invParity_adjSwap_comp, hr]
      cases invParity r <;> cases invParity q <;> rfl
  exact hP p

private theorem invParity_inv {d : Nat} (p : Perm d) : invParity (permInv p) = invParity p := by
  have h := invParity_comp (permInv p) p
  have h1 : permComp (permInv p) p = permId d := perm_ext p.left_inv
  rw [h1, invParity_id] at h
  cases hA : invParity (permInv p) <;> cases hB : invParity p <;>
  rw [hA, hB] at h <;> first | rfl | cases h

private theorem invParity_lift {n : Nat} (p : Perm n) : invParity (liftPerm p) = invParity p := by
  show xor (xorFin (fun j : Fin (n + 1) => invPair (liftPerm p).f ⟨n, Nat.lt_succ_self n⟩ j))
           (xorFin (fun i : Fin n => xorFin (fun j : Fin (n + 1) =>
             invPair (liftPerm p).f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j))) =
       xorFin (fun i : Fin n => xorFin (fun j : Fin n => invPair p.f i j))
  have htop : xorFin (fun j : Fin (n + 1) => invPair (liftPerm p).f ⟨n, Nat.lt_succ_self n⟩ j) = false := by
    rw [xorFin_congr (g₂ := fun _ => false)]
    · exact xorFin_false
    · intro j; unfold invPair; simp only [decide_eq_false_iff_not]; omega
  rw [htop, false_xor']
  apply xorFin_congr; intro i
  show xor (invPair (liftPerm p).f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨n, Nat.lt_succ_self n⟩)
           (xorFin (fun j : Fin n =>
             invPair (liftPerm p).f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) =
       xorFin (fun j : Fin n => invPair p.f i j)
  have hright : invPair (liftPerm p).f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨n, Nat.lt_succ_self n⟩ = false := by
    unfold invPair liftPerm
    have hnot : ¬ n < n := Nat.lt_irrefl n
    simp only [i.2, hnot, ↓reduceDIte, decide_eq_false_iff_not]
    have hlt := (p.f i).2
    omega
  rw [hright, false_xor']
  apply xorFin_congr; intro j
  unfold invPair liftPerm
  simp only [i.2, j.2, ↓reduceDIte]

/-- Signed permutation orthogonal group `O_sp(d) = {±1}^d ⋊ S_d`. -/
private structure SignedPerm (d : Nat) where
  p : Perm d
  sgn : Fin d → Bool

private theorem signedPerm_ext {d : Nat} {a b : SignedPerm d}
    (hp : ∀ i, a.p.f i = b.p.f i) (hs : ∀ i, a.sgn i = b.sgn i) : a = b := by
  cases a; cases b
  have h1 : _ = _ := perm_ext hp
  have h2 : _ = _ := funext hs
  subst h1; subst h2; rfl

private def spGrp (d : Nat) : Grp where
  Carrier := SignedPerm d
  mul a b := ⟨permComp a.p b.p, fun i => xor (b.sgn i) (a.sgn (b.p.f i))⟩
  one := ⟨permId d, fun _ => false⟩
  inv a := ⟨permInv a.p, fun i => a.sgn (a.p.inv i)⟩
  mul_assoc a b c := signedPerm_ext (fun _ => rfl) (fun i => by
    show xor (c.sgn i) (xor (b.sgn (c.p.f i)) (a.sgn (b.p.f (c.p.f i)))) =
         xor (xor (c.sgn i) (b.sgn (c.p.f i))) (a.sgn (b.p.f (c.p.f i)))
    exact (xor_assoc' _ _ _).symm)
  one_mul a := signedPerm_ext (fun _ => rfl) (fun i => xor_false' _)
  mul_one a := signedPerm_ext (fun _ => rfl) (fun i => false_xor' _)
  inv_mul a := signedPerm_ext (fun i => a.p.left_inv i) (fun i => by
    show xor (a.sgn i) (a.sgn (a.p.inv (a.p.f i))) = false
    rw [a.p.left_inv]; exact xor_self' _)
  mul_inv a := signedPerm_ext (fun i => a.p.right_inv i) (fun i => by
    show xor (a.sgn (a.p.inv i)) (a.sgn (a.p.inv i)) = false
    exact xor_self' _)

private def spDet (d : Nat) : GrpHom (spGrp d) Z2 where
  toFun a := xor (invParity a.p) (xorFin a.sgn)
  map_mul a b := by
    show xor (invParity (permComp a.p b.p)) (xorFin (fun i => xor (b.sgn i) (a.sgn (b.p.f i)))) =
         xor (xor (invParity a.p) (xorFin a.sgn)) (xor (invParity b.p) (xorFin b.sgn))
    rw [invParity_comp, xorFin_xor, xorFin_perm b.p a.sgn]
    cases invParity a.p <;> cases invParity b.p <;> cases xorFin a.sgn <;> cases xorFin b.sgn <;> rfl
  map_one := by
    show xor (invParity (permId d)) (xorFin (fun _ : Fin d => false)) = false
    rw [invParity_id, xorFin_false]; rfl
  map_inv a := by
    show xor (invParity (permInv a.p)) (xorFin (fun i => a.sgn ((permInv a.p).f i))) =
         xor (invParity a.p) (xorFin a.sgn)
    rw [invParity_inv, xorFin_perm (permInv a.p) a.sgn]

private def spBlockDiag (d : Nat) (a : SignedPerm d) (ε : Bool) : SignedPerm (d + 1) where
  p := liftPerm a.p
  sgn i := if h : i.1 < d then a.sgn ⟨i.1, h⟩ else ε

private def spStab (d : Nat) : GrpHom (spGrp d) (spGrp (d + 1)) where
  toFun a := spBlockDiag d a false
  map_mul a b := signedPerm_ext
    (fun i => by
      unfold spBlockDiag liftPerm spGrp permComp
      refine dite (i.1 < d) (fun h => ?_) (fun h => ?_)
      · have hlt : (b.p.f ⟨i.1, h⟩).1 < d := (b.p.f ⟨i.1, h⟩).2
        simp only [h, hlt, ↓reduceDIte]
      · have hnot : ¬ d < d := Nat.lt_irrefl d
        simp only [h, hnot, ↓reduceDIte])
    (fun i => by
      unfold spBlockDiag liftPerm spGrp
      refine dite (i.1 < d) (fun h => ?_) (fun h => ?_)
      · have hlt : (b.p.f ⟨i.1, h⟩).1 < d := (b.p.f ⟨i.1, h⟩).2
        simp only [h, hlt, ↓reduceDIte]
      · have hnot : ¬ d < d := Nat.lt_irrefl d
        simp only [h, hnot, ↓reduceDIte]; rfl)
  map_one := signedPerm_ext
    (fun i => by
      unfold spBlockDiag liftPerm spGrp permId
      refine dite (i.1 < d) (fun h => ?_) (fun h => ?_)
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]; apply Fin.ext; show d = i.1; have hi := i.2; omega)
    (fun i => by
      unfold spBlockDiag spGrp
      refine dite (i.1 < d) (fun h => by simp only [h, ↓reduceDIte]) (fun h => by simp only [h, ↓reduceDIte]))
  map_inv a := signedPerm_ext
    (fun i => by
      unfold spBlockDiag liftPerm spGrp permInv
      refine dite (i.1 < d) (fun h => by simp only [h, ↓reduceDIte]) (fun h => by simp only [h, ↓reduceDIte]))
    (fun i => by
      unfold spBlockDiag liftPerm spGrp
      refine dite (i.1 < d) (fun h => ?_) (fun h => ?_)
      · have hlt : (a.p.inv ⟨i.1, h⟩).1 < d := (a.p.inv ⟨i.1, h⟩).2
        simp only [h, hlt, ↓reduceDIte]
      · have hnot : ¬ d < d := Nat.lt_irrefl d
        simp only [h, hnot, ↓reduceDIte])

/-- The 90-degree rotation in the last two coordinates `(d, d+1)` in `SO_sp(d + 2)`:
swaps `e_d ↦ e_{d+1}` and `e_{d+1} ↦ -e_d` (parity `true`, sign sum `true`, so `det = false`). -/
private def spRot (d : Nat) : SignedPerm (d + 2) where
  p := adjSwap d (Nat.lt_succ_self (d + 1))
  sgn i := decide (i.1 = d + 1)

private def signedPermOrth : OrthSystem where
  O := spGrp
  det := spDet
  stab := spStab
  det_stab d a := by
    show xor (invParity (liftPerm a.p)) (xorFin (spBlockDiag d a false).sgn) =
         xor (invParity a.p) (xorFin a.sgn)
    rw [invParity_lift]
    congr 1
    simp only [xorFin, spBlockDiag, Nat.lt_irrefl, ↓reduceDIte, false_xor']
    apply xorFin_congr; intro i
    simp only [i.2, ↓reduceDIte]
  blockDiag := spBlockDiag
  blockDiag_false _ _ := rfl
  blockDiag_mul d a b ε₁ ε₂ := signedPerm_ext
    (fun i => by
      unfold spBlockDiag liftPerm spGrp permComp
      refine dite (i.1 < d) (fun h => ?_) (fun h => ?_)
      · have hlt : (b.p.f ⟨i.1, h⟩).1 < d := (b.p.f ⟨i.1, h⟩).2
        simp only [h, hlt, ↓reduceDIte]
      · have hnot : ¬ d < d := Nat.lt_irrefl d
        simp only [h, hnot, ↓reduceDIte])
    (fun i => by
      unfold spBlockDiag liftPerm spGrp
      refine dite (i.1 < d) (fun h => ?_) (fun h => ?_)
      · have hlt : (b.p.f ⟨i.1, h⟩).1 < d := (b.p.f ⟨i.1, h⟩).2
        simp only [h, hlt, ↓reduceDIte]
      · have hnot : ¬ d < d := Nat.lt_irrefl d
        simp only [h, hnot, ↓reduceDIte]
        exact xor_comm' _ _)
  blockDiag_one d := (spStab d).map_one
  blockDiag_inv d a ε := signedPerm_ext
    (fun i => by
      unfold spBlockDiag liftPerm spGrp permInv
      refine dite (i.1 < d) (fun h => by simp only [h, ↓reduceDIte]) (fun h => by simp only [h, ↓reduceDIte]))
    (fun i => by
      unfold spBlockDiag liftPerm spGrp
      refine dite (i.1 < d) (fun h => ?_) (fun h => ?_)
      · have hlt : (a.p.inv ⟨i.1, h⟩).1 < d := (a.p.inv ⟨i.1, h⟩).2
        simp only [h, hlt, ↓reduceDIte]
      · have hnot : ¬ d < d := Nat.lt_irrefl d
        simp only [h, hnot, ↓reduceDIte]; rfl)
  blockDiag_det d a ε := by
    show xor (invParity (liftPerm a.p)) (xorFin (spBlockDiag d a ε).sgn) =
         xor (xor (invParity a.p) (xorFin a.sgn)) ε
    rw [invParity_lift]
    simp only [xorFin, spBlockDiag, Nat.lt_irrefl, ↓reduceDIte]
    have hrest : xorFin (fun i : Fin d => if h : i.1 < d then a.sgn ⟨i.1, h⟩ else ε) = xorFin a.sgn :=
      xorFin_congr (fun i => by simp only [i.2, ↓reduceDIte])
    rw [hrest]
    cases invParity a.p <;> cases xorFin a.sgn <;> cases ε <;> rfl
  blockDiag_inj d a b ε₁ ε₂ heq := by
    constructor
    · apply signedPerm_ext
      · intro i
        have hf : (spBlockDiag d a ε₁).p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ =
                  (spBlockDiag d b ε₂).p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ :=
          congrArg (fun x => x.p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) heq
        have hv : ((spBlockDiag d a ε₁).p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 =
                  ((spBlockDiag d b ε₂).p.f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 :=
          congrArg Fin.val hf
        simp only [spBlockDiag, liftPerm, i.2, ↓reduceDIte] at hv
        exact Fin.ext hv
      · intro i
        have hs := congrArg (fun x => x.sgn ⟨i.1, Nat.lt_succ_of_lt i.2⟩) heq
        simp only [spBlockDiag, i.2, ↓reduceDIte] at hs
        exact hs
    · have hs := congrArg (fun x => x.sgn ⟨d, Nat.lt_succ_self d⟩) heq
      simp only [spBlockDiag, Nat.lt_irrefl, ↓reduceDIte] at hs
      exact hs
  rot := spRot
  det_rot d := by
    show xor (invParity (adjSwap d (Nat.lt_succ_self (d + 1))))
             (xorFin (fun i : Fin (d + 2) => decide (i.1 = d + 1))) = false
    have hp : invParity (adjSwap d (Nat.lt_succ_self (d + 1))) = true := by
      have h := invParity_adjSwap_comp d (Nat.lt_succ_self (d + 1)) (permId (d + 2))
      have hc : permComp (adjSwap d (Nat.lt_succ_self (d + 1))) (permId (d + 2)) =
          adjSwap d (Nat.lt_succ_self (d + 1)) := perm_ext (fun _ => rfl)
      rw [hc, invParity_id] at h
      exact h
    have hs : xorFin (fun i : Fin (d + 2) => decide (i.1 = d + 1)) = true := by
      rw [xorFin_congr (g₂ := fun i : Fin (d + 2) => if i = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ then true else false)]
      · exact xorFin_single ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ true
      · intro i
        refine dite (i = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) (fun h => ?_) (fun h => ?_)
        · subst h; simp only [↓reduceIte, decide_true]
        · have hne : i.1 ≠ d + 1 := fun heq => h (Fin.ext heq)
          simp only [h, hne, ↓reduceIte, decide_false]
    rw [hp, hs]; rfl
  rot_conj_blockDiag d a ε := by
    let d0 : Fin (d + 2) := ⟨d, by omega⟩
    let d1 : Fin (d + 2) := ⟨d + 1, by omega⟩
    have hd01 : d0 ≠ d1 := by intro h; have hv := congrArg Fin.val h; dsimp only [d0, d1] at hv; omega
    have hd10 : d1 ≠ d0 := fun h => hd01 h.symm
    have hsw0 : swapFn d0 d1 d0 = d1 := by unfold swapFn; simp only [↓reduceIte]
    have hsw1 : swapFn d0 d1 d1 = d0 := by unfold swapFn; simp only [hd10, ↓reduceIte]
    have hfix0 : (liftPerm (liftPerm a.p)).f d0 = d0 := by
      unfold liftPerm
      have hdlt : d < d + 1 := Nat.lt_succ_self d
      simp only [d0, hdlt, Nat.lt_irrefl, ↓reduceDIte]
    have hfix1 : (liftPerm (liftPerm a.p)).f d1 = d1 := by
      unfold liftPerm
      simp only [d1, Nat.lt_irrefl, ↓reduceDIte]
    refine signedPerm_ext (fun i => ?_) (fun i => ?_)
    · show swapFn d0 d1 ((liftPerm (liftPerm a.p)).f (swapFn d0 d1 i)) =
           (liftPerm (liftPerm a.p)).f i
      refine dite (i.1 < d) (fun h1 => ?_) (fun h1 => ?_)
      · have hne0 : i ≠ d0 := fun h => by have hv := congrArg Fin.val h; dsimp only [d0] at hv; omega
        have hne1 : i ≠ d1 := fun h => by have hv := congrArg Fin.val h; dsimp only [d1] at hv; omega
        have hsw : swapFn d0 d1 i = i := by unfold swapFn; simp only [hne0, hne1, ↓reduceIte]
        rw [hsw]
        have hlt1 : i.1 < d + 1 := Nat.lt_succ_of_lt h1
        have hval : ((liftPerm (liftPerm a.p)).f i).1 = (a.p.f ⟨i.1, h1⟩).1 := by
          unfold liftPerm; simp only [hlt1, h1, ↓reduceDIte]
        have hlt2 : ((liftPerm (liftPerm a.p)).f i).1 < d := by rw [hval]; exact (a.p.f ⟨i.1, h1⟩).2
        have hne3 : (liftPerm (liftPerm a.p)).f i ≠ d0 := fun h => by
          have hv := congrArg Fin.val h; dsimp only [d0] at hv; omega
        have hne4 : (liftPerm (liftPerm a.p)).f i ≠ d1 := fun h => by
          have hv := congrArg Fin.val h; dsimp only [d1] at hv; omega
        unfold swapFn; simp only [hne3, hne4, ↓reduceIte]
      · refine dite (i.1 = d) (fun h2 => ?_) (fun h2 => ?_)
        · have hi : i = d0 := Fin.ext h2
          rw [hi, hsw0, hfix1, hsw1, hfix0]
        · have hi : i = d1 := by apply Fin.ext; show i.1 = d + 1; have hi2 := i.2; omega
          rw [hi, hsw1, hfix0, hsw0, hfix1]
    · show xor (xor (decide ((swapFn d0 d1 i).1 = d + 1))
                    ((spBlockDiag (d + 1) (spBlockDiag d a ε) false).sgn (swapFn d0 d1 i)))
               (decide (((liftPerm (liftPerm a.p)).f (swapFn d0 d1 i)).1 = d + 1)) =
           (spBlockDiag (d + 1) (spBlockDiag d a false) ε).sgn i
      refine dite (i.1 < d) (fun h1 => ?_) (fun h1 => ?_)
      · have hne0 : i ≠ d0 := fun h => by have hv := congrArg Fin.val h; dsimp only [d0] at hv; omega
        have hne1 : i ≠ d1 := fun h => by have hv := congrArg Fin.val h; dsimp only [d1] at hv; omega
        have hsw : swapFn d0 d1 i = i := by unfold swapFn; simp only [hne0, hne1, ↓reduceIte]
        rw [hsw]
        have hlt1 : i.1 < d + 1 := Nat.lt_succ_of_lt h1
        have hval : ((liftPerm (liftPerm a.p)).f i).1 = (a.p.f ⟨i.1, h1⟩).1 := by
          unfold liftPerm; simp only [hlt1, h1, ↓reduceDIte]
        have hlt2 : ((liftPerm (liftPerm a.p)).f i).1 < d := by rw [hval]; exact (a.p.f ⟨i.1, h1⟩).2
        have hne3 : i.1 ≠ d + 1 := by omega
        have hne4 : ((liftPerm (liftPerm a.p)).f i).1 ≠ d + 1 := by omega
        simp only [hne3, hne4, decide_false, false_xor', xor_false', spBlockDiag, hlt1, h1, ↓reduceDIte]
      · refine dite (i.1 = d) (fun h2 => ?_) (fun h2 => ?_)
        · have hi : i = d0 := Fin.ext h2
          rw [hi, hsw0, hfix1]
          have hd1 : d < d + 1 := Nat.lt_succ_self d
          simp only [d0, d1, decide_true, spBlockDiag, Nat.lt_irrefl, hd1, ↓reduceDIte]; rfl
        · have hi : i = d1 := by apply Fin.ext; show i.1 = d + 1; have hi2 := i.2; omega
          rw [hi, hsw1, hfix0]
          have hne' : d ≠ d + 1 := by omega
          have hd1 : d < d + 1 := Nat.lt_succ_self d
          simp only [d0, d1, hne', decide_false, xor_false', spBlockDiag, hd1, Nat.lt_irrefl, ↓reduceDIte]
          exact false_xor' _

/-! ### Part 3: Sequential Colimit Shift Bijectivity, Non-Abelian Five Lemma, and `BΦ` -/

private def seqColimUnshift (D : SeqGrpSys) : SeqColim (shiftSeqSys D) → SeqColim D :=
  Quot.lift
    (fun p => Quot.mk (SeqColimStep D) ⟨p.1 + 1, p.2⟩)
    (fun _ _ h => by
      cases h with
      | step d x =>
        exact Quot.sound (SeqColimStep.step (D := D) (d + 1) x))

private theorem seqColim_unshift_shift (D : SeqGrpSys) (x : SeqColim D) :
    seqColimUnshift D (seqColimShift D x) = x :=
  Quot.ind (β := fun z => seqColimUnshift D (seqColimShift D z) = z)
    (fun p => (Quot.sound (SeqColimStep.step (D := D) p.1 p.2)).symm) x

private theorem seqColim_shift_unshift (D : SeqGrpSys) (y : SeqColim (shiftSeqSys D)) :
    seqColimShift D (seqColimUnshift D y) = y :=
  Quot.ind (β := fun z => seqColimShift D (seqColimUnshift D z) = z)
    (fun p => (Quot.sound (SeqColimStep.step (D := shiftSeqSys D) p.1 p.2)).symm) y

private theorem part3a_seqColimShift_bij (D : SeqGrpSys) :
    (∀ x y, seqColimShift D x = seqColimShift D y → x = y) ∧
    (∀ y, ∃ x, seqColimShift D x = y) := by
  constructor
  · intro x y h
    calc x = seqColimUnshift D (seqColimShift D x) := (seqColim_unshift_shift D x).symm
      _ = seqColimUnshift D (seqColimShift D y) := congrArg (seqColimUnshift D) h
      _ = y := seqColim_unshift_shift D y
  · intro y
    exact ⟨seqColimUnshift D y, seqColim_shift_unshift D y⟩

private theorem grp_eq_of_inv_mul_eq_one (G : Grp) {a b : G.Carrier}
    (h : G.mul (G.inv a) b = G.one) : a = b := by
  calc a = G.mul a G.one := (G.mul_one a).symm
    _ = G.mul a (G.mul (G.inv a) b) := by rw [h]
    _ = G.mul (G.mul a (G.inv a)) b := (G.mul_assoc a (G.inv a) b).symm
    _ = G.mul G.one b := by rw [G.mul_inv]
    _ = b := G.one_mul b

private theorem part3b_five_lemma
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Grp}
    (a₁ : GrpHom A₁ A₂) (a₂ : GrpHom A₂ A₃) (a₃ : GrpHom A₃ A₄) (a₄ : GrpHom A₄ A₅)
    (b₁ : GrpHom B₁ B₂) (b₂ : GrpHom B₂ B₃) (b₃ : GrpHom B₃ B₄) (b₄ : GrpHom B₄ B₅)
    (g₁ : GrpHom A₁ B₁) (g₂ : GrpHom A₂ B₂) (g₃ : GrpHom A₃ B₃)
    (g₄ : GrpHom A₄ B₄) (g₅ : GrpHom A₅ B₅)
    (ha₁₂ : IsExactAt a₁ a₂) (ha₂₃ : IsExactAt a₂ a₃) (ha₃₄ : IsExactAt a₃ a₄)
    (hb₁₂ : IsExactAt b₁ b₂) (hb₂₃ : IsExactAt b₂ b₃) (hb₃₄ : IsExactAt b₃ b₄)
    (hc₁ : ∀ x, g₂.toFun (a₁.toFun x) = b₁.toFun (g₁.toFun x))
    (hc₂ : ∀ x, g₃.toFun (a₂.toFun x) = b₂.toFun (g₂.toFun x))
    (hc₃ : ∀ x, g₄.toFun (a₃.toFun x) = b₃.toFun (g₃.toFun x))
    (hc₄ : ∀ x, g₅.toFun (a₄.toFun x) = b₄.toFun (g₄.toFun x))
    (hg₁ : IsSurjective g₁) (hg₂ : IsGrpIso g₂) (hg₄ : IsGrpIso g₄) (hg₅ : IsInjective g₅) :
    IsGrpIso g₃ := by
  constructor
  · -- Injectivity of `g₃`
    intro x y hxy
    let z := A₃.mul (A₃.inv x) y
    have hz : g₃.toFun z = B₃.one := by
      show g₃.toFun (A₃.mul (A₃.inv x) y) = B₃.one
      rw [g₃.map_mul, g₃.map_inv, hxy, B₃.inv_mul]
    have ha3z : a₃.toFun z = A₄.one := by
      apply hg₄.1
      rw [hc₃, hz, b₃.map_one, g₄.map_one]
    rcases (ha₂₃ z).1 ha3z with ⟨u, hu⟩
    have hb2u : b₂.toFun (g₂.toFun u) = B₃.one := by
      rw [← hc₂, hu, hz]
    rcases (hb₁₂ (g₂.toFun u)).1 hb2u with ⟨v, hv⟩
    rcases hg₁ v with ⟨w, hw⟩
    have huw : a₁.toFun w = u := by
      apply hg₂.1
      rw [hc₁, hw, hv]
    have hz1 : z = A₃.one := by
      rw [← hu, ← huw]
      exact (ha₁₂ (a₁.toFun w)).2 ⟨w, rfl⟩
    exact grp_eq_of_inv_mul_eq_one A₃ hz1
  · -- Surjectivity of `g₃`
    intro y
    rcases hg₄.2 (b₃.toFun y) with ⟨x₄, hx₄⟩
    have ha4x4 : a₄.toFun x₄ = A₅.one := by
      apply hg₅
      rw [hc₄, hx₄, g₅.map_one]
      exact (hb₃₄ (b₃.toFun y)).2 ⟨y, rfl⟩
    rcases (ha₃₄ x₄).1 ha4x4 with ⟨x₃, hx₃⟩
    let d := B₃.mul (B₃.inv (g₃.toFun x₃)) y
    have hb3d : b₃.toFun d = B₄.one := by
      show b₃.toFun (B₃.mul (B₃.inv (g₃.toFun x₃)) y) = B₄.one
      rw [b₃.map_mul, b₃.map_inv, ← hc₃, hx₃, hx₄, B₄.inv_mul]
    rcases (hb₂₃ d).1 hb3d with ⟨v, hv⟩
    rcases hg₂.2 v with ⟨u, hu⟩
    refine ⟨A₃.mul x₃ (a₂.toFun u), ?_⟩
    rw [g₃.map_mul, hc₂, hu, hv]
    show B₃.mul (g₃.toFun x₃) (B₃.mul (B₃.inv (g₃.toFun x₃)) y) = y
    rw [← B₃.mul_assoc, B₃.mul_inv, B₃.one_mul]

private def trivialGrp : Grp where
  Carrier := Unit
  mul _ _ := ()
  one := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl

private def toTrivialHom (G : Grp) : GrpHom G trivialGrp where
  toFun _ := ()
  map_mul _ _ := rfl
  map_one := rfl
  map_inv _ := rfl

private def idHom (G : Grp) : GrpHom G G where
  toFun x := x
  map_mul _ _ := rfl
  map_one := rfl
  map_inv _ := rfl

private theorem idHom_iso (G : Grp) : IsGrpIso (idHom G) :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

private theorem part3c_BPhi_weakEquiv (S : OrthSystem) (C : ClassifyingSpaceSystem S) :
    IsWeakEquiv C C.BPhi := by
  intro k
  cases k with
  | zero =>
    exact part3b_five_lemma
      (C.seq_conn_prod 0) (C.seq_incl_prod 0) (C.seq_proj_prod 0) (toTrivialHom (C.pi 0 C.BZ4))
      (C.seq_conn_BE 0) (C.seq_incl_BE 0) (C.seq_proj_BE 0) (toTrivialHom (C.pi 0 C.BZ4))
      (idHom (C.pi 1 C.BZ4)) (C.shift_BSO 0) (C.piMap 0 C.BPhi)
      (idHom (C.pi 0 C.BZ4)) (idHom trivialGrp)
      (C.exact_prod_1 0) (C.exact_prod_2 0)
      (fun b => ⟨fun _ => C.surj_proj_prod_0 b, fun _ => rfl⟩)
      (C.exact_BE_1 0) (C.exact_BE_2 0)
      (fun b => ⟨fun _ => C.surj_proj_BE_0 b, fun _ => rfl⟩)
      (C.comm_conn 0) (C.comm_incl 0) (fun x => (C.comm_proj 0 x).symm) (fun _ => rfl)
      (idHom_iso (C.pi 1 C.BZ4)).2 (C.shift_BSO_iso 0)
      (idHom_iso (C.pi 0 C.BZ4)) (idHom_iso trivialGrp).1
  | succ m =>
    exact part3b_five_lemma
      (C.seq_conn_prod (m + 1)) (C.seq_incl_prod (m + 1)) (C.seq_proj_prod (m + 1)) (C.seq_conn_prod m)
      (C.seq_conn_BE (m + 1)) (C.seq_incl_BE (m + 1)) (C.seq_proj_BE (m + 1)) (C.seq_conn_BE m)
      (idHom (C.pi (m + 2) C.BZ4)) (C.shift_BSO (m + 1)) (C.piMap (m + 1) C.BPhi)
      (idHom (C.pi (m + 1) C.BZ4)) (C.shift_BSO m)
      (C.exact_prod_1 (m + 1)) (C.exact_prod_2 (m + 1)) (C.exact_prod_3 m)
      (C.exact_BE_1 (m + 1)) (C.exact_BE_2 (m + 1)) (C.exact_BE_3 m)
      (C.comm_conn (m + 1)) (C.comm_incl (m + 1)) (fun x => (C.comm_proj (m + 1) x).symm) (C.comm_conn m)
      (idHom_iso (C.pi (m + 2) C.BZ4)).2 (C.shift_BSO_iso (m + 1))
      (idHom_iso (C.pi (m + 1) C.BZ4)) (C.shift_BSO_iso m).1

/-! ### Part 4: Madsen–Tillmann Thom Spectrum Smash-Product Decomposition -/

private theorem part4_thom_decomposition
    (S : OrthSystem) (C : ClassifyingSpaceSystem S) (T : ThomSpectrumSystem S C) :
    T.SpecEquiv (MTSO T) (MSO T) ∧
    T.SpecEquiv (MTE T) (T.smash (MTSO T) (ThomBZ4_1_minus_sigma T)) ∧
    T.SpecEquiv (MTE T) (T.smash (MSO T) (ThomBZ4_1_minus_sigma T)) ∧
    T.SpecEquiv (MTE T) (T.smash (MSO T) (T.susp (ThomBZ4_minus_sigma T))) := by
  have hMTSO_MSO : T.SpecEquiv (MTSO T) (MSO T) := by
    unfold MTSO MSO
    rw [← T.pullback_inv_BSO]
    exact T.thom_weakEquiv T.inv_BSO T.V_SO T.inv_BSO_weakEquiv
  have hMTE_MTSO : T.SpecEquiv (MTE T) (T.smash (MTSO T) (ThomBZ4_1_minus_sigma T)) := by
    have h1 : T.SpecEquiv (T.Thom (C.prodSpace C.BSO C.BZ4) (T.pullback C.BPhi (T.negBundle T.V_E)))
        (MTE T) :=
      T.thom_weakEquiv C.BPhi (T.negBundle T.V_E) (part3c_BPhi_weakEquiv S C)
    have h2 : T.SpecEquiv (T.Thom (C.prodSpace C.BSO C.BZ4)
        (T.extSum (T.negBundle T.V_SO) (T.addTriv1 (T.negBundle T.sigma))))
        (T.smash (MTSO T) (ThomBZ4_1_minus_sigma T)) :=
      T.thom_extSum (T.negBundle T.V_SO) (T.addTriv1 (T.negBundle T.sigma))
    rw [T.pullback_BPhi_negV] at h1
    exact T.equiv_trans (T.equiv_symm h1) h2
  have hMTE_MSO : T.SpecEquiv (MTE T) (T.smash (MSO T) (ThomBZ4_1_minus_sigma T)) :=
    T.equiv_trans hMTE_MTSO (T.smash_congr hMTSO_MSO (T.equiv_refl _))
  have hMTE_susp : T.SpecEquiv (MTE T) (T.smash (MSO T) (T.susp (ThomBZ4_minus_sigma T))) :=
    T.equiv_trans hMTE_MSO
      (T.smash_congr (T.equiv_refl _) (T.thom_addTriv1 (T.negBundle T.sigma)))
  exact ⟨hMTSO_MSO, hMTE_MTSO, hMTE_MSO, hMTE_susp⟩

/-! ### Part 5: Explicit `𝔽₂`-Cochain Verification of `w₁(σ)² = 0` on `Bℤ₄` vs `w₁² ≠ 0` on `Bℤ₂` -/

private def z4Primitive : Z4Elem → Bool
  | .e0 => false
  | .e1 => false
  | .e2 => true
  | .e3 => true

private theorem part5_cohomology_w1_sq :
    IsCoboundary2 Z4 (cup1 Z4 sqZ4.toFun sqZ4.toFun) ∧
    ¬ IsCoboundary2 Z2 (cup1 Z2 id id) := by
  constructor
  · refine ⟨z4Primitive, fun g h => ?_⟩
    cases g <;> cases h <;> rfl
  · rintro ⟨c, hc⟩
    have h0 : xor (xor (c false) (c false)) (c false) = false := hc false false
    have h1 : xor (xor (c true) (c true)) (c false) = true := hc true true
    cases hf : c false <;> cases ht : c true <;>
    rw [hf] at h0 <;> rw [hf, ht] at h1
    · cases h1
    · cases h1
    · cases h0
    · cases h0

end OMA.S_mo_324155_Proof

theorem OMA.solution : type_of% @OMA.S_mo_324155.main :=
  ⟨OMA.S_mo_324155_Proof.part1_group_structure,
   ⟨OMA.S_mo_324155_Proof.signedPermOrth⟩,
   ⟨OMA.S_mo_324155_Proof.part3a_seqColimShift_bij,
    OMA.S_mo_324155_Proof.part3b_five_lemma,
    OMA.S_mo_324155_Proof.part3c_BPhi_weakEquiv⟩,
   OMA.S_mo_324155_Proof.part4_thom_decomposition,
   OMA.S_mo_324155_Proof.part5_cohomology_w1_sq⟩
