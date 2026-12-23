import OMAStatements.S_mo_379448
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_379448.Pf

open OMA.S_mo_379448

instance modZero {R : CommRingR} {G : FinGroup} (M : RGMod R G) : Zero M.carrier := ⟨M.zero⟩
instance modAdd {R : CommRingR} {G : FinGroup} (M : RGMod R G) : Add M.carrier := ⟨M.add⟩
instance modNeg {R : CommRingR} {G : FinGroup} (M : RGMod R G) : Neg M.carrier := ⟨M.neg⟩

instance modACG {R : CommRingR} {G : FinGroup} (M : RGMod R G) : AddCommGroup M.carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
  neg_add_cancel := fun x => (M.add_comm _ _).trans (M.add_neg x)
  add_comm := M.add_comm
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

lemma sum_map_add' {α β : Type} [AddCommGroup β] (l : List α) (F H : α → β) :
    (l.map (fun a => F a + H a)).sum = (l.map F).sum + (l.map H).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

lemma sum_map_neg' {α β : Type} [AddCommGroup β] (l : List α) (F : α → β) :
    (l.map (fun a => -F a)).sum = -(l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

section
variable {R : CommRingR} {G : FinGroup} (M : RGMod R G)

lemma add_def (x y : M.carrier) : M.add x y = x + y := rfl
lemma zero_def : M.zero = 0 := rfl
lemma neg_def (x : M.carrier) : M.neg x = -x := rfl
lemma sub_def (x y : M.carrier) : M.sub x y = x - y := by
  rw [sub_eq_add_neg]; rfl

lemma modSum_eq (l : List M.carrier) : modSum M l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.sum_cons, ← ih]; rfl

lemma sumOverG_eq (f : G.carrier → M.carrier) : sumOverG M f = (G.elems.map f).sum :=
  modSum_eq M _

lemma act_zero (g : G.carrier) : M.act g 0 = 0 := by
  have h := M.act_add g 0 0
  rw [add_def, add_def, add_zero] at h
  simpa using h

lemma act_add' (g : G.carrier) (x y : M.carrier) : M.act g (x + y) = M.act g x + M.act g y :=
  M.act_add g x y

lemma act_neg (g : G.carrier) (x : M.carrier) : M.act g (-x) = -(M.act g x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← act_add', neg_add_cancel, act_zero]

lemma act_sum {α : Type} (g : G.carrier) (l : List α) (F : α → M.carrier) :
    M.act g (l.map F).sum = (l.map (fun a => M.act g (F a))).sum := by
  induction l with
  | nil => exact act_zero M g
  | cons a l ih => simp only [List.map_cons, List.sum_cons, act_add', ih]

lemma smul_add' (r : R.carrier) (x y : M.carrier) : M.smul r (x + y) = M.smul r x + M.smul r y :=
  M.smul_add r x y

lemma smul_zero' (r : R.carrier) : M.smul r 0 = 0 := by
  have h := M.smul_add r 0 0
  rw [add_def, add_def, add_zero] at h
  simpa using h

lemma smul_neg' (r : R.carrier) (x : M.carrier) : M.smul r (-x) = -(M.smul r x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← smul_add', neg_add_cancel, smul_zero']

lemma smul_sum {α : Type} (r : R.carrier) (l : List α) (F : α → M.carrier) :
    M.smul r (l.map F).sum = (l.map (fun a => M.smul r (F a))).sum := by
  induction l with
  | nil => exact smul_zero' M r
  | cons a l ih => simp only [List.map_cons, List.sum_cons, smul_add', ih]

lemma zero_smul' (x : M.carrier) : M.smul R.zero x = 0 := by
  have h := M.add_smul R.zero R.zero x
  rw [R.zero_add, add_def] at h
  simpa using h

lemma ofNat_smul (n : Nat) (x : M.carrier) : M.smul (R.ofNat n) x = n • x := by
  induction n with
  | zero => rw [zero_smul]; exact zero_smul' M x
  | succ n ih =>
    show M.smul (R.add (R.ofNat n) R.one) x = _
    rw [M.add_smul, M.one_smul, add_def, ih, succ_nsmul]

lemma alt_cases (i : Nat) :
    (∀ x : M.carrier, altSign M i x = x) ∨ (∀ x : M.carrier, altSign M i x = -x) := by
  by_cases h : i % 2 = 0
  · left; intro x; simp [altSign, h]
  · right; intro x; simp [altSign, h, neg_def]

lemma alt_succ (i : Nat) (x : M.carrier) : altSign M (i + 1) x = -(altSign M i x) := by
  by_cases h : i % 2 = 0
  · have h' : (i + 1) % 2 ≠ 0 := by omega
    simp [altSign, h, h', neg_def]
  · have h' : (i + 1) % 2 = 0 := by omega
    simp [altSign, h, h', neg_def]

lemma alt_comm (i j : Nat) (x : M.carrier) : altSign M i (altSign M j x) = altSign M j (altSign M i x) := by
  rcases alt_cases M i with h | h <;> rcases alt_cases M j with h' | h' <;> simp [h, h']

lemma alt_sum {α : Type} (i : Nat) (l : List α) (F : α → M.carrier) :
    altSign M i (l.map F).sum = (l.map (fun a => altSign M i (F a))).sum := by
  rcases alt_cases M i with h | h <;> simp [h, sum_map_neg']

lemma alt_add (i : Nat) (x y : M.carrier) : altSign M i (x + y) = altSign M i x + altSign M i y := by
  rcases alt_cases M i with h | h <;> simp [h, add_comm]

end

section faces
variable {G : FinGroup}

lemma faceMid_snoc {s : Nat} (i : Nat) (hi2 : i ≤ s) (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    faceMid i (snocG g x) = snocG (faceMid i g) x := by
  funext j
  simp only [faceMid, snocG]
  split_ifs <;> first | rfl | omega

lemma face0_snoc {s : Nat} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    face0 (snocG g x) = snocG (face0 g) x := by
  funext j
  simp only [face0, snocG]
  split_ifs <;> first | rfl | omega

lemma faceLast_snoc {s : Nat} (g : Fin s → G.carrier) (x : G.carrier) :
    faceLast (snocG g x) = g := by
  funext j
  simp only [faceLast, snocG]
  split_ifs <;> first | rfl | omega

lemma faceMid_last {s : Nat} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    faceMid (s + 1) (snocG g x) = snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x) := by
  funext j
  simp only [faceMid, snocG, faceLast]
  split_ifs <;> first | rfl | omega | (congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega)

lemma snoc_zero {s : Nat} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    snocG g x ⟨0, by omega⟩ = g ⟨0, by omega⟩ := by
  simp only [snocG]
  split_ifs <;> first | rfl | omega

end faces

section homot
variable {R : CommRingR} {G : FinGroup} (M : RGMod R G)

lemma sum_zero' {α : Type} (l : List α) : (l.map (fun _ => (0 : M.carrier))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, add_zero]

lemma alt_zero (i : Nat) : altSign M i 0 = 0 := by
  rcases alt_cases M i with h | h <;> simp [h]

lemma perm_sum {β : Type} [AddCommMonoid β] (F : G.carrier → β) (a : G.carrier) :
    (G.elems.map (fun x => F (G.mul a x))).sum = (G.elems.map F).sum := by
  have hp : (G.elems.map (fun x => G.mul a x)).Perm G.elems := by
    rw [List.perm_ext_iff_of_nodup]
    · intro y
      simp only [List.mem_map]
      constructor
      · intro _; exact G.mem_elems y
      · intro _
        refine ⟨G.mul (G.inv a) y, G.mem_elems _, ?_⟩
        rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    · refine List.Nodup.map (fun u v h => ?_) G.nodup_elems
      have := congrArg (G.mul (G.inv a)) h
      rwa [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at this
    · exact G.nodup_elems
  have := (hp.map F).sum_eq
  rw [List.map_map] at this
  exact this

lemma const_sum (y : M.carrier) : (G.elems.map (fun _ => y)).sum = G.order • y := by
  rw [List.map_const', List.sum_replicate]; rfl

lemma mid_avg (s : Nat) (f : (Fin (s + 1) → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier) :
    ∀ k, k ≤ s → coboundaryMid M s (avgHomotopy M s f) g k =
      altSign M (s + 1) (sumOverG M (fun x => coboundaryMid M (s + 1) f (snocG g x) k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [coboundaryMid, sumOverG_eq, zero_def, sum_zero', alt_zero]
  | succ k ih =>
    intro hk
    simp only [coboundaryMid]
    rw [ih (by omega)]
    simp only [avgHomotopy, sumOverG_eq, add_def, faceMid_snoc (k + 1) hk]
    rw [sum_map_add']
    rcases alt_cases M (s + 1) with h | h <;> rcases alt_cases M (k + 1) with h' | h' <;>
      simp [h, h', sum_map_neg', sum_map_add'] <;> abel

theorem homotopy (s : Nat) (f : (Fin (s + 1) → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier) :
    M.add (coboundary M s (avgHomotopy M s f) g)
      (avgHomotopy M (s + 1) (coboundary M (s + 1) f) g) =
    M.smul (R.ofNat G.order) (f g) := by
  have hpt : ∀ x, coboundary M (s + 1) f (snocG g x) =
      M.act (g ⟨0, by omega⟩) (f (snocG (face0 g) x)) +
        (coboundaryMid M (s + 1) f (snocG g x) s +
          altSign M (s + 1) (f (snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x)))) +
        -(altSign M (s + 1) (f g)) := by
    intro x
    unfold coboundary
    rw [coboundaryMid, snoc_zero, face0_snoc, faceMid_last, faceLast_snoc, alt_succ M (s + 1)]
    rfl
  have h2 : avgHomotopy M (s + 1) (coboundary M (s + 1) f) g =
      -altSign M (s + 1) ((G.elems.map (fun x => M.act (g ⟨0, by omega⟩) (f (snocG (face0 g) x)))).sum +
        ((G.elems.map (fun x => coboundaryMid M (s + 1) f (snocG g x) s)).sum +
          (G.elems.map (fun x => altSign M (s + 1) (f (snocG (faceLast g) x)))).sum) +
        -(G.order • altSign M (s + 1) (f g))) := by
    unfold avgHomotopy
    rw [sumOverG_eq, alt_succ M (s + 1)]
    simp only [hpt]
    rw [sum_map_add', sum_map_add', sum_map_add', sum_map_neg', const_sum,
      perm_sum (fun x => altSign M (s + 1) (f (snocG (faceLast g) x)))]
  have h1 : coboundary M s (avgHomotopy M s f) g =
      M.act (g ⟨0, by omega⟩) (altSign M (s + 1) (G.elems.map (fun x => f (snocG (face0 g) x))).sum) +
      altSign M (s + 1) (G.elems.map (fun x => coboundaryMid M (s + 1) f (snocG g x) s)).sum +
      altSign M (s + 1) (altSign M (s + 1) (G.elems.map (fun x => f (snocG (faceLast g) x))).sum) := by
    unfold coboundary
    rw [mid_avg M s f g s le_rfl]
    simp only [avgHomotopy, sumOverG_eq, add_def]
  rw [add_def, h1, h2, ofNat_smul]
  rcases alt_cases M (s + 1) with h | h <;>
    simp [h, act_neg, act_sum, sum_map_neg', smul_neg] <;> abel

lemma alt_smul (i : Nat) (r : R.carrier) (x : M.carrier) :
    altSign M i (M.smul r x) = M.smul r (altSign M i x) := by
  rcases alt_cases M i with h | h <;> simp [h, smul_neg']

lemma mid_smul (s : Nat) (r : R.carrier) (c : (Fin s → G.carrier) → M.carrier)
    (g : Fin (s + 1) → G.carrier) (k : Nat) :
    coboundaryMid M s (fun y => M.smul r (c y)) g k = M.smul r (coboundaryMid M s c g k) := by
  induction k with
  | zero => exact (smul_zero' M r).symm
  | succ k ih =>
    simp only [coboundaryMid]
    rw [ih, alt_smul, add_def, add_def, smul_add']

lemma cob_smul (s : Nat) (r : R.carrier) (c : (Fin s → G.carrier) → M.carrier)
    (g : Fin (s + 1) → G.carrier) :
    coboundary M s (fun y => M.smul r (c y)) g = M.smul r (coboundary M s c g) := by
  unfold coboundary
  rw [mid_smul, alt_smul, M.act_smul, add_def, add_def, add_def, add_def, smul_add', smul_add']

lemma smul_one_of (r v : R.carrier) (h : R.mul r v = R.one) (x : M.carrier) :
    M.smul v (M.smul r x) = x := by
  rw [← M.mul_smul, R.mul_comm, h, M.one_smul]

theorem vanish (hu : IsUnitR R (R.ofNat G.order)) (s : Nat)
    (f : (Fin (s + 1) → G.carrier) → M.carrier) (hf : IsCocycle M (s + 1) f) :
    IsCoboundary M s f := by
  obtain ⟨v, hv⟩ := hu
  refine ⟨fun y => M.smul v (avgHomotopy M s f y), fun g => ?_⟩
  rw [cob_smul]
  have hh := homotopy M s f g
  have hz : avgHomotopy M (s + 1) (coboundary M (s + 1) f) g = 0 := by
    have hf' : ∀ x, coboundary M (s + 1) f (snocG g x) = 0 := fun x => hf _
    unfold avgHomotopy
    simp only [hf', sumOverG_eq, sum_zero', alt_zero]
  rw [hz, add_def, add_zero] at hh
  rw [hh, smul_one_of M _ _ hv]

end homot

section cplx
variable {R : CommRingR} {G : FinGroup} (C : RGComplex R G)

lemma d_zero (r : Nat) : C.d r 0 = 0 := by
  have h := C.d_add r 0 0
  rw [add_def, add_def, add_zero] at h
  simpa using h

lemma d_addd (r : Nat) (x y : (C.obj r).carrier) : C.d r (x + y) = C.d r x + C.d r y :=
  C.d_add r x y

lemma d_neg (r : Nat) (x : (C.obj r).carrier) : C.d r (-x) = -(C.d r x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← d_addd, neg_add_cancel, d_zero]

lemma d_sum {α : Type} (r : Nat) (l : List α) (F : α → (C.obj r).carrier) :
    C.d r (l.map F).sum = (l.map (fun a => C.d r (F a))).sum := by
  induction l with
  | nil => exact d_zero C r
  | cons a l ih => simp only [List.map_cons, List.sum_cons, d_addd, ih]

lemma rey_inv (invOrd : R.carrier) (r : Nat) (x : (C.obj r).carrier) :
    IsGInv (C.obj r) (reynolds (C.obj r) invOrd x) := by
  intro h
  unfold reynolds
  rw [(C.obj r).act_smul, sumOverG_eq, act_sum]
  have e : (G.elems.map (fun a => (C.obj r).act h ((C.obj r).act a x))) =
      G.elems.map (fun a => (C.obj r).act (G.mul h a) x) := by
    congr 1; funext a; rw [(C.obj r).act_mul]
  rw [e, perm_sum (fun g => (C.obj r).act g x)]

lemma rey_fix (invOrd : R.carrier) (hinv : R.mul (R.ofNat G.order) invOrd = R.one) (r : Nat)
    (x : (C.obj r).carrier) (hx : IsGInv (C.obj r) x) : reynolds (C.obj r) invOrd x = x := by
  unfold reynolds
  rw [sumOverG_eq]
  have hx' : ∀ g, (C.obj r).act g x = x := hx
  simp only [hx']
  rw [const_sum, ← ofNat_smul, smul_one_of _ _ _ hinv]

lemma rey_d (invOrd : R.carrier) (r : Nat) (x : (C.obj r).carrier) :
    C.d r (reynolds (C.obj r) invOrd x) = reynolds (C.obj (r + 1)) invOrd (C.d r x) := by
  unfold reynolds
  rw [C.d_smul, sumOverG_eq, sumOverG_eq, d_sum]
  simp only [C.d_act]

lemma exists_sum {α : Type} (r : Nat) (F : α → (C.obj (r + 1)).carrier)
    (hF : ∀ a, ∃ b, C.d r b = F a) (l : List α) : ∃ b, C.d r b = (l.map F).sum := by
  induction l with
  | nil => exact ⟨0, d_zero C r⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := hF a
    exact ⟨b' + b, by rw [d_addd, hb, hb', List.map_cons, List.sum_cons]⟩

theorem part2 (invOrd : R.carrier) (hinv : R.mul (R.ofNat G.order) invOrd = R.one) (r : Nat) :
    (∀ x, IsGInv (C.obj r) (reynolds (C.obj r) invOrd x)) ∧
    (∀ x, IsGInv (C.obj r) x → reynolds (C.obj r) invOrd x = x) ∧
    (∀ x, C.d r (reynolds (C.obj r) invOrd x) = reynolds (C.obj (r + 1)) invOrd (C.d r x)) ∧
    (∀ z, IsGInv (C.obj r) z → IsComplexCoboundary C r z → IsInvCoboundary C r z) ∧
    (∀ z, C.d r z = (C.obj (r + 1)).zero →
      (∀ g, IsComplexCoboundary C r ((C.obj r).sub ((C.obj r).act g z) z)) →
      ∃ z', IsGInv (C.obj r) z' ∧ C.d r z' = (C.obj (r + 1)).zero ∧
        IsComplexCoboundary C r ((C.obj r).sub z' z)) := by
  refine ⟨rey_inv C invOrd r, rey_fix C invOrd hinv r, rey_d C invOrd r, ?_, ?_⟩
  · intro z hz hc
    cases r with
    | zero => exact hc
    | succ r =>
      obtain ⟨b, hb⟩ := hc
      refine ⟨reynolds (C.obj r) invOrd b, rey_inv C invOrd r b, ?_⟩
      rw [rey_d, hb, rey_fix C invOrd hinv _ z hz]
  · intro z hz hg
    refine ⟨reynolds (C.obj r) invOrd z, rey_inv C invOrd r z, ?_, ?_⟩
    · rw [rey_d, hz]
      unfold reynolds
      rw [sumOverG_eq]
      simp only [zero_def, act_zero, sum_zero', smul_zero']
    · cases r with
      | zero =>
        have hinvz : IsGInv (C.obj 0) z := by
          intro g
          have := hg g
          simp only [IsComplexCoboundary, sub_def, zero_def] at this
          exact sub_eq_zero.mp this
        show _ = _
        rw [rey_fix C invOrd hinv _ z hinvz, sub_def, sub_self]; rfl
      | succ r =>
        obtain ⟨b, hb⟩ := exists_sum C r (fun g => (C.obj (r + 1)).act g z - z)
          (fun g => by have := hg g; rwa [sub_def] at this) G.elems
        refine ⟨(C.obj r).smul invOrd b, ?_⟩
        rw [C.d_smul, hb, sub_def]
        unfold reynolds
        rw [sumOverG_eq]
        have hz' : z = (C.obj (r + 1)).smul invOrd (G.elems.map (fun _ => z)).sum := by
          rw [const_sum, ← ofNat_smul, smul_one_of _ _ _ hinv]
        calc (C.obj (r + 1)).smul invOrd (G.elems.map (fun g => (C.obj (r + 1)).act g z - z)).sum
            = (C.obj (r + 1)).smul invOrd (G.elems.map (fun g => (C.obj (r + 1)).act g z)).sum -
              (C.obj (r + 1)).smul invOrd (G.elems.map (fun _ => z)).sum := by
              rw [sub_eq_add_neg, ← smul_neg', ← smul_add', ← sum_map_neg', ← sum_map_add']; rfl
          _ = _ := by rw [← hz']

end cplx

theorem part3 (ell : Nat) (hell : 2 ≤ ell) :
    ∃ f : (Fin 1 → (ZModGroup ell hell).carrier) → (ZModTrivMod ell hell).carrier,
      IsCocycle (ZModTrivMod ell hell) 1 f ∧ ¬ IsCoboundary (ZModTrivMod ell hell) 0 f := by
  refine ⟨fun g => g ⟨0, by omega⟩, ?_, ?_⟩
  · intro g
    have e : (ZModGroup ell hell).mul (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) =
        (ZModTrivMod ell hell).add (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) := rfl
    change (ZModTrivMod ell hell).add ((ZModTrivMod ell hell).add
      ((ZModTrivMod ell hell).act (g ⟨0, by omega⟩) (g ⟨1, by omega⟩))
      ((ZModTrivMod ell hell).add (ZModTrivMod ell hell).zero
        (altSign (ZModTrivMod ell hell) 1
          ((ZModGroup ell hell).mul (g ⟨0, by omega⟩) (g ⟨1, by omega⟩)))))
      (altSign (ZModTrivMod ell hell) 2 (g ⟨0, by omega⟩)) = (ZModTrivMod ell hell).zero
    have a1 : ∀ x, altSign (ZModTrivMod ell hell) 1 x = -x := fun x => rfl
    have a2 : ∀ x, altSign (ZModTrivMod ell hell) 2 x = x := fun x => rfl
    have act1 : ∀ h x, (ZModTrivMod ell hell).act h x = x := fun _ _ => rfl
    have key : ∀ (h0 : (ZModGroup ell hell).carrier) (a b : (ZModTrivMod ell hell).carrier),
        (ZModTrivMod ell hell).add ((ZModTrivMod ell hell).add ((ZModTrivMod ell hell).act h0 b)
          ((ZModTrivMod ell hell).add (ZModTrivMod ell hell).zero
            (altSign (ZModTrivMod ell hell) 1 ((ZModTrivMod ell hell).add a b))))
          (altSign (ZModTrivMod ell hell) 2 a) = (ZModTrivMod ell hell).zero := by
      intro h0 a b
      rw [a1, a2, act1, add_def, add_def, add_def, add_def, zero_def]
      abel
    exact key (g ⟨0, by omega⟩) (g ⟨0, by omega⟩) (g ⟨1, by omega⟩)
  · rintro ⟨c, hc⟩
    have h := hc (fun _ => ⟨1, by omega⟩)
    have hfl : ∀ y : Fin (0 + 1) → (ZModGroup ell hell).carrier, face0 y = faceLast y := by
      intro y; funext i; exact i.elim0
    unfold coboundary at h
    have key : ∀ (h0 : (ZModGroup ell hell).carrier) (u v : (ZModTrivMod ell hell).carrier), u = v →
        (ZModTrivMod ell hell).add ((ZModTrivMod ell hell).add ((ZModTrivMod ell hell).act h0 u)
          (ZModTrivMod ell hell).zero) (altSign (ZModTrivMod ell hell) (0 + 1) v) =
          (ZModTrivMod ell hell).zero := by
      intro h0 u v huv
      subst huv
      have a1 : ∀ x, altSign (ZModTrivMod ell hell) (0 + 1) x = -x := fun x => rfl
      have act1 : ∀ h x, (ZModTrivMod ell hell).act h x = x := fun _ _ => rfl
      rw [a1, act1, add_def, add_def, zero_def, add_zero, add_neg_cancel]
    have k := key ⟨1, by omega⟩ _ _ (congrArg c (hfl (fun _ => ⟨1, by omega⟩)))
    have h := k.symm.trans h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega

end OMA.S_mo_379448.Pf

theorem OMA.solution : type_of% @OMA.S_mo_379448.main :=
  ⟨fun _ _ M s f g => OMA.S_mo_379448.Pf.homotopy M s f g,
   fun _ _ M hu s f hf => OMA.S_mo_379448.Pf.vanish M hu s f hf,
   fun _ _ C invOrd hinv r => OMA.S_mo_379448.Pf.part2 C invOrd hinv r,
   fun ell hell => OMA.S_mo_379448.Pf.part3 ell hell⟩
