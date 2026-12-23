import OMAStatements.S_mo_500033

open OMA.S_mo_500033

namespace OMA.P_mo_500033

def finSum (D : PreaddCat) {X Y : D.Obj} : {n : Nat} → (Fin n → D.Hom X Y) → D.Hom X Y
  | 0, _ => D.zero X Y
  | _ + 1, f => D.add (f 0) (finSum D (fun i => f i.succ))

lemma add_zero (D : PreaddCat) {X Y : D.Obj} (f : D.Hom X Y) :
    D.add f (D.zero X Y) = f := by
  rw [D.add_comm, D.zero_add]

lemma comp_finSum (D : PreaddCat) {X Y Z : D.Obj} (g : D.Hom Y Z) :
    ∀ {n : Nat} (f : Fin n → D.Hom X Y),
      D.comp g (finSum D f) = finSum D (fun i => D.comp g (f i))
  | 0, _ => D.comp_zero g
  | _ + 1, f => by
    simp only [finSum]
    rw [D.comp_add, comp_finSum D g (fun i => f i.succ)]

lemma finSum_comp (D : PreaddCat) {X Y Z : D.Obj} (g : D.Hom X Y) :
    ∀ {n : Nat} (f : Fin n → D.Hom Y Z),
      D.comp (finSum D f) g = finSum D (fun i => D.comp (f i) g)
  | 0, _ => D.zero_comp g
  | _ + 1, f => by
    simp only [finSum]
    rw [D.add_comp, finSum_comp D g (fun i => f i.succ)]

lemma finSum_eq_zero (D : PreaddCat) {X Y : D.Obj} :
    ∀ {n : Nat} (f : Fin n → D.Hom X Y),
      (∀ i, f i = D.zero X Y) → finSum D f = D.zero X Y
  | 0, _, _ => rfl
  | _ + 1, f, h => by
    simp only [finSum]
    rw [h 0, D.zero_add, finSum_eq_zero D (fun i => f i.succ) (fun i => h i.succ)]

lemma finSum_single (D : PreaddCat) {X Y : D.Obj} :
    ∀ {n : Nat} (f : Fin n → D.Hom X Y) (j : Fin n),
      (∀ i, i ≠ j → f i = D.zero X Y) → finSum D f = f j
  | 0, _, j, _ => j.elim0
  | _ + 1, f, j, h => by
    revert h
    refine Fin.cases ?_ ?_ j
    · intro h
      simp only [finSum]
      rw [finSum_eq_zero D (fun i => f i.succ) (fun i => h i.succ (Fin.succ_ne_zero i))]
      exact add_zero D (f 0)
    · intro k h
      simp only [finSum]
      rw [h 0 (Fin.succ_ne_zero k).symm, D.zero_add]
      exact finSum_single D (fun i => f i.succ) k
        (fun i hi => h i.succ (fun heq => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))))

lemma proj_normMap (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj)
    (j : Fin l.length) :
    D.comp (P.proj l j) (normMap D K P l) = K.desc l (l.get j) (fun i => kronHom D l i j) :=
  P.proj_lift l (K.coprod l) _ j

lemma proj_normMap_inj (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj)
    (i j : Fin l.length) :
    D.comp (P.proj l j) (D.comp (normMap D K P l) (K.inj l i)) = kronHom D l i j := by
  rw [D.comp_assoc, proj_normMap, K.desc_inj]

lemma normMap_iso (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj) :
    ∃ inv : D.Hom (P.prod l) (K.coprod l),
      D.comp (normMap D K P l) inv = D.id (P.prod l) ∧
      D.comp inv (normMap D K P l) = D.id (K.coprod l) := by
  refine ⟨finSum D (fun i : Fin l.length => D.comp (K.inj l i) (P.proj l i)), ?_, ?_⟩
  · apply P.lift_uniq
    intro j
    rw [D.comp_assoc, proj_normMap, D.comp_id, comp_finSum]
    rw [finSum_single D _ j]
    · rw [D.comp_assoc, K.desc_inj]
      simp only [kronHom, dif_pos rfl]
      exact D.id_comp _
    · intro i hi
      rw [D.comp_assoc, K.desc_inj]
      simp only [kronHom, dif_neg hi]
      exact D.zero_comp _
  · apply K.desc_uniq
    intro i
    rw [← D.comp_assoc, D.id_comp, finSum_comp]
    rw [finSum_single D _ i]
    · rw [← D.comp_assoc, proj_normMap_inj]
      simp only [kronHom, dif_pos rfl]
      exact D.comp_id _
    · intro j hj
      rw [← D.comp_assoc, proj_normMap_inj]
      simp only [kronHom, dif_neg hj.symm]
      exact D.comp_zero _

lemma normMap_nat (D : PreaddCat) (K : FinCoprod D) (P : FinProd D)
    (l1 l2 : List D.Obj) (hlen : l1.length = l2.length)
    (φ : ∀ i : Fin l1.length, D.Hom (l1.get i) (l2.get ⟨i.val, hlen ▸ i.isLt⟩)) :
    D.comp (prodMap D P l1 l2 hlen φ) (normMap D K P l1) =
      D.comp (normMap D K P l2) (coprodMap D K l1 l2 hlen φ) := by
  apply P.lift_uniq
  intro j
  apply K.desc_uniq
  intro i
  have lhs_eq :
      D.comp (D.comp (P.proj l2 j) (D.comp (prodMap D P l1 l2 hlen φ) (normMap D K P l1))) (K.inj l1 i) =
        D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩) (kronHom D l1 i ⟨j.val, hlen.symm ▸ j.isLt⟩) := by
    calc D.comp (D.comp (P.proj l2 j) (D.comp (prodMap D P l1 l2 hlen φ) (normMap D K P l1))) (K.inj l1 i)
        = D.comp (D.comp (D.comp (P.proj l2 j) (prodMap D P l1 l2 hlen φ)) (normMap D K P l1)) (K.inj l1 i) := by
            rw [D.comp_assoc]
      _ = D.comp (D.comp (D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩) (P.proj l1 ⟨j.val, hlen.symm ▸ j.isLt⟩))
            (normMap D K P l1)) (K.inj l1 i) := by
            simp only [prodMap]; rw [P.proj_lift]
      _ = D.comp (D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩)
            (D.comp (P.proj l1 ⟨j.val, hlen.symm ▸ j.isLt⟩) (normMap D K P l1))) (K.inj l1 i) := by
            rw [← D.comp_assoc (φ _)]
      _ = D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩)
            (D.comp (D.comp (P.proj l1 ⟨j.val, hlen.symm ▸ j.isLt⟩) (normMap D K P l1)) (K.inj l1 i)) := by
            rw [← D.comp_assoc (φ _)]
      _ = D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩)
            (D.comp (P.proj l1 ⟨j.val, hlen.symm ▸ j.isLt⟩) (D.comp (normMap D K P l1) (K.inj l1 i))) := by
            rw [← D.comp_assoc (P.proj _ _)]
      _ = D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩) (kronHom D l1 i ⟨j.val, hlen.symm ▸ j.isLt⟩) := by
            rw [proj_normMap_inj]
  have rhs_eq :
      D.comp (D.comp (P.proj l2 j) (D.comp (normMap D K P l2) (coprodMap D K l1 l2 hlen φ))) (K.inj l1 i) =
        D.comp (kronHom D l2 ⟨i.val, hlen ▸ i.isLt⟩ j) (φ i) := by
    calc D.comp (D.comp (P.proj l2 j) (D.comp (normMap D K P l2) (coprodMap D K l1 l2 hlen φ))) (K.inj l1 i)
        = D.comp (D.comp (D.comp (P.proj l2 j) (normMap D K P l2)) (coprodMap D K l1 l2 hlen φ)) (K.inj l1 i) := by
            rw [D.comp_assoc]
      _ = D.comp (D.comp (P.proj l2 j) (normMap D K P l2)) (D.comp (coprodMap D K l1 l2 hlen φ) (K.inj l1 i)) := by
            rw [← D.comp_assoc]
      _ = D.comp (D.comp (P.proj l2 j) (normMap D K P l2)) (D.comp (K.inj l2 ⟨i.val, hlen ▸ i.isLt⟩) (φ i)) := by
            simp only [coprodMap]; rw [K.desc_inj]
      _ = D.comp (P.proj l2 j) (D.comp (normMap D K P l2) (D.comp (K.inj l2 ⟨i.val, hlen ▸ i.isLt⟩) (φ i))) := by
            rw [← D.comp_assoc]
      _ = D.comp (P.proj l2 j) (D.comp (D.comp (normMap D K P l2) (K.inj l2 ⟨i.val, hlen ▸ i.isLt⟩)) (φ i)) := by
            rw [D.comp_assoc (normMap _ _ _ _)]
      _ = D.comp (D.comp (P.proj l2 j) (D.comp (normMap D K P l2) (K.inj l2 ⟨i.val, hlen ▸ i.isLt⟩))) (φ i) := by
            rw [D.comp_assoc (P.proj _ _)]
      _ = D.comp (kronHom D l2 ⟨i.val, hlen ▸ i.isLt⟩ j) (φ i) := by
            rw [proj_normMap_inj]
  rw [lhs_eq, rhs_eq]
  cases i with
  | mk iv hi =>
    cases j with
    | mk jv hj =>
      by_cases h : iv = jv
      · subst h
        simp only [kronHom, ↓reduceDIte, D.comp_id, D.id_comp]
      · have h1 : (⟨iv, hi⟩ : Fin l1.length) ≠ ⟨jv, hlen.symm ▸ hj⟩ :=
          fun heq => h (congrArg Fin.val heq)
        have h2 : (⟨iv, hlen ▸ hi⟩ : Fin l2.length) ≠ ⟨jv, hj⟩ :=
          fun heq => h (congrArg Fin.val heq)
        simp only [kronHom, dif_neg h1, dif_neg h2]
        rw [D.comp_zero, D.zero_comp]

lemma natAddFib_nodup (c : Nat) : (natAddFib c).Nodup := by
  unfold natAddFib
  exact List.Pairwise.map (fun k => (k, c - k)) (fun _ _ hne heq => hne (congrArg Prod.fst heq))
    List.nodup_range

lemma mem_natAddFib (c : Nat) (p : Nat × Nat) : p ∈ natAddFib c ↔ p.1 + p.2 = c := by
  unfold natAddFib
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro hp
    exact ⟨p.1, by omega, by cases p; simp at hp ⊢; omega⟩

end OMA.P_mo_500033

theorem OMA.solution : type_of% @OMA.S_mo_500033.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro M m D K F G H c
    exact ⟨fun u i => D.comp u (K.inj _ i),
           fun f => K.desc _ (H c) f,
           fun u => K.desc_uniq _ _ _ _ (fun i => K.desc_inj _ _ _ i),
           fun f => funext (fun i => K.desc_inj _ _ _ i)⟩
  · intro M m D P F G H c
    exact ⟨fun u i => D.comp (P.proj _ i) u,
           fun f => P.lift _ (H c) f,
           fun u => P.lift_uniq _ _ _ _ (fun i => P.proj_lift _ _ _ i),
           fun f => funext (fun i => P.proj_lift _ _ _ i)⟩
  · intro D P
    exact ⟨{ coprod := P.prod
             inj := P.proj
             desc := P.lift
             desc_inj := P.proj_lift
             desc_uniq := P.lift_uniq }, rfl⟩
  · exact OMA.P_mo_500033.normMap_iso
  · intro M m D K P F1 F2 G1 G2 α β c
    exact OMA.P_mo_500033.normMap_nat D.toPreaddCat K P _ _ _ _
  · intro D K P l
    exact OMA.P_mo_500033.normMap_nat D.toPreaddCat K P _ _ _ _
  · intro M m D K P c
    exact OMA.P_mo_500033.normMap_iso D.toPreaddCat K P (dayUnitList m D c)
  · intro D K P l
    exact OMA.P_mo_500033.normMap_nat D.toPreaddCat K P _ _ _ _
  · exact ⟨{ decEq := inferInstance
             one := 0
             mul := Nat.add
             mul_assoc := Nat.add_assoc
             mul_comm := Nat.add_comm
             one_mul := Nat.zero_add
             fib := natAddFib
             nodup_fib := OMA.P_mo_500033.natAddFib_nodup
             mem_fib := OMA.P_mo_500033.mem_natAddFib }, rfl, rfl, rfl⟩
