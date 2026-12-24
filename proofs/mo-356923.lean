import OMAStatements.S_mo_356923
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA_mo_356923_proof

section Helpers

-- Double-sum cancellation for simplicial identities
private lemma cosimp_cancel {A : Type*} [AddCommGroup A] (n : ℕ)
    (a : Fin (n + 3) → Fin (n + 2) → A)
    (hcomm : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)), (hij : j.val < i.val) →
      a i j = a (j.castSucc) (i.pred (by intro h0; subst h0; exact Nat.not_lt_zero _ hij))) :
    ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), (-1 : ℤ) ^ (i.val + j.val) • a i j = 0 := by
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
  have hsplit : ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), (-1 : ℤ) ^ (i.val + j.val) • a i j =
      ∑ p ∈ S, (-1 : ℤ) ^ (p.1.val + p.2.val) • a p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin (n + 3) × Fin (n + 2) =>
      (-1 : ℤ) ^ (p.1.val + p.2.val) • a p.1 p.2)).symm
  rw [hsplit]
  let S1 := S.filter fun p => p.2.val < p.1.val
  let S2 := S.filter fun p => ¬(p.2.val < p.1.val)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.2.val < p.1.val)]
  -- Map S1 → S2 via (i, j) ↦ (j.castSucc, i.pred)
  let φ : Fin (n + 3) × Fin (n + 2) → Fin (n + 3) × Fin (n + 2) := fun p =>
    if hp : p.2.val < p.1.val then (p.2.castSucc, p.1.pred (by intro h0; simp [h0] at hp))
    else p
  have hbij : ∑ p ∈ S1, (-1 : ℤ) ^ (p.1.val + p.2.val) • a p.1 p.2 =
      - ∑ q ∈ S2, (-1 : ℤ) ^ (q.1.val + q.2.val) • a q.1 q.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      simp only [S2, Finset.mem_filter, S, Finset.mem_univ, true_and, φ, dif_pos hlt]
      show ¬(p.1.val - 1 < p.2.val)
      omega
    · intro p1 hp1 p2 hp2 heq
      have h1 : p1.2.val < p1.1.val := (Finset.mem_filter.mp hp1).2
      have h2 : p2.2.val < p2.1.val := (Finset.mem_filter.mp hp2).2
      simp only [φ, dif_pos h1, dif_pos h2, Prod.mk.injEq] at heq
      ext
      · have := congrArg Fin.val heq.2; dsimp at this; omega
      · have := congrArg Fin.val heq.1; dsimp at this; exact this
    · intro q hq
      have hge : q.1.val ≤ q.2.val := Nat.le_of_not_lt (Finset.mem_filter.mp hq).2
      refine ⟨(q.2.succ, ⟨q.1.val, by omega⟩), ?_, ?_⟩
      · simp only [S1, Finset.mem_filter, S, Finset.mem_univ, true_and]; dsimp; omega
      · have hlt : q.1.val < q.2.val + 1 := by omega
        have hφ : φ (q.2.succ, ⟨q.1.val, by omega⟩) =
            ((⟨q.1.val, by omega⟩ : Fin (n + 2)).castSucc,
             q.2.succ.pred (by intro h0; have := congrArg Fin.val h0; simp at this)) :=
          dif_pos (by change q.1.val < q.2.val + 1; exact hlt)
        rw [hφ]
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp))
    · intro p hp
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      simp only [φ, dif_pos hlt]
      rw [hcomm p.1 p.2 hlt]
      have hpow : (-1 : ℤ) ^ (p.1.val + p.2.val) = - (-1 : ℤ) ^ (p.2.val + (p.1.val - 1)) := by
        have heq_e : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
        rw [heq_e, pow_succ]; ring
      change (-1 : ℤ) ^ (p.1.val + p.2.val) • _ = -((-1 : ℤ) ^ (p.2.val + (p.1.val - 1)) • _)
      rw [hpow, neg_smul]
  rw [hbij, neg_add_cancel]

-- Index map for prism homotopy: repeat index j in Fin (n + 2) → Fin (n + 1)
private def repeatIdx {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if hk : k.val ≤ j.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩

private lemma repeatIdx_val {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (repeatIdx j k).val = if k.val ≤ j.val then k.val else k.val - 1 := by
  simp only [repeatIdx]
  split_ifs <;> rfl

private lemma succAbove_val {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  by_cases h : k.val < i.val
  · have h' : k.castSucc < i := h
    simp [Fin.succAbove, h', h]
  · have h' : ¬(k.castSucc < i) := h
    simp [Fin.succAbove, h', h]

private lemma repeatIdx_succAbove_lt {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (hij : i.val < j.val) (k : Fin (n + 2)) :
    repeatIdx j (i.succAbove k) = (⟨i.val, by omega⟩ : Fin (n + 2)).succAbove
      (repeatIdx ⟨j.val - 1, by omega⟩ k) := by
  apply Fin.ext
  rw [repeatIdx_val, succAbove_val, succAbove_val, repeatIdx_val]
  split_ifs <;> simp only at * <;> omega

private lemma repeatIdx_succAbove_gt {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (hij : j.val + 1 < i.val) (k : Fin (n + 2)) :
    repeatIdx j (i.succAbove k) = (⟨i.val - 1, by omega⟩ : Fin (n + 2)).succAbove
      (repeatIdx ⟨j.val, by omega⟩ k) := by
  apply Fin.ext
  rw [repeatIdx_val, succAbove_val, succAbove_val, repeatIdx_val]
  split_ifs <;> simp only at * <;> omega

private lemma repeatIdx_succAbove_eq {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    repeatIdx j.castSucc (j.castSucc.succ.succAbove k) =
      repeatIdx j.succ (j.castSucc.succ.succAbove k) := by
  apply Fin.ext
  rw [repeatIdx_val, repeatIdx_val, succAbove_val]
  simp only [Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma cond_succAbove_lt {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (hij : i.val < j.val) (k : Fin (n + 2)) :
    ((i.succAbove k).val ≤ j.val) ↔ (k.val ≤ j.val - 1) := by
  rw [succAbove_val]; split_ifs <;> omega

private lemma cond_succAbove_gt {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (hij : j.val + 1 < i.val) (k : Fin (n + 2)) :
    ((i.succAbove k).val ≤ j.val) ↔ (k.val ≤ j.val) := by
  rw [succAbove_val]; split_ifs <;> omega

private lemma cond_succAbove_mid {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ((j.castSucc.succ.succAbove k).val ≤ j.castSucc.val) ↔
      ((j.castSucc.succ.succAbove k).val ≤ j.succ.val) := by
  rw [succAbove_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega

end Helpers

set_option maxHeartbeats 800000 in
theorem main_proof {C : Type _} [Category C] [HasFiniteProducts C] (F : Cᵒᵖ ⥤ AddCommGrpCat) :
    let pow (U : C) (n : ℕ) : C := ∏ᶜ fun _ : Fin (n + 1) => U
    let proj (U : C) (n : ℕ) (i : Fin (n + 2)) : pow U (n + 1) ⟶ pow U n :=
      Pi.lift fun k : Fin (n + 1) => Pi.π (fun _ : Fin (n + 2) => U) (i.succAbove k)
    let d (U : C) (n : ℕ) : (F.obj (op (pow U n)) : Type _) →+ (F.obj (op (pow U (n + 1))) : Type _) :=
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (F.map (proj U n i).op).hom
    let mapF {U V : C} (f : U ⟶ V) (n : ℕ) :
        (F.obj (op (pow V n)) : Type _) →+ (F.obj (op (pow U n)) : Type _) :=
      (F.map (Limits.Pi.map fun _ : Fin (n + 1) => f).op).hom
    let aug (U : C) : (F.obj (op (⊤_ C)) : Type _) →+ (F.obj (op (pow U 0)) : Type _) :=
      (F.map (terminal.from (pow U 0)).op).hom
    (∀ (U : C) (n : ℕ) (x : F.obj (op (pow U n))), d U (n + 1) (d U n x) = 0) ∧
    (∀ (U : C) (n : ℕ) (x : F.obj (op (pow U n))), mapF (𝟙 U) n x = x) ∧
    (∀ {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) (x : F.obj (op (pow W n))),
      mapF (f ≫ g) n x = mapF f n (mapF g n x)) ∧
    (∀ {U V : C} (f : U ⟶ V) (n : ℕ) (x : F.obj (op (pow V n))),
      mapF f (n + 1) (d V n x) = d U n (mapF f n x)) ∧
    (∀ {U V : C} (f g : U ⟶ V),
      ∃ h : (n : ℕ) → (F.obj (op (pow V (n + 1))) : Type _) →+ (F.obj (op (pow U n)) : Type _),
        (∀ x, mapF g 0 x - mapF f 0 x = h 0 (d V 0 x)) ∧
        (∀ n x, mapF g (n + 1) x - mapF f (n + 1) x = h (n + 1) (d V (n + 1) x) + d U n (h n x))) ∧
    (∀ (U : C) (_ : ⊤_ C ⟶ U),
      (∀ x, d U 0 (aug U x) = 0) ∧
      (∀ x, aug U x = 0 → x = 0) ∧
      (∀ y, d U 0 y = 0 → ∃ x, aug U x = y) ∧
      (∀ (n : ℕ) (y : F.obj (op (pow U (n + 1)))), d U (n + 1) y = 0 → ∃ x, d U n x = y)) := by
  intro pow proj d mapF aug
  have hmap_apply : ∀ {A B : C} (φ : A ⟶ B) (x : F.obj (op B)) (y : F.obj (op B)),
      (F.map φ.op).hom (x + y) = (F.map φ.op).hom x + (F.map φ.op).hom y :=
    fun φ x y => map_add _ x y
  have hF_comp : ∀ {A B D : C} (φ : A ⟶ B) (ψ : B ⟶ D) (x : F.obj (op D)),
      (F.map (φ ≫ ψ).op).hom x = (F.map φ.op).hom ((F.map ψ.op).hom x) := fun φ ψ x => by
    have : (φ ≫ ψ).op = ψ.op ≫ φ.op := rfl
    rw [this, F.map_comp]
    rfl
  have hF_id : ∀ {A : C} (x : F.obj (op A)), (F.map (𝟙 A).op).hom x = x := fun {A} x => by
    have : (𝟙 A).op = 𝟙 (op A) := rfl
    rw [this, F.map_id]; rfl
  have hd_apply : ∀ (U : C) (n : ℕ) (x : F.obj (op (pow U n))),
      d U n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (F.map (proj U n i).op).hom x := by
    intro U n x
    simp [d]
  -- 1. d² = 0
  have hd2 : ∀ (U : C) (n : ℕ) (x : F.obj (op (pow U n))), d U (n + 1) (d U n x) = 0 := by
    intro U n x
    rw [hd_apply, hd_apply]
    simp_rw [map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add, ← hF_comp]
    refine cosimp_cancel n (fun i j => (F.map (proj U (n + 1) i ≫ proj U n j).op).hom x)
      fun i j hij => ?_
    have hmor : proj U (n + 1) i ≫ proj U n j =
        proj U (n + 1) j.castSucc ≫ proj U n (i.pred (by intro h0; subst h0; exact Nat.not_lt_zero _ hij)) := by
      refine Pi.hom_ext _ _ fun k => ?_
      simp only [proj, Category.assoc, Pi.lift_π]
      congr 1
      apply Fin.ext
      simp only [succAbove_val]
      split_ifs <;> simp_all [Fin.val_castSucc, Fin.val_pred] <;> omega
    exact congrArg (fun φ : pow U (n + 2) ⟶ pow U n => (F.map φ.op).hom x) hmor
  -- 2. Functoriality: mapF (𝟙 U) = id
  have hmap_id : ∀ (U : C) (n : ℕ) (x : F.obj (op (pow U n))), mapF (𝟙 U) n x = x := by
    intro U n x
    have hpi : (Limits.Pi.map fun _ : Fin (n + 1) => 𝟙 U) = 𝟙 (pow U n) :=
      Pi.hom_ext _ _ fun k => by rw [Limits.Pi.map_π, Category.comp_id, Category.id_comp]
    change (F.map (Limits.Pi.map fun _ : Fin (n + 1) => 𝟙 U).op).hom x = x
    rw [hpi, hF_id]
  -- 3. Functoriality: mapF (f ≫ g) = mapF f ∘ mapF g
  have hmap_comp : ∀ {U V W : C} (f : U ⟶ V) (g : V ⟶ W) (n : ℕ) (x : F.obj (op (pow W n))),
      mapF (f ≫ g) n x = mapF f n (mapF g n x) := by
    intro U V W f g n x
    have hpi : (Limits.Pi.map fun _ : Fin (n + 1) => f ≫ g) =
        (Limits.Pi.map fun _ : Fin (n + 1) => f) ≫ (Limits.Pi.map fun _ : Fin (n + 1) => g) :=
      Pi.hom_ext _ _ fun k => by simp
    simp only [mapF, hpi, hF_comp]
  -- 4. Naturality of d
  have hmap_d : ∀ {U V : C} (f : U ⟶ V) (n : ℕ) (x : F.obj (op (pow V n))),
      mapF f (n + 1) (d V n x) = d U n (mapF f n x) := by
    intro U V f n x
    rw [hd_apply, hd_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    congr 1
    simp only [mapF, ← hF_comp]
    have hmor : (Limits.Pi.map fun _ : Fin (n + 2) => f) ≫ proj V n i =
        proj U n i ≫ (Limits.Pi.map fun _ : Fin (n + 1) => f) :=
      Pi.hom_ext _ _ fun k => by simp [proj]
    exact congrArg (fun φ : pow U (n + 1) ⟶ pow V n => (F.map φ.op).hom x) hmor
  -- 5. Prism homotopy between mapF f and mapF g
  have hhomotopy : ∀ {U V : C} (f g : U ⟶ V),
      ∃ h : (n : ℕ) → (F.obj (op (pow V (n + 1))) : Type _) →+ (F.obj (op (pow U n)) : Type _),
        (∀ x, mapF g 0 x - mapF f 0 x = h 0 (d V 0 x)) ∧
        (∀ n x, mapF g (n + 1) x - mapF f (n + 1) x = h (n + 1) (d V (n + 1) x) + d U n (h n x)) := by
    intro U V f g
    let σ (n : ℕ) (j : Fin (n + 1)) : pow U n ⟶ pow V (n + 1) :=
      Pi.lift fun k : Fin (n + 2) =>
        Pi.π (fun _ : Fin (n + 1) => U) (repeatIdx j k) ≫ (if k.val ≤ j.val then f else g)
    let h (n : ℕ) : (F.obj (op (pow V (n + 1))) : Type _) →+ (F.obj (op (pow U n)) : Type _) :=
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • (F.map (σ n j).op).hom
    have hh_apply : ∀ n x, h n x = ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val • (F.map (σ n j).op).hom x :=
      fun n x => by simp [h]
    refine ⟨h, ?_, ?_⟩
    · intro x
      rw [hh_apply, hd_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        one_smul, neg_one_zsmul, map_add, map_neg, ← hF_comp]
      have h0 : σ 0 0 ≫ proj V 0 0 = Limits.Pi.map fun _ : Fin 1 => g := by
        refine Pi.hom_ext _ _ fun k => ?_
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        simp [σ, proj, repeatIdx]
      have h1 : σ 0 0 ≫ proj V 0 1 = Limits.Pi.map fun _ : Fin 1 => f := by
        refine Pi.hom_ext _ _ fun k => ?_
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        simp [σ, proj, repeatIdx]
      rw [h0, h1, sub_eq_add_neg]
    · intro n x
      -- Compute h (n + 1) (d V (n + 1) x) by splitting (j, i) into i = j, i = j+1, i < j, i > j+1
      rw [hh_apply, hd_apply, hd_apply, hh_apply]
      simp_rw [map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add, ← hF_comp]
      let T : Fin (n + 2) → Fin (n + 3) → F.obj (op (pow U (n + 1))) :=
        fun j i => (-1 : ℤ) ^ (j.val + i.val) • (F.map (σ (n + 1) j ≫ proj V (n + 1) i).op).hom x
      let D : Fin (n + 2) → Fin (n + 1) → F.obj (op (pow U (n + 1))) :=
        fun i j => (-1 : ℤ) ^ (i.val + j.val) • (F.map (proj U n i ≫ σ n j).op).hom x
      have hT_eq : ∀ j i, (-1 : ℤ) ^ (j.val + i.val) •
          (F.map (σ (n + 1) j ≫ proj V (n + 1) i).op).hom x = T j i := fun _ _ => rfl
      have hD_eq : ∀ i j, (-1 : ℤ) ^ (i.val + j.val) •
          (F.map (proj U n i ≫ σ n j).op).hom x = D i j := fun _ _ => rfl
      have hdiag_f : ∀ j : Fin (n + 1),
          σ (n + 1) j.castSucc ≫ proj V (n + 1) j.castSucc.succ =
          σ (n + 1) j.succ ≫ proj V (n + 1) j.castSucc.succ := fun j =>
        Pi.hom_ext _ _ fun k => by
          simp only [σ, proj, Category.assoc, Pi.lift_π]
          rw [repeatIdx_succAbove_eq j k, if_congr (cond_succAbove_mid j k) rfl rfl]
      have hbound0 : σ (n + 1) 0 ≫ proj V (n + 1) 0 = Limits.Pi.map fun _ : Fin (n + 2) => g :=
        Pi.hom_ext _ _ fun k => by
          simp only [σ, proj, Category.assoc, Pi.lift_π, Limits.Pi.map_π]
          have h1 : ¬((Fin.succAbove (0 : Fin (n + 3)) k).val ≤ (0 : Fin (n + 2)).val) := by
            simp [Fin.succAbove]
          have h2 : repeatIdx (0 : Fin (n + 2)) (Fin.succAbove (0 : Fin (n + 3)) k) = k := by
            apply Fin.ext; rw [repeatIdx_val]; simp [Fin.succAbove]
          rw [if_neg h1, h2]
      have hbound1 : σ (n + 1) (Fin.last (n + 1)) ≫ proj V (n + 1) (Fin.last (n + 2)) =
          Limits.Pi.map fun _ : Fin (n + 2) => f :=
        Pi.hom_ext _ _ fun k => by
          simp only [σ, proj, Category.assoc, Pi.lift_π, Limits.Pi.map_π]
          have h1 : (Fin.succAbove (Fin.last (n + 2)) k).val ≤ (Fin.last (n + 1)).val := by
            have : k.castSucc < Fin.last (n + 2) := k.castSucc_lt_last
            simp [Fin.succAbove, this, Fin.val_last]; omega
          have h2 : repeatIdx (Fin.last (n + 1)) (Fin.succAbove (Fin.last (n + 2)) k) = k := by
            apply Fin.ext; rw [repeatIdx_val, if_pos h1]
            have : k.castSucc < Fin.last (n + 2) := k.castSucc_lt_last
            simp [Fin.succAbove, this]
          rw [if_pos h1, h2]
      have hlt_eq : ∀ (j : Fin (n + 2)) (i : Fin (n + 3)) (hij : i.val < j.val),
          σ (n + 1) j ≫ proj V (n + 1) i =
          proj U n ⟨i.val, by have := j.isLt; omega⟩ ≫
            σ n ⟨j.val - 1, by have := j.isLt; omega⟩ := fun j i hij =>
        Pi.hom_ext _ _ fun k => by
          simp only [σ, proj, Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
          rw [repeatIdx_succAbove_lt hij k]
          congr 1
          exact if_congr (cond_succAbove_lt hij k) rfl rfl
      have hgt_eq : ∀ (j : Fin (n + 2)) (i : Fin (n + 3)) (hij : j.val + 1 < i.val),
          σ (n + 1) j ≫ proj V (n + 1) i =
          proj U n ⟨i.val - 1, by have := i.isLt; omega⟩ ≫
            σ n ⟨j.val, by have hi := i.isLt; have hj := j.isLt; change j.val + 1 < i.val at hij; omega⟩ := fun j i hij =>
        Pi.hom_ext _ _ fun k => by
          simp only [σ, proj, Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
          rw [repeatIdx_succAbove_gt hij k]
          congr 1
          exact if_congr (cond_succAbove_gt hij k) rfl rfl
      -- Compute sum of T over all (j, i) as diagonal + off-diagonal
      change mapF g (n + 1) x - mapF f (n + 1) x =
        (∑ j : Fin (n + 2), ∑ i : Fin (n + 3), T j i) +
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 1), D i j)
      -- Split each row into i = j.castSucc, i = j.succ, and rest (i < j ∨ i > j+1)
      let P_lt : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ.filter fun p => p.2.val < p.1.val
      let P_gt : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ.filter fun p => p.1.val + 1 < p.2.val
      let P_d0 : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ.filter fun p => p.2.val = p.1.val
      let P_d1 : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ.filter fun p => p.2.val = p.1.val + 1
      have hpartT : ∑ j : Fin (n + 2), ∑ i : Fin (n + 3), T j i =
          (∑ p ∈ P_d0, T p.1 p.2) + (∑ p ∈ P_d1, T p.1 p.2) +
          (∑ p ∈ P_lt, T p.1 p.2) + (∑ p ∈ P_gt, T p.1 p.2) := by
        rw [← Fintype.sum_prod_type (fun p : Fin (n + 2) × Fin (n + 3) => T p.1 p.2)]
        have hunion : (Finset.univ : Finset (Fin (n + 2) × Fin (n + 3))) =
            ((P_d0 ∪ P_d1) ∪ P_lt) ∪ P_gt := by
          ext p; simp [P_d0, P_d1, P_lt, P_gt]; omega
        rw [hunion]
        rw [Finset.sum_union (by simp [Finset.disjoint_left, P_d0, P_d1, P_lt, P_gt]; omega)]
        rw [Finset.sum_union (by simp [Finset.disjoint_left, P_d0, P_d1, P_lt]; omega)]
        rw [Finset.sum_union (by simp [Finset.disjoint_left, P_d0, P_d1]; omega)]
      have hsum_d0 : ∑ p ∈ P_d0, T p.1 p.2 = ∑ j : Fin (n + 2), T j j.castSucc :=
        Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p1 hp1 p2 hp2 h => Prod.ext h (Fin.ext (by
            have h1 := (Finset.mem_filter.mp hp1).2
            have h2 := (Finset.mem_filter.mp hp2).2
            have := congrArg Fin.val h; omega)))
          (fun j _ => ⟨(j, j.castSucc), by simp [P_d0], rfl⟩)
          (fun p hp => by
            have heq : p.2 = p.1.castSucc := Fin.ext (Finset.mem_filter.mp hp).2
            rw [heq])
      have hsum_d1 : ∑ p ∈ P_d1, T p.1 p.2 = ∑ j : Fin (n + 2), T j j.succ :=
        Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p1 hp1 p2 hp2 h => Prod.ext h (Fin.ext (by
            have h1 := (Finset.mem_filter.mp hp1).2
            have h2 := (Finset.mem_filter.mp hp2).2
            have := congrArg Fin.val h; omega)))
          (fun j _ => ⟨(j, j.succ), by simp [P_d1], rfl⟩)
          (fun p hp => by
            have heq : p.2 = p.1.succ := Fin.ext (Finset.mem_filter.mp hp).2
            rw [heq])
      have htelescope : (∑ j : Fin (n + 2), T j j.castSucc) + (∑ j : Fin (n + 2), T j j.succ) =
          mapF g (n + 1) x - mapF f (n + 1) x := by
        rw [Fin.sum_univ_succ (fun j : Fin (n + 2) => T j j.castSucc)]
        rw [Fin.sum_univ_castSucc (fun j : Fin (n + 2) => T j j.succ)]
        have hcancel : (∑ j : Fin (n + 1), T j.succ j.succ.castSucc) +
            (∑ j : Fin (n + 1), T j.castSucc j.castSucc.succ) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j _ => ?_
          dsimp only [T]
          have h1 : j.succ.castSucc = j.castSucc.succ := rfl
          rw [h1, ← hdiag_f j]
          have hpow1 : (-1 : ℤ) ^ (j.succ.val + j.castSucc.succ.val) = 1 := by
            have he : j.succ.val + j.castSucc.succ.val = 2 * (j.val + 1) := by dsimp; omega
            rw [he, pow_mul]; norm_num
          have hpow2 : (-1 : ℤ) ^ (j.castSucc.val + j.castSucc.succ.val) = -1 := by
            have he : j.castSucc.val + j.castSucc.succ.val = 2 * j.val + 1 := by dsimp; omega
            rw [he, pow_succ, pow_mul]; norm_num
          rw [hpow1, hpow2, one_smul, neg_one_zsmul, add_neg_cancel]
        have hT0 : T 0 (0 : Fin (n + 2)).castSucc = mapF g (n + 1) x := by
          dsimp only [T]
          have : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := rfl
          rw [this, hbound0]; simp [mapF]
        have hTlast : T (Fin.last (n + 1)) (Fin.last (n + 1)).succ = - mapF f (n + 1) x := by
          dsimp only [T]
          have : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
          rw [this, hbound1]
          have hpow : (-1 : ℤ) ^ ((Fin.last (n + 1)).val + (Fin.last (n + 2)).val) = -1 := by
            have he : (Fin.last (n + 1)).val + (Fin.last (n + 2)).val = 2 * (n + 1) + 1 := by
              simp [Fin.val_last]; omega
            rw [he, pow_succ, pow_mul]; norm_num
          rw [hpow, neg_one_zsmul]
        rw [hT0, hTlast]
        calc mapF g (n + 1) x + ∑ j : Fin (n + 1), T j.succ j.succ.castSucc +
              (∑ j : Fin (n + 1), T j.castSucc j.castSucc.succ + -mapF f (n + 1) x)
            = mapF g (n + 1) x - mapF f (n + 1) x +
              ((∑ j : Fin (n + 1), T j.succ j.succ.castSucc) +
               (∑ j : Fin (n + 1), T j.castSucc j.castSucc.succ)) := by abel
          _ = mapF g (n + 1) x - mapF f (n + 1) x := by rw [hcancel, add_zero]
      -- Off-diagonal cancels with ∑ i, ∑ j, D i j!
      have hD_split : ∑ i : Fin (n + 2), ∑ j : Fin (n + 1), D i j =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 1) => p.1.val ≤ p.2.val), D p.1 p.2) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 1) => ¬(p.1.val ≤ p.2.val)), D p.1 p.2) := by
        rw [← Fintype.sum_prod_type (fun p : Fin (n + 2) × Fin (n + 1) => D p.1 p.2)]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Fin (n + 2) × Fin (n + 1) => p.1.val ≤ p.2.val) (fun p => D p.1 p.2)).symm
      have hcancel_lt : (∑ p ∈ P_lt, T p.1 p.2) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 1) => p.1.val ≤ p.2.val), D p.1 p.2) = 0 := by
        have hneg : ∑ p ∈ P_lt, T p.1 p.2 =
            - ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 1) => p.1.val ≤ p.2.val), D p.1 p.2 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun p hp => (⟨p.2.val, by have := (Finset.mem_filter.mp hp).2; omega⟩,
            ⟨p.1.val - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩)) ?_ ?_ ?_ ?_
          · intro p hp
            have hlt := (Finset.mem_filter.mp hp).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro p1 hp1 p2 hp2 heq
            have h1 := (Finset.mem_filter.mp hp1).2
            have h2 := (Finset.mem_filter.mp hp2).2
            simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq.1)
          · intro q hq
            have hle := (Finset.mem_filter.mp hq).2
            refine ⟨(q.2.succ, q.1.castSucc), by simp [P_lt]; omega, ?_⟩
            ext <;> simp
          · intro p hp
            have hlt := (Finset.mem_filter.mp hp).2
            dsimp only [T, D]
            rw [hlt_eq p.1 p.2 hlt]
            have he : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
            rw [he, pow_succ, mul_neg, mul_one, neg_smul]
        rw [hneg, neg_add_cancel]
      have hcancel_gt : (∑ p ∈ P_gt, T p.1 p.2) +
          (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 1) => ¬(p.1.val ≤ p.2.val)), D p.1 p.2) = 0 := by
        have hneg : ∑ p ∈ P_gt, T p.1 p.2 =
            - ∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 1) => ¬(p.1.val ≤ p.2.val)), D p.1 p.2 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun p hp => (⟨p.2.val - 1, by have := (Finset.mem_filter.mp hp).2; omega⟩,
            ⟨p.1.val, by have := (Finset.mem_filter.mp hp).2; omega⟩)) ?_ ?_ ?_ ?_
          · intro p hp
            have hgt := (Finset.mem_filter.mp hp).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro p1 hp1 p2 hp2 heq
            have h1 := (Finset.mem_filter.mp hp1).2
            have h2 := (Finset.mem_filter.mp hp2).2
            simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
            exact Prod.ext (Fin.ext heq.2) (Fin.ext (by omega))
          · intro q hq
            have hgt : q.2.val < q.1.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hq).2
            refine ⟨(q.2.castSucc, q.1.succ), by simp [P_gt]; omega, ?_⟩
            ext <;> simp
          · intro p hp
            have hgt := (Finset.mem_filter.mp hp).2
            dsimp only [T, D]
            rw [hgt_eq p.1 p.2 hgt]
            have he : p.1.val + p.2.val = ((p.2.val - 1) + p.1.val) + 1 := by omega
            rw [he, pow_succ, mul_neg, mul_one, neg_smul]
        rw [hneg, neg_add_cancel]
      rw [hpartT, hsum_d0, hsum_d1, htelescope, hD_split]
      calc mapF g (n + 1) x - mapF f (n + 1) x
          = mapF g (n + 1) x - mapF f (n + 1) x +
            ((∑ p ∈ P_lt, T p.1 p.2) +
             (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 1) => p.1.val ≤ p.2.val), D p.1 p.2)) +
            ((∑ p ∈ P_gt, T p.1 p.2) +
             (∑ p ∈ Finset.univ.filter (fun p : Fin (n + 2) × Fin (n + 1) => ¬(p.1.val ≤ p.2.val)), D p.1 p.2)) := by
            rw [hcancel_lt, hcancel_gt, add_zero, add_zero]
        _ = _ := by abel
  -- 6. Split cover acyclicity via extra degeneracy inserting s : ⊤_ C ⟶ U at coordinate 0
  have hsplit : ∀ (U : C) (s : ⊤_ C ⟶ U),
      (∀ x, d U 0 (aug U x) = 0) ∧
      (∀ x, aug U x = 0 → x = 0) ∧
      (∀ y, d U 0 y = 0 → ∃ x, aug U x = y) ∧
      (∀ (n : ℕ) (y : F.obj (op (pow U (n + 1)))), d U (n + 1) y = 0 → ∃ x, d U n x = y) := by
    intro U s
    let s0 : ⊤_ C ⟶ pow U 0 := Pi.lift fun _ => s
    let σ0 (n : ℕ) : pow U n ⟶ pow U (n + 1) :=
      Pi.lift (f := fun _ : Fin (n + 2) => U) fun k : Fin (n + 2) =>
        if hk : k.val = 0 then (terminal.from (pow U n) ≫ s : pow U n ⟶ U)
        else (Pi.π (fun _ : Fin (n + 1) => U) ⟨k.val - 1, by have := k.isLt; omega⟩ : pow U n ⟶ U)
    have hcomp_s0 : s0 ≫ terminal.from (pow U 0) = 𝟙 (⊤_ C) := terminal.hom_ext _ _
    have hσ0_0 : ∀ n, σ0 n ≫ proj U n 0 = 𝟙 (pow U n) := fun n =>
      Pi.hom_ext _ _ fun k => by
        simp only [σ0, proj, Category.assoc, Pi.lift_π, Category.id_comp]
        have hne : (Fin.succAbove (0 : Fin (n + 2)) k).val ≠ 0 := by rw [succAbove_val]; simp
        rw [dif_neg hne]
        congr 1
    have hσ0_succ : ∀ n (i : Fin (n + 2)),
        σ0 (n + 1) ≫ proj U (n + 1) i.succ = proj U n i ≫ σ0 n := fun n i =>
      Pi.hom_ext _ _ fun k => by
        simp only [σ0, proj, Category.assoc, Pi.lift_π]
        by_cases hk0 : k.val = 0
        · have hv : (i.succ.succAbove k).val = 0 := by rw [succAbove_val]; simp [hk0]
          rw [dif_pos hv, dif_pos hk0]
          have := terminal.hom_ext (proj U n i ≫ terminal.from (pow U n)) (terminal.from (pow U (n + 1)))
          calc terminal.from (pow U (n + 1)) ≫ s
              = (proj U n i ≫ terminal.from (pow U n)) ≫ s := congrArg (· ≫ s) this.symm
            _ = proj U n i ≫ terminal.from (pow U n) ≫ s := Category.assoc _ _ _
        · have hv : (i.succ.succAbove k).val ≠ 0 := by rw [succAbove_val]; split_ifs <;> omega
          rw [dif_neg hv, dif_neg hk0]
          simp only [Pi.lift_π]
          congr 1; apply Fin.ext
          show (i.succ.succAbove k).val - 1 = (i.succAbove ⟨k.val - 1, _⟩).val
          rw [succAbove_val, succAbove_val]
          simp only [Fin.val_succ]; split_ifs <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      rw [hd_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
        neg_one_zsmul, aug, ← hF_comp]
      have h0 := terminal.hom_ext (proj U 0 0 ≫ terminal.from (pow U 0)) (terminal.from (pow U 1))
      have h1 := terminal.hom_ext (proj U 0 1 ≫ terminal.from (pow U 0)) (terminal.from (pow U 1))
      rw [h0, h1, add_neg_cancel]
    · intro x hx
      have h := congrArg (F.map s0.op).hom hx
      rw [map_zero] at h
      simp only [aug, ← hF_comp, hcomp_s0, hF_id] at h
      exact h
    · intro y hy
      refine ⟨(F.map s0.op).hom y, ?_⟩
      have hd0 : (F.map (proj U 0 0).op).hom y = (F.map (proj U 0 1).op).hom y := by
        rw [hd_apply, Fin.sum_univ_two] at hy
        simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul] at hy
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      have hcomp := congrArg (F.map (σ0 0).op).hom hd0
      simp only [← hF_comp, hσ0_0, hF_id] at hcomp
      have h1 : σ0 0 ≫ proj U 0 1 = terminal.from (pow U 0) ≫ s0 :=
        Pi.hom_ext _ _ fun k => by
          have hk : k = 0 := Fin.eq_zero k
          subst hk
          simp [σ0, proj, s0, Fin.succAbove]
      rw [h1, hF_comp] at hcomp
      exact hcomp.symm
    · intro n y hy
      refine ⟨(F.map (σ0 n).op).hom y, ?_⟩
      have h := congrArg (F.map (σ0 (n + 1)).op).hom hy
      rw [map_zero, hd_apply, map_sum, Fin.sum_univ_succ] at h
      simp only [map_zsmul, ← hF_comp, hσ0_0, hF_id, Fin.val_zero, pow_zero, one_smul] at h
      have hrest : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.succ.val •
            (F.map (σ0 (n + 1) ≫ proj U (n + 1) i.succ).op).hom y = - d U n ((F.map (σ0 n).op).hom y) := by
        rw [hd_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hσ0_succ n i, hF_comp, Fin.val_succ, pow_succ]
        simp [neg_smul]
      rw [hrest] at h
      exact (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])).symm
  exact ⟨hd2, hmap_id, hmap_comp, hmap_d, hhomotopy, hsplit⟩

end OMA_mo_356923_proof

theorem OMA.solution : type_of% @OMA.S_mo_356923.main :=
  fun F => OMA_mo_356923_proof.main_proof F
