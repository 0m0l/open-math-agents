import OMAStatements.S_mo_439133
import Mathlib

namespace OMA.R_mo_439133_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_439133

/-- The invariant-subset product gives a commutative, associative product of class functions. -/
def H1 : Prop :=
  (∀ {a b : Nat} (f : Equiv.Perm (Fin a) → Int) (g : Equiv.Perm (Fin b) → Int),
    IsClassFun f → IsClassFun g → IsClassFun (indProd f g)) ∧
  (∀ {a b : Nat} (f : Equiv.Perm (Fin a) → Int) (g : Equiv.Perm (Fin b) → Int),
    IsClassFun f → IsClassFun g → ∀ π : Equiv.Perm (Fin (b + a)),
    indProd f g (Equiv.permCongr (finCongr (Nat.add_comm a b)).symm π) = indProd g f π) ∧
  (∀ {a b c : Nat} (f : Equiv.Perm (Fin a) → Int) (g : Equiv.Perm (Fin b) → Int)
    (h : Equiv.Perm (Fin c) → Int), IsClassFun f → IsClassFun g → IsClassFun h →
    ∀ π : Equiv.Perm (Fin (a + (b + c))),
      indProd (indProd f g) h (Equiv.permCongr (finCongr (Nat.add_assoc a b c)).symm π) =
        indProd f (indProd g h) π)

/-- Reordering the blocks and removing empty blocks preserves the Young character. -/
def H2 : Prop :=
  ∀ (a : List Nat) (π : Equiv.Perm (Fin a.sum)),
    ∃ h : (normPart a).sum = a.sum,
      youngChar (normPart a) (Equiv.permCongr (finCongr h).symm π) = youngChar a π

/-- The enumerator gives exactly the normalized compositions of the specified weight. -/
def H3 : Prop :=
  ∀ (d : Nat) (p : List Nat),
    p ∈ partsOf d ↔ ∃ a : List Nat, a.sum = d ∧ normPart a = p

/-- A finite coefficient identity in the complete homogeneous basis in degree four. -/
def H4 : Prop :=
  ∀ p : List Nat,
    symMul 2 2 (schur [2]) (schur [1, 1]) p = schur [3, 1] p + schur [2, 1, 1] p

section

private theorem permCast_trans {a b c : Nat} (h : a = b) (k : b = c)
    (π : Equiv.Perm (Fin a)) :
    Equiv.permCongr (finCongr k) (Equiv.permCongr (finCongr h) π) =
      Equiv.permCongr (finCongr (h.trans k)) π := by
  subst b; subst c
  ext i
  rfl

private theorem permCast_same {a : Nat} (h : a = a) (π : Equiv.Perm (Fin a)) :
    Equiv.permCongr (finCongr h) π = π := by
  ext i
  rfl

private theorem permCast_symm {a b : Nat} (h : a = b) (π : Equiv.Perm (Fin b)) :
    Equiv.permCongr (finCongr h).symm π = Equiv.permCongr (finCongr h.symm) π := by
  subst b
  ext i
  rfl

private theorem norm_sum (a : List Nat) : (normPart a).sum = a.sum := by
  have insert_sum (n : Nat) (l : List Nat) : (insertSorted n l).sum = n + l.sum := by
    induction l with
    | nil => simp [insertSorted]
    | cons b l ih =>
      simp only [insertSorted, List.sum_cons]
      split <;> simp only [List.sum_cons, ih] <;> omega
  induction a with
  | nil => rfl
  | cons b l ih =>
    simp only [normPart, List.sum_cons]
    split <;> simp_all [insert_sum]

private theorem part_sum (h3 : H3) {d : Nat} {p : List Nat} (hp : p ∈ partsOf d) :
    p.sum = d := by
  obtain ⟨a, ha, rfl⟩ := (h3 d p).mp hp
  exact (norm_sum a).trans ha

private theorem norm_mem (h3 : H3) (a : List Nat) : normPart a ∈ partsOf a.sum :=
  (h3 _ _).mpr ⟨a, rfl, rfl⟩

private theorem young_class (h1 : H1) (a : List Nat) : IsClassFun (youngChar a) := by
  induction a with
  | nil =>
    change IsClassFun (trivChar 0)
    intro σ π
    rfl
  | cons b l ih => exact h1.1 _ _ (by intro σ π; rfl) ih

private theorem ind_cast {a b c e : Nat} (ha : a = c) (hb : b = e)
    (f : Equiv.Perm (Fin a) → Int) (g : Equiv.Perm (Fin b) → Int)
    (π : Equiv.Perm (Fin (c + e))) :
    indProd (fun σ => f (Equiv.permCongr (finCongr ha).symm σ))
      (fun τ => g (Equiv.permCongr (finCongr hb).symm τ)) π =
    indProd f g (Equiv.permCongr (finCongr (congrArg₂ (· + ·) ha hb)).symm π) := by
  subst c; subst e
  simp only [permCast_symm, permCast_same]

private theorem ind_unit_left {a : Nat} (f : Equiv.Perm (Fin a) → Int)
    (π : Equiv.Perm (Fin (0 + a))) :
    indProd (trivChar 0) f π = f (Equiv.permCongr (finCongr (Nat.zero_add a)) π) := by
  unfold indProd
  classical
  have h (x : Fin (0 + a)) : x ∈ (∅ : Finset (Fin (0 + a))) ↔ π x ∈ (∅ : Finset _) := by simp
  rw [Finset.sum_eq_single (∅ : Finset (Fin (0 + a)))]
  · rw [dif_pos ⟨Finset.card_empty, h⟩]
    let r := finCongr (Nat.zero_add a)
    rw [show restrictPerm π (∅ : Finset (Fin (0 + a)))ᶜ _ _ = Equiv.permCongr r π from by
      let e : Fin a ≃ ↥((∅ : Finset (Fin (0 + a)))ᶜ) :=
        (((∅ : Finset (Fin (0 + a)))ᶜ).orderIsoOfFin (by simp)).toEquiv
      have he : ∀ i : Fin a, (e i).val = r.symm i := by
        have hh : StrictMono (fun i : Fin a => (e i).val) :=
          (((∅ : Finset (Fin (0 + a)))ᶜ).orderIsoOfFin (by simp)).strictMono
        have hr : StrictMono (fun i : Fin (0 + a) => r i) := fun _ _ hij => hij
        intro i
        exact r.injective ((congrFun (hr.comp hh).eq_id i).trans (r.apply_symm_apply i).symm)
      apply Equiv.ext
      intro i
      apply e.injective
      change e (e.symm _) = _
      rw [e.apply_symm_apply]
      apply Subtype.ext
      change π (e i).val = (e (r (π (r.symm i)))).val
      rw [he, he, r.symm_apply_apply]]
    change 1 * f (Equiv.permCongr r π) = f (Equiv.permCongr r π)
    exact one_mul _
  · intro A _ hA
    exact dif_neg (fun h' => hA (Finset.card_eq_zero.mp h'.1))
  · simp

private theorem young_append (h1 : H1) (α β : List Nat)
    (π : Equiv.Perm (Fin (α ++ β).sum)) :
    indProd (youngChar α) (youngChar β) (Equiv.permCongr (finCongr List.sum_append) π) =
      youngChar (α ++ β) π := by
  induction α with
  | nil =>
    change indProd (trivChar 0) (youngChar β)
      (Equiv.permCongr (finCongr (Nat.zero_add β.sum).symm) (π : Equiv.Perm (Fin β.sum))) =
        youngChar β π
    rw [ind_unit_left, permCast_trans, permCast_same]
  | cons a α ih =>
    let h : (a :: α ++ β).sum = a + (α.sum + β.sum) :=
      congrArg (a + ·) (List.sum_append : (α ++ β).sum = α.sum + β.sum)
    change indProd (indProd (trivChar a) (youngChar α)) (youngChar β)
      (Equiv.permCongr (finCongr List.sum_append) π) =
      indProd (trivChar a) (youngChar (α ++ β)) π
    calc
      _ = indProd (indProd (trivChar a) (youngChar α)) (youngChar β)
          (Equiv.permCongr (finCongr (Nat.add_assoc a α.sum β.sum)).symm
            (Equiv.permCongr (finCongr h) π)) := by
        rw [permCast_symm, permCast_trans]
        rfl
      _ = indProd (trivChar a) (indProd (youngChar α) (youngChar β))
          (Equiv.permCongr (finCongr h) π) :=
        h1.2.2 _ _ _ (by intro σ τ; rfl) (young_class h1 α) (young_class h1 β) _
      _ = _ := by
        have hc := ind_cast (rfl : a = a)
          (List.sum_append.symm : α.sum + β.sum = (α ++ β).sum)
          (trivChar a) (indProd (youngChar α) (youngChar β)) π
        rw [permCast_symm (congrArg₂ (· + ·) (rfl : a = a)
          (List.sum_append.symm : α.sum + β.sum = (α ++ β).sum)) π] at hc
        have hf : (fun τ : Equiv.Perm (Fin (α ++ β).sum) =>
            indProd (youngChar α) (youngChar β)
              (Equiv.permCongr (finCongr (List.sum_append : (α ++ β).sum = _)) τ)) =
            youngChar (α ++ β) := funext ih
        simp only [permCast_symm, permCast_same] at hc
        exact hc.symm.trans (congrArg (fun g => indProd (trivChar a) g π) hf)

private theorem ind_bisum {a b : Nat} {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (f : ι → Equiv.Perm (Fin a) → Int) (g : κ → Equiv.Perm (Fin b) → Int)
    (π : Equiv.Perm (Fin (a + b))) :
    indProd (fun σ => ∑ i ∈ s, f i σ) (fun τ => ∑ j ∈ t, g j τ) π =
      ∑ i ∈ s, ∑ j ∈ t, indProd (f i) (g j) π := by
  classical
  let F (A : Finset (Fin (a + b))) (i : ι) (j : κ) :=
    if h : A.card = a ∧ ∀ x, x ∈ A ↔ π x ∈ A then
      f i (restrictPerm π A h.1 h.2) *
        g j (restrictPerm π Aᶜ (by rw [Finset.card_compl, Fintype.card_fin, h.1]; omega)
          (fun x => by simp [Finset.mem_compl, h.2 x]))
    else 0
  calc
    _ = ∑ A : Finset (Fin (a + b)), ∑ i ∈ s, ∑ j ∈ t, F A i j := by
      unfold indProd
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : A.card = a ∧ ∀ x, x ∈ A ↔ π x ∈ A
      · simp only [F, dif_pos h, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      · simp [F, h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      rfl

private theorem ind_scale {a b : Nat} (x y : Int) (f : Equiv.Perm (Fin a) → Int)
    (g : Equiv.Perm (Fin b) → Int) (π : Equiv.Perm (Fin (a + b))) :
    indProd (fun σ => x * f σ) (fun τ => y * g τ) π = x * y * indProd f g π := by
  classical
  unfold indProd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  split <;> simp only [*, mul_zero] <;> ring

private theorem eval_finite_sum {ι : Type} (s : Finset ι) (f : ι → List Nat → Int)
    (d : Nat) (π : Equiv.Perm (Fin d)) :
    evalChar d (fun p => ∑ i ∈ s, f i p) π = ∑ i ∈ s, evalChar d (f i) π := by
  classical
  unfold evalChar
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.sum = d <;> simp [hp, Finset.sum_mul]

private theorem eval_delta (d : Nat) (p : List Nat) (c : Int) (π : Equiv.Perm (Fin d))
    (hp : p ∈ partsOf d) (hs : p.sum = d) :
    evalChar d (fun q => if p = q then c else 0) π =
      c * youngChar p (Equiv.permCongr (finCongr hs).symm π) := by
  classical
  unfold evalChar
  rw [Finset.sum_eq_single_of_mem p hp]
  · simp [hs]
  · intro q _ hq
    simp [Ne.symm hq]

private theorem eval_zero (d : Nat) (π : Equiv.Perm (Fin d)) :
    evalChar d (fun _ => 0) π = 0 := by
  classical
  unfold evalChar
  apply Finset.sum_eq_zero
  intro p _
  split <;> simp

private theorem norm_cast (h2 : H2) (a : List Nat) {d : Nat} (ha : a.sum = d)
    (π : Equiv.Perm (Fin d)) :
    youngChar (normPart a) (Equiv.permCongr (finCongr ((norm_sum a).trans ha)).symm π) =
      youngChar a (Equiv.permCongr (finCongr ha).symm π) := by
  obtain ⟨h, hh⟩ := h2 a (Equiv.permCongr (finCongr ha).symm π)
  rw [← hh]
  simp only [permCast_symm, permCast_trans]

private theorem young_mul (h1 : H1) (h2 : H2) {a b : Nat} (p q : List Nat)
    (hp : p.sum = a) (hq : q.sum = b) (π : Equiv.Perm (Fin (a + b))) :
    let hsum : (p ++ q).sum = a + b := List.sum_append.trans (congrArg₂ (· + ·) hp hq)
    indProd (fun σ => youngChar p (Equiv.permCongr (finCongr hp).symm σ))
      (fun τ => youngChar q (Equiv.permCongr (finCongr hq).symm τ)) π =
    youngChar (normPart (p ++ q))
      (Equiv.permCongr (finCongr ((norm_sum (p ++ q)).trans hsum)).symm π) := by
  dsimp only
  rw [norm_cast h2 (p ++ q) (List.sum_append.trans (congrArg₂ (· + ·) hp hq)),
    ind_cast, ← young_append h1]
  simp only [permCast_symm, permCast_trans]

private theorem eval_mul (h1 : H1) (h2 : H2) (h3 : H3) (a b : Nat) (f g : List Nat → Int)
    (π : Equiv.Perm (Fin (a + b))) :
    evalChar (a + b) (symMul a b f g) π = indProd (evalChar a f) (evalChar b g) π := by
  classical
  let F (p : List Nat) (σ : Equiv.Perm (Fin a)) :=
    if hp : p.sum = a then f p * youngChar p (Equiv.permCongr (finCongr hp).symm σ) else 0
  let G (q : List Nat) (τ : Equiv.Perm (Fin b)) :=
    if hq : q.sum = b then g q * youngChar q (Equiv.permCongr (finCongr hq).symm τ) else 0
  change _ = indProd (fun σ => ∑ p ∈ partsOf a, F p σ) (fun τ => ∑ q ∈ partsOf b, G q τ) π
  rw [ind_bisum]
  unfold symMul
  rw [eval_finite_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [eval_finite_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have ha := part_sum h3 hp
  have hb := part_sum h3 hq
  have hs : (p ++ q).sum = a + b := List.sum_append.trans (congrArg₂ (· + ·) ha hb)
  have hm := norm_mem h3 (p ++ q)
  rw [hs] at hm
  simp only [F, G, dif_pos ha, dif_pos hb]
  rw [eval_delta _ _ _ _ hm ((norm_sum _).trans hs), ind_scale, young_mul h1 h2]

private theorem jt_sum (lam : List Nat) (σ : Equiv.Perm (Fin lam.length))
    (hv : ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)) :
    (List.ofFn (fun i : Fin lam.length =>
      ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)).sum = lam.sum := by
  have hcast : ∀ i : Fin lam.length,
      (((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat : Int) =
        (lam.get i : Int) + (σ i : Int) - (i : Int) := fun i =>
    Int.toNat_of_nonneg (sub_nonneg.mpr (hv i))
  have hperm : ∑ i : Fin lam.length, (σ i : Int) = ∑ i : Fin lam.length, (i : Int) :=
    Equiv.sum_comp σ (fun i => (i : Int))
  have hl : (List.ofFn lam.get).sum = lam.sum := by rw [List.ofFn_get]
  rw [List.sum_ofFn] at hl ⊢
  apply Int.ofNat_inj.mp
  push_cast
  simp_rw [hcast]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hperm, add_sub_cancel_right, ← Nat.cast_sum, hl,
    Nat.cast_list_sum]

private theorem eval_jt (h2 : H2) (h3 : H3) (lam : List Nat)
    (π : Equiv.Perm (Fin lam.sum)) : evalChar lam.sum (schur lam) π = jtChar lam π := by
  classical
  unfold schur jtChar
  rw [eval_finite_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hv : ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)
  · simp only [if_pos hv]
    let a := List.ofFn (fun i : Fin lam.length => ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)
    have ha : a.sum = lam.sum := jt_sum lam σ hv
    have hm := norm_mem h3 a
    rw [ha] at hm
    rw [dif_pos ha, eval_delta _ _ _ _ hm ((norm_sum a).trans ha), norm_cast h2 a ha]
  · simp only [if_neg hv, eval_zero]

private theorem eval_list (d : Nat) (lr : List (List Nat × Int))
    (π : Equiv.Perm (Fin d)) :
    evalChar d (fun p => (lr.map (fun nc => nc.2 * schur nc.1 p)).sum) π =
      (lr.map (fun nc => nc.2 * evalChar d (schur nc.1) π)).sum := by
  classical
  induction lr with
  | nil => simp [eval_zero]
  | cons nc lr ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    unfold evalChar
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp only [*, mul_zero, add_zero] <;> ring

private theorem eval_congr (d : Nat) (f g : List Nat → Int)
    (π : Equiv.Perm (Fin d)) (h : ∀ p ∈ partsOf d, f p = g p) :
    evalChar d f π = evalChar d g π := by
  unfold evalChar
  exact Finset.sum_congr rfl (fun p hp => by rw [h p hp])

private theorem schur_off_degree (lam p : List Nat) (h : p.sum ≠ lam.sum) : schur lam p = 0 := by
  classical
  unfold schur
  apply Finset.sum_eq_zero
  intro σ _
  split
  · rename_i hv
    split
    · rename_i he
      exact (h (he ▸ (norm_sum _).trans (jt_sum lam σ hv))).elim
    · rfl
  · rfl

private theorem eval_jt_cast (h2 : H2) (h3 : H3) (d : Nat) (lam : List Nat)
    (π : Equiv.Perm (Fin d)) : evalChar d (schur lam) π =
      if h : lam.sum = d then jtChar lam (Equiv.permCongr (finCongr h).symm π) else 0 := by
  split
  · rename_i h
    subst d
    rw [permCast_symm, permCast_same, eval_jt h2 h3]
  · rename_i h
    rw [← eval_zero d π]
    apply eval_congr
    intro p hp
    exact schur_off_degree lam p (fun he => h (he.symm.trans (part_sum h3 hp)))

private theorem restrict_one {n k : Nat} (A : Finset (Fin n)) (h : A.card = k)
    (v : ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin n)) x ∈ A) : restrictPerm 1 A h v = 1 := by
  apply Equiv.ext
  intro i
  let e := (A.orderIsoOfFin h).toEquiv
  change e.symm (e i) = i
  exact e.symm_apply_apply i

private theorem ind_at_one {a b : Nat} (f : Equiv.Perm (Fin a) → Int)
    (g : Equiv.Perm (Fin b) → Int) :
    indProd f g 1 = (Nat.choose (a + b) a : Int) * (f 1 * g 1) := by
  classical
  unfold indProd
  calc
    _ = ∑ A : Finset (Fin (a + b)), if A.card = a then f 1 * g 1 else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : A.card = a
      · have v : ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin (a + b))) x ∈ A := fun _ => Iff.rfl
        have hv : A.card = a ∧ ∀ x, x ∈ A ↔ (1 : Equiv.Perm (Fin (a + b))) x ∈ A := ⟨h, v⟩
        simp only [dif_pos hv, if_pos h, restrict_one]
      · rw [dif_neg (fun hv => h hv.1), if_neg h]
    _ = _ := by
      rw [← Finset.sum_filter]
      have h : (Finset.univ.filter (fun A : Finset (Fin (a + b)) => A.card = a)) =
          (Finset.univ : Finset (Fin (a + b))).powersetCard a := by
        ext A
        simp [Finset.mem_powersetCard_univ]
      rw [h, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]

private theorem perm_two_univ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} := by
  classical
  symm
  apply Finset.eq_univ_of_card
  rw [Fintype.card_perm, Fintype.card_fin]
  have h : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro he
    have hv := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) he
    simpa using hv
  simp [h]

private theorem degree_two_row : jtChar [2] 1 = 1 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin [2].length))) = {1} := by
    apply univ_eq_singleton_of_card_one
    simp
  unfold jtChar
  rw [hu, Finset.sum_singleton]
  change (Equiv.Perm.sign (1 : Equiv.Perm (Fin 1)) : Int) * youngChar [2] _ = 1
  simp only [map_one, Units.val_one, one_mul, Equiv.permCongr_refl]
  change indProd (trivChar 2) (trivChar 0) 1 = 1
  rw [ind_at_one]
  rfl

private theorem degree_two_column : jtChar [1, 1] 1 = 1 := by
  classical
  unfold jtChar
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin [1, 1].length))) =
    {1, Equiv.swap 0 1} := perm_two_univ
  rw [hu, Finset.sum_insert, Finset.sum_singleton]
  · change (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : Int) * youngChar [1, 1] _ +
        (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : Int) * youngChar [2, 0] _ = 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [map_one, Units.val_one, one_mul, Equiv.Perm.sign_swap hne,
      Units.val_neg, Equiv.permCongr_refl]
    change indProd (trivChar 1) (youngChar [1]) 1 +
      -1 * indProd (trivChar 2) (youngChar [0]) 1 = 1
    rw [ind_at_one, ind_at_one]
    change (Nat.choose 2 1 : Int) * (1 * indProd (trivChar 1) (trivChar 0) 1) +
      -1 * ((Nat.choose 2 2 : Int) * (1 * indProd (trivChar 0) (trivChar 0) 1)) = 1
    rw [ind_at_one, ind_at_one]
    rfl
  · intro h
    have he : (1 : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := Finset.mem_singleton.mp h
    have hv := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) he
    simpa using hv

private theorem degree_four : indProd (jtChar [2]) (jtChar [1, 1]) 1 = 6 := by
  rw [ind_at_one, degree_two_row, degree_two_column]
  rfl

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_439133.main := by
  intro h1 h2 h3 h4
  have hmul := eval_mul h1 h2 h3
  have hjt := eval_jt h2 h3
  have hp (lam mu : List Nat) (π : Equiv.Perm (Fin (lam.sum + mu.sum))) :
      indProd (jtChar lam) (jtChar mu) π =
        evalChar (lam.sum + mu.sum) (symMul lam.sum mu.sum (schur lam) (schur mu)) π := by
    rw [hmul]
    simp only [funext (hjt lam), funext (hjt mu)]
  have hlr (lam mu : List Nat) (lr : List (List Nat × Int))
      (h : ∀ p ∈ partsOf (lam.sum + mu.sum),
        symMul lam.sum mu.sum (schur lam) (schur mu) p =
          (lr.map (fun nc => nc.2 * schur nc.1 p)).sum)
      (π : Equiv.Perm (Fin (lam.sum + mu.sum))) :
      indProd (jtChar lam) (jtChar mu) π =
        (lr.map (fun nc => if he : nc.1.sum = lam.sum + mu.sum then
          nc.2 * jtChar nc.1 (Equiv.permCongr (finCongr he).symm π) else 0)).sum := by
    rw [hp, eval_congr _ _ _ _ h, eval_list]
    congr 1
    apply List.map_congr_left
    intro nc _
    rw [eval_jt_cast h2 h3]
    split <;> simp [*]
  refine ⟨⟨h1.1, h1.2.1, h1.2.2, young_append h1⟩, hmul, ⟨hjt, hp, hlr⟩, h4, ?_, degree_four⟩
  intro π
  have hs := hlr [2] [1, 1] [([3, 1], 1), ([2, 1, 1], 1)] (by intro p _; simpa using h4 p) π
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.fst, Prod.snd,
    dif_pos (show [3, 1].sum = [2].sum + [1, 1].sum by rfl),
    dif_pos (show [2, 1, 1].sum = [2].sum + [1, 1].sum by rfl), one_mul, add_zero] at hs
  change _ = jtChar [3, 1] (Equiv.permCongr (finCongr (rfl : 4 = 4)).symm π) +
    jtChar [2, 1, 1] (Equiv.permCongr (finCongr (rfl : 4 = 4)).symm π) at hs
  rw [permCast_symm, permCast_same] at hs
  exact hs

end OMA.R_mo_439133_R1
