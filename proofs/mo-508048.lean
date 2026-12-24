import OMAStatements.S_mo_508048

open OMA.S_mo_508048

namespace OMA.P_mo_508048

open CategoryTheory Simplicial

universe u

def val {m : ℕ} (s : (PosetNerve.{u} ℤᵒᵈ) _⦋m⦌) (i : Fin (m + 1)) : ℤ :=
  OrderDual.ofDual (s.obj i).down

lemma val_antitone {m : ℕ} (s : (PosetNerve.{u} ℤᵒᵈ) _⦋m⦌) {i j : Fin (m + 1)} (h : i ≤ j) :
    val s j ≤ val s i :=
  (s.monotone h : (s.obj i).down ≤ (s.obj j).down)

lemma val_strictAnti {m : ℕ} (s : (PosetNerve.{u} ℤᵒᵈ) _⦋m⦌)
    (hs : s ∈ (PosetNerve.{u} ℤᵒᵈ).nonDegenerate m) {i j : Fin (m + 1)} (h : i < j) :
    val s j < val s i := by
  have hsm : StrictMono s.obj :=
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).1 hs
  exact hsm h

lemma mem_nonDegenerate_of_strictAnti {m : ℕ} (s : (PosetNerve.{u} ℤᵒᵈ) _⦋m⦌)
    (hs : ∀ ⦃i j : Fin (m + 1)⦄, i < j → val s j < val s i) :
    s ∈ (PosetNerve.{u} ℤᵒᵈ).nonDegenerate m :=
  (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).2 (fun _ _ h => hs h)

noncomputable def mkSimplex {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hf : ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → f j ≤ f i) :
    (PosetNerve.{u} ℤᵒᵈ) _⦋m⦌ where
  obj i := ⟨OrderDual.toDual (f i)⟩
  map {i j} hij := homOfLE (hf (leOfHom hij))

@[simp]
lemma val_mkSimplex {m : ℕ} (f : Fin (m + 1) → ℤ)
    (hf : ∀ ⦃i j : Fin (m + 1)⦄, i ≤ j → f j ≤ f i) (i : Fin (m + 1)) :
    val (mkSimplex.{u} f hf) i = f i := rfl

lemma simplex_ext {m : ℕ} {s t : (PosetNerve.{u} ℤᵒᵈ) _⦋m⦌}
    (h : ∀ i, val s i = val t i) : s = t :=
  CategoryTheory.Functor.ext (fun i => by ext; exact h i)

def spineSubcomplex : (PosetNerve.{u} ℤᵒᵈ).Subcomplex where
  obj n := {s | val s 0 - val s (Fin.last n.unop.len) ≤ 1}
  map {n m} f s hs := by
    change val s (f.unop.toOrderHom 0) -
      val s (f.unop.toOrderHom (Fin.last m.unop.len)) ≤ 1
    have h0 : val s (f.unop.toOrderHom 0) ≤ val s 0 :=
      val_antitone s (Fin.zero_le _)
    have hl : val s (Fin.last n.unop.len) ≤ val s (f.unop.toOrderHom (Fin.last m.unop.len)) :=
      val_antitone s (Fin.le_last _)
    have hs' : val s 0 - val s (Fin.last n.unop.len) ≤ 1 := hs
    omega

lemma spine_notMem_span {x : spineSubcomplex.{u}.N} :
    2 ≤ val x.simplex 0 - val x.simplex (Fin.last x.dim) := by
  have h := x.notMem
  change ¬ (val x.simplex 0 - val x.simplex (Fin.last x.dim) ≤ 1) at h
  omega

lemma spine_one_le_dim (x : spineSubcomplex.{u}.N) : 1 ≤ x.dim := by
  by_contra h
  have hd : x.dim = 0 := by omega
  have hsp := spine_notMem_span (x := x)
  have hlast : Fin.last x.dim = 0 := by
    ext
    simp [hd]
  rw [hlast] at hsp
  omega

def isTypeI (x : spineSubcomplex.{u}.N) : Prop :=
  ∃ h : 2 ≤ x.dim, val x.simplex ⟨1, by omega⟩ = val x.simplex 0 - 1

def typeISet : Set spineSubcomplex.{u}.N := {x | isTypeI x}

def typeIISet : Set spineSubcomplex.{u}.N := typeISetᶜ

lemma typeII_val_one_lt {x : spineSubcomplex.{u}.N} (hx : x ∈ typeIISet) :
    val x.simplex ⟨1, by have := spine_one_le_dim x; omega⟩ < val x.simplex 0 - 1 := by
  have hd := spine_one_le_dim x
  by_cases h2 : 2 ≤ x.dim
  · have hne : val x.simplex ⟨1, by omega⟩ ≠ val x.simplex 0 - 1 := fun h => hx ⟨h2, h⟩
    have hlt : val x.simplex ⟨1, by omega⟩ < val x.simplex 0 :=
      val_strictAnti x.simplex x.nonDegenerate (by simp [Fin.lt_def])
    omega
  · have hd1 : x.dim = 1 := by omega
    have hsp := spine_notMem_span (x := x)
    have hlast : Fin.last x.dim = ⟨1, by omega⟩ := by
      ext
      simp [hd1]
    rw [hlast] at hsp
    omega

def insertVal (x : spineSubcomplex.{u}.N) (i : Fin (x.dim + 2)) : ℤ :=
  if i.1 = 0 then val x.simplex 0
  else if i.1 = 1 then val x.simplex 0 - 1
  else val x.simplex ⟨i.1 - 1, by omega⟩

lemma insertVal_strictAnti {x : spineSubcomplex.{u}.N} (hx : x ∈ typeIISet)
    {i j : Fin (x.dim + 2)} (hij : i < j) :
    insertVal x j < insertVal x i := by
  have hd := spine_one_le_dim x
  have hij' : i.1 < j.1 := hij
  have hjlt : j.1 < x.dim + 2 := j.2
  have h1 := typeII_val_one_lt hx
  have hanti : ∀ k : Fin (x.dim + 1), 1 ≤ k.1 → val x.simplex k < val x.simplex 0 - 1 := by
    intro k hk
    have hle : val x.simplex k ≤ val x.simplex ⟨1, by omega⟩ :=
      val_antitone x.simplex (by simp [Fin.le_def, hk])
    omega
  dsimp [insertVal]
  split_ifs with h1' h2' h3' h4'
  all_goals
    try omega
  · have hk1 : 1 ≤ j.1 - 1 := by omega
    have hk2 : j.1 - 1 < x.dim + 1 := by omega
    have := hanti ⟨j.1 - 1, hk2⟩ hk1
    omega
  · have hk1 : 1 ≤ j.1 - 1 := by omega
    have hk2 : j.1 - 1 < x.dim + 1 := by omega
    exact hanti ⟨j.1 - 1, hk2⟩ hk1
  · have hk1 : i.1 - 1 < x.dim + 1 := by omega
    have hk2 : j.1 - 1 < x.dim + 1 := by omega
    exact val_strictAnti x.simplex x.nonDegenerate
      (show (⟨i.1 - 1, hk1⟩ : Fin (x.dim + 1)) < ⟨j.1 - 1, hk2⟩ by simp [Fin.lt_def]; omega)

lemma insertVal_antitone {x : spineSubcomplex.{u}.N} (hx : x ∈ typeIISet)
    {i j : Fin (x.dim + 2)} (hij : i ≤ j) :
    insertVal x j ≤ insertVal x i := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (insertVal_strictAnti hx hlt).le

noncomputable def insertSimplex (x : typeIISet.{u}) : (PosetNerve.{u} ℤᵒᵈ) _⦋x.1.dim + 1⦌ :=
  mkSimplex.{u} (insertVal x.1) (fun _ _ h => insertVal_antitone x.2 h)

lemma insertSimplex_nonDegenerate (x : typeIISet.{u}) :
    insertSimplex x ∈ (PosetNerve.{u} ℤᵒᵈ).nonDegenerate (x.1.dim + 1) := by
  apply mem_nonDegenerate_of_strictAnti
  intro i j h
  dsimp [insertSimplex]
  exact insertVal_strictAnti x.2 h

lemma insertSimplex_notMem (x : typeIISet.{u}) :
    insertSimplex x ∉ spineSubcomplex.{u}.obj (Opposite.op ⦋x.1.dim + 1⦌) := by
  intro hmem
  change val (insertSimplex x) 0 -
    val (insertSimplex x) (Fin.last (x.1.dim + 1)) ≤ 1 at hmem
  dsimp [insertSimplex] at hmem
  have hd := spine_one_le_dim x.1
  have hv0 : insertVal x.1 0 = val x.1.simplex 0 := rfl
  have hvl : insertVal x.1 (Fin.last (x.1.dim + 1)) = val x.1.simplex (Fin.last x.1.dim) := by
    dsimp [insertVal]
    rw [if_neg (by omega)]
    congr 1
  rw [hv0, hvl] at hmem
  exact absurd hmem (by have := spine_notMem_span (x := x.1); omega)

lemma insertSimplex_isTypeI (x : typeIISet.{u}) :
    SSet.Subcomplex.N.mk (insertSimplex x) (insertSimplex_nonDegenerate x)
      (insertSimplex_notMem x) ∈ typeISet.{u} :=
  ⟨by have := spine_one_le_dim x.1; simp; omega, rfl⟩

noncomputable def insertNode (x : typeIISet.{u}) : typeISet.{u} :=
  ⟨SSet.Subcomplex.N.mk (insertSimplex x) (insertSimplex_nonDegenerate x)
    (insertSimplex_notMem x), insertSimplex_isTypeI x⟩

def deleteVal (y : typeISet.{u}) (i : Fin y.1.dim) : ℤ :=
  val y.1.simplex ((⟨1, by obtain ⟨h2, _⟩ := y.2; omega⟩ : Fin (y.1.dim + 1)).succAbove
    ⟨i.1, by obtain ⟨h2, _⟩ := y.2; omega⟩)

lemma deleteVal_strictAnti (y : typeISet.{u}) {i j : Fin y.1.dim} (hij : i < j) :
    deleteVal y j < deleteVal y i := by
  have h2 : 2 ≤ y.1.dim := by obtain ⟨h2, _⟩ := y.2; exact h2
  apply val_strictAnti y.1.simplex y.1.nonDegenerate
  apply Fin.strictMono_succAbove
  exact hij

lemma deleteVal_antitone (y : typeISet.{u}) {i j : Fin y.1.dim} (hij : i ≤ j) :
    deleteVal y j ≤ deleteVal y i := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (deleteVal_strictAnti y hlt).le

noncomputable def deleteSimplex (y : typeISet.{u}) : (PosetNerve.{u} ℤᵒᵈ) _⦋y.1.dim - 1⦌ :=
  mkSimplex.{u} (fun i => deleteVal y ⟨i.1, by
    have h2 : 2 ≤ y.1.dim := by obtain ⟨h2, _⟩ := y.2; exact h2
    have hi := i.2
    omega⟩)
    (fun _ _ hij => deleteVal_antitone y hij)

lemma deleteSimplex_nonDegenerate (y : typeISet.{u}) :
    deleteSimplex y ∈ (PosetNerve.{u} ℤᵒᵈ).nonDegenerate (y.1.dim - 1) := by
  apply mem_nonDegenerate_of_strictAnti
  intro i j hij
  dsimp [deleteSimplex]
  exact deleteVal_strictAnti y hij

lemma deleteSimplex_notMem (y : typeISet.{u}) :
    deleteSimplex y ∉ spineSubcomplex.{u}.obj (Opposite.op ⦋y.1.dim - 1⦌) := by
  have h2 : 2 ≤ y.1.dim := by obtain ⟨h2, _⟩ := y.2; exact h2
  intro hmem
  change val (deleteSimplex y) 0 -
    val (deleteSimplex y) (Fin.last (y.1.dim - 1)) ≤ 1 at hmem
  dsimp [deleteSimplex] at hmem
  have hf0 : deleteVal y ⟨0, by omega⟩ = val y.1.simplex 0 := by
    dsimp [deleteVal]
    congr 1
  have hfl : deleteVal y ⟨y.1.dim - 1, by omega⟩ =
      val y.1.simplex (Fin.last y.1.dim) := by
    dsimp [deleteVal]
    congr 1
    rw [Fin.succAbove_of_le_castSucc]
    · ext; simp; omega
    · simp [Fin.le_def]; omega
  rw [hf0, hfl] at hmem
  exact absurd hmem (by have := spine_notMem_span (x := y.1); omega)

lemma deleteSimplex_isTypeII (y : typeISet.{u}) :
    SSet.Subcomplex.N.mk (deleteSimplex y) (deleteSimplex_nonDegenerate y)
      (deleteSimplex_notMem y) ∈ typeIISet.{u} := by
  have h2 : 2 ≤ y.1.dim := by obtain ⟨h2, _⟩ := y.2; exact h2
  have hy1 : val y.1.simplex ⟨1, by omega⟩ = val y.1.simplex 0 - 1 := by
    obtain ⟨_, hy1⟩ := y.2; exact hy1
  rintro ⟨hd2, hval1⟩
  change val (deleteSimplex y) ⟨1, by omega⟩ = val (deleteSimplex y) 0 - 1 at hval1
  dsimp [deleteSimplex] at hval1
  have hf0 : deleteVal y ⟨0, by omega⟩ = val y.1.simplex 0 := by
    dsimp [deleteVal]
    congr 1
  have hf1 : deleteVal y ⟨1, by omega⟩ = val y.1.simplex ⟨2, by omega⟩ := by
    dsimp [deleteVal]
    congr 1
  rw [hf0, hf1] at hval1
  have hlt : val y.1.simplex ⟨2, by omega⟩ < val y.1.simplex ⟨1, by omega⟩ :=
    val_strictAnti y.1.simplex y.1.nonDegenerate (by simp [Fin.lt_def])
  omega

noncomputable def deleteNode (y : typeISet.{u}) : typeIISet.{u} :=
  ⟨SSet.Subcomplex.N.mk (deleteSimplex y) (deleteSimplex_nonDegenerate y)
    (deleteSimplex_notMem y), deleteSimplex_isTypeII y⟩

lemma subcomplex_N_eq_of_dim_eq {A : (PosetNerve.{u} ℤᵒᵈ).Subcomplex}
    {a b : A.N} (hd : a.dim = b.dim)
    (hval : ∀ i : Fin (a.dim + 1), val a.simplex i = val b.simplex ⟨i.1, by omega⟩) :
    a = b := by
  rw [SSet.Subcomplex.N.eq_iff_sMk_eq]
  obtain ⟨da, sa, hsa, hsa', rfl⟩ := a.mk_surjective
  obtain ⟨db, sb, hsb, hsb', rfl⟩ := b.mk_surjective
  have hdeq : da = db := hd
  subst hdeq
  congr 1
  exact simplex_ext hval

noncomputable def spinePairing : spineSubcomplex.{u}.Pairing where
  I := typeISet
  II := typeIISet
  inter := Set.inter_compl_self _
  union := Set.union_compl_self _
  p := {
    toFun := insertNode
    invFun := deleteNode
    left_inv := by
      intro x
      ext1
      have hdim : (deleteNode (insertNode x)).1.dim = x.1.dim := by
        change (x.1.dim + 1) - 1 = x.1.dim
        omega
      refine subcomplex_N_eq_of_dim_eq hdim ?_
      intro i
      have hd := spine_one_le_dim x.1
      change insertVal x.1 ((⟨1, by omega⟩ : Fin (x.1.dim + 2)).succAbove
        ⟨i.1, by have hi := i.2; change i.1 < (x.1.dim + 1) - 1 + 1 at hi; omega⟩) =
        val x.1.simplex ⟨i.1, by omega⟩
      by_cases hi0 : i.1 = 0
      · rw [Fin.succAbove_of_castSucc_lt]
        · simp [insertVal, hi0]
        · change i.1 < 1
          omega
      · rw [Fin.succAbove_of_le_castSucc]
        · simp [insertVal, hi0]
        · change 1 ≤ i.1
          omega
    right_inv := by
      intro y
      have h2 : 2 ≤ y.1.dim := by obtain ⟨h2, _⟩ := y.2; exact h2
      have hy1 : val y.1.simplex ⟨1, by omega⟩ = val y.1.simplex 0 - 1 := by
        obtain ⟨_, hy1⟩ := y.2; exact hy1
      ext1
      have hdim : (insertNode (deleteNode y)).1.dim = y.1.dim := by
        dsimp [insertNode, deleteNode]
        simp
        omega
      refine subcomplex_N_eq_of_dim_eq hdim ?_
      intro i
      change insertVal (deleteNode y).1 ⟨i.1, i.2⟩ =
        val y.1.simplex ⟨i.1, by omega⟩
      dsimp [insertVal, deleteNode, deleteSimplex, deleteVal]
      by_cases hi0 : i.1 = 0
      · rw [if_pos (by simp [hi0])]
        change val y.1.simplex ((⟨1, by omega⟩ : Fin (y.1.dim + 1)).succAbove ⟨0, by omega⟩) =
          val y.1.simplex ⟨i.1, by omega⟩
        rw [Fin.succAbove_of_castSucc_lt]
        · congr 1
          ext
          simp [hi0]
        · change (0 : ℕ) < 1
          exact Nat.zero_lt_one
      · by_cases hi1 : i.1 = 1
        · rw [if_neg (by simp [hi0]), if_pos (by simp [hi1])]
          change val y.1.simplex ((⟨1, by omega⟩ : Fin (y.1.dim + 1)).succAbove
            (⟨0, by omega⟩ : Fin y.1.dim)) - 1 =
            val y.1.simplex ⟨i.1, by omega⟩
          rw [Fin.succAbove_of_castSucc_lt]
          · have h0 : (⟨0, by omega⟩ : Fin y.1.dim).castSucc = (0 : Fin (y.1.dim + 1)) :=
              Fin.ext rfl
            rw [h0, ← hy1]
            congr 1
            ext
            simp [hi1]
          · change (0 : ℕ) < 1
            exact Nat.zero_lt_one
        · rw [if_neg (by simp [hi0]), if_neg (by simp [hi1])]
          change val y.1.simplex ((⟨1, by omega⟩ : Fin (y.1.dim + 1)).succAbove
            ⟨i.1 - 1, by have hi := i.2; change i.1 < (y.1.dim - 1) + 2 at hi; omega⟩) =
            val y.1.simplex ⟨i.1, by omega⟩
          rw [Fin.succAbove_of_le_castSucc]
          · congr 1
            ext
            simp
            omega
          · simp [Fin.le_def]
            omega
  }

lemma delta_insertSimplex (x : typeIISet.{u}) :
    (PosetNerve.{u} ℤᵒᵈ).δ ⟨1, by omega⟩ (insertSimplex x) = x.1.simplex := by
  apply simplex_ext
  intro j
  let p1 : Fin (x.1.dim + 2) := ⟨1, by omega⟩
  change val ((PosetNerve.{u} ℤᵒᵈ).δ p1 (insertSimplex x)) j = val x.1.simplex j
  have hobj : ((PosetNerve.{u} ℤᵒᵈ).δ p1 (insertSimplex x)).obj j =
      (insertSimplex x).obj (p1.succAbove j) :=
    nerve.δ_obj p1 (insertSimplex x) j
  have hval : val ((PosetNerve.{u} ℤᵒᵈ).δ p1 (insertSimplex x)) j =
      val (insertSimplex x) (p1.succAbove j) := by
    unfold val
    rw [hobj]
  rw [hval]
  dsimp [insertSimplex, insertVal]
  by_cases hj0 : j.1 = 0
  · rw [Fin.succAbove_of_castSucc_lt]
    · simp [hj0]
      congr 1
      ext
      exact hj0.symm
    · simp [p1, Fin.lt_def, hj0]
  · rw [Fin.succAbove_of_le_castSucc]
    · simp [hj0]
    · simp [p1, Fin.le_def]
      omega

instance : spinePairing.{u}.IsProper where
  isUniquelyCodimOneFace x := by
    let x' : typeIISet.{u} := ⟨x.1, x.2⟩
    change SSet.S.IsUniquelyCodimOneFace x'.1.toS (SSet.S.mk (insertSimplex x'))
    rw [SSet.S.IsUniquelyCodimOneFace.iff]
    refine ⟨⟨1, by omega⟩, delta_insertSimplex x', ?_⟩
    intro j hj
    have hd := spine_one_le_dim x'.1
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := by ext; exact hj0
      subst hj_eq
      have h0 : val ((PosetNerve.{u} ℤᵒᵈ).δ 0 (insertSimplex x')) 0 = val x'.1.simplex 0 := by
        rw [hj]
      have hobj : ((PosetNerve.{u} ℤᵒᵈ).δ 0 (insertSimplex x')).obj 0 =
          (insertSimplex x').obj (Fin.succAbove 0 0) :=
        nerve.δ_obj 0 (insertSimplex x') 0
      have hv : val ((PosetNerve.{u} ℤᵒᵈ).δ 0 (insertSimplex x')) 0 =
          val (insertSimplex x') 1 := by
        unfold val
        rw [hobj]
        rfl
      rw [hv] at h0
      dsimp [insertSimplex] at h0
      dsimp [insertVal] at h0
      omega
    · by_cases hj1 : j.1 = 1
      · ext; exact hj1
      · have hj2 : 2 ≤ j.1 := by omega
        let idx1 : Fin (x'.1.dim + 1) := ⟨1, by omega⟩
        have h1 : val ((PosetNerve.{u} ℤᵒᵈ).δ j (insertSimplex x')) idx1 =
            val x'.1.simplex idx1 := by
          rw [hj]
        have hobj : ((PosetNerve.{u} ℤᵒᵈ).δ j (insertSimplex x')).obj idx1 =
            (insertSimplex x').obj (j.succAbove idx1) :=
          nerve.δ_obj j (insertSimplex x') idx1
        have hsuc : j.succAbove idx1 = ⟨1, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · simp [idx1, Fin.lt_def]; omega
        have hv : val ((PosetNerve.{u} ℤᵒᵈ).δ j (insertSimplex x')) idx1 =
            val (insertSimplex x') ⟨1, by omega⟩ := by
          unfold val
          rw [hobj, hsuc]
        rw [hv] at h1
        dsimp [insertSimplex] at h1
        dsimp [insertVal] at h1
        have hidx_eq : idx1 = ⟨1, by omega⟩ := rfl
        rw [hidx_eq] at h1
        have hlt := typeII_val_one_lt x'.2
        omega

instance : spinePairing.{u}.IsInner where
  ne_zero x d hd := by
    have hidx : (spinePairing.isUniquelyCodimOneFace x).index hd = ⟨1, by omega⟩ := by
      symm
      rw [← SSet.S.IsUniquelyCodimOneFace.δ_eq_iff]
      subst hd
      dsimp [spinePairing, insertNode]
      exact delta_insertSimplex ⟨x.1, x.2⟩
    rw [hidx]
    intro h
    have := congrArg Fin.val h
    simp at this
  ne_last x d hd := by
    have hidx : (spinePairing.isUniquelyCodimOneFace x).index hd = ⟨1, by omega⟩ := by
      symm
      rw [← SSet.S.IsUniquelyCodimOneFace.δ_eq_iff]
      subst hd
      dsimp [spinePairing, insertNode]
      exact delta_insertSimplex ⟨x.1, x.2⟩
    rw [hidx]
    intro h
    have := congrArg Fin.val h
    have hdim := spine_one_le_dim x.1
    simp at this
    omega

def spanNat (x : spineSubcomplex.{u}.N) : ℕ :=
  (val x.simplex 0 - val x.simplex (Fin.last x.dim)).toNat

lemma spinePairing_p_dim (y : spinePairing.{u}.II) :
    (spinePairing.p y).1.dim = y.1.dim + 1 := rfl

lemma spinePairing_p_val (y : spinePairing.{u}.II) (k : Fin ((spinePairing.p y).1.dim + 1)) :
    val (spinePairing.p y).1.simplex k = insertVal y.1 ⟨k.1, k.2⟩ := rfl

lemma ancestral_lex {x y : spinePairing.{u}.II} (hxy : spinePairing.AncestralRel x y) :
    Prod.Lex (· < ·) (· < ·) (spanNat x.1, x.1.dim) (spanNat y.1, y.1.dim) := by
  have hdim_le : x.1.dim ≤ y.1.dim := hxy.dim_le
  have hlt : x.1.toN < (spinePairing.p y).1.toN := hxy.2
  rw [SSet.N.lt_iff] at hlt
  obtain ⟨f, hfmono, hfeq⟩ := SSet.N.le_iff_exists_mono.1 hlt.le
  haveI : Mono f := hfmono
  have hf_le : ∀ i : Fin (x.1.dim + 1), val x.1.simplex i =
      val (spinePairing.p y).1.simplex (f.toOrderHom i) := by
    intro i
    rw [← hfeq]
    rfl
  have hvy0 : val (spinePairing.p y).1.simplex 0 = val y.1.simplex 0 := rfl
  have hvyl : val (spinePairing.p y).1.simplex (Fin.last (spinePairing.p y).1.dim) =
      val y.1.simplex (Fin.last y.1.dim) := by
    rw [spinePairing_p_val]
    dsimp [insertVal]
    have hd := spine_one_le_dim y.1
    have hpy : (spinePairing.p y).1.dim = y.1.dim + 1 := rfl
    rw [if_neg (by simp [hpy]; omega)]
    congr 1
  have hx0_le : val x.1.simplex 0 ≤ val y.1.simplex 0 := by
    rw [hf_le 0, ← hvy0]
    exact val_antitone _ (Fin.zero_le _)
  have hyl_le : val y.1.simplex (Fin.last y.1.dim) ≤ val x.1.simplex (Fin.last x.1.dim) := by
    rw [hf_le (Fin.last x.1.dim), ← hvyl]
    exact val_antitone _ (Fin.le_last _)
  have hspan_le : spanNat x.1 ≤ spanNat y.1 := by
    unfold spanNat
    omega
  rcases hspan_le.lt_or_eq with hspan_lt | hspan_eq
  · exact Prod.Lex.left _ _ hspan_lt
  · rw [← hspan_eq]
    apply Prod.Lex.right
    rcases hdim_le.lt_or_eq with hdim_lt | hdim_eq
    · exact hdim_lt
    · exfalso
      have hsp_x := spine_notMem_span (x := x.1)
      have hsp_y := spine_notMem_span (x := y.1)
      have hv_eq : val x.1.simplex 0 = val y.1.simplex 0 ∧
          val x.1.simplex (Fin.last x.1.dim) = val y.1.simplex (Fin.last y.1.dim) := by
        unfold spanNat at hspan_eq
        omega
      have hpy : (spinePairing.p y).1.dim = y.1.dim + 1 := rfl
      let f' : ⦋y.1.dim⦌ ⟶ ⦋y.1.dim + 1⦌ :=
        eqToHom (congrArg SimplexCategory.mk hdim_eq.symm) ≫ f ≫
          eqToHom (congrArg SimplexCategory.mk hpy)
      have hf'mono : Mono f' := by
        dsimp [f']
        haveI : Mono f := hfmono
        infer_instance
      obtain ⟨j, hj⟩ := SimplexCategory.eq_δ_of_mono f'
      have hval_j : ∀ i : Fin (y.1.dim + 1),
          val x.1.simplex (Fin.cast (congrArg (· + 1) hdim_eq.symm) i) =
          val (spinePairing.p y).1.simplex
            (Fin.cast (congrArg (· + 1) hpy.symm) (j.succAbove i)) := by
        intro i
        have hi_eq : SimplexCategory.Hom.toOrderHom
            (eqToHom (congrArg SimplexCategory.mk hdim_eq.symm)) i =
            Fin.cast (congrArg (· + 1) hdim_eq.symm) i := by
          rw [SimplexCategory.eqToHom_toOrderHom]
          rfl
        have hpy_eq : ∀ z : Fin ((spinePairing.p y).1.dim + 1),
            SimplexCategory.Hom.toOrderHom (eqToHom (congrArg SimplexCategory.mk hpy)) z =
            Fin.cast (congrArg (· + 1) hpy) z := by
          intro z
          rw [SimplexCategory.eqToHom_toOrderHom]
          rfl
        have hcomp : j.succAbove i =
            Fin.cast (congrArg (· + 1) hpy)
              (f.toOrderHom (Fin.cast (congrArg (· + 1) hdim_eq.symm) i)) := by
          have h1 : j.succAbove i = f'.toOrderHom i := by rw [hj]; rfl
          rw [h1]
          dsimp [f']
          simp only [OrderHom.comp_coe, Function.comp_apply, hi_eq, hpy_eq]
        have hcomp' : Fin.cast (congrArg (· + 1) hpy.symm) (j.succAbove i) =
            f.toOrderHom (Fin.cast (congrArg (· + 1) hdim_eq.symm) i) := by
          rw [hcomp]
          ext
          rfl
        rw [hcomp', hf_le]
      have hdy := spine_one_le_dim y.1
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = 0 := by ext; exact hj0
        have h0 := hval_j 0
        rw [hj_eq] at h0
        have hsuc : (0 : Fin (y.1.dim + 2)).succAbove 0 = 1 := by
          rw [Fin.succAbove_of_le_castSucc] <;> simp [Fin.le_def]
        rw [hsuc, spinePairing_p_val] at h0
        change val x.1.simplex 0 = insertVal y.1 ⟨1, by omega⟩ at h0
        unfold insertVal at h0
        simp at h0
        omega
      · by_cases hj1 : j.1 = 1
        · have hj_eq : j = ⟨1, by omega⟩ := by ext; exact hj1
          have hxy_eq : x.1 = y.1 := by
            apply subcomplex_N_eq_of_dim_eq hdim_eq
            intro i
            have hi := hval_j (Fin.cast (congrArg (· + 1) hdim_eq) i)
            have hi' : val x.1.simplex i = val (spinePairing.p y).1.simplex
                (Fin.cast (congrArg (· + 1) hpy.symm)
                  (j.succAbove (Fin.cast (congrArg (· + 1) hdim_eq) i))) := by
              convert hi using 2
              ext
              rfl
            rw [hi', hj_eq, spinePairing_p_val]
            by_cases hi0 : i.1 = 0
            · have hcast0 : (Fin.cast (congrArg (· + 1) hdim_eq) i).1 = 0 := hi0
              rw [Fin.succAbove_of_castSucc_lt]
              · unfold insertVal
                rw [if_pos (by dsimp; omega)]
                congr 1
                ext
                exact hi0.symm
              · change (Fin.cast (congrArg (· + 1) hdim_eq) i).1 < 1
                rw [hcast0]
                exact Nat.zero_lt_one
            · have hcast0 : (Fin.cast (congrArg (· + 1) hdim_eq) i).1 ≠ 0 := hi0
              rw [Fin.succAbove_of_le_castSucc]
              · unfold insertVal
                rw [if_neg (by dsimp; omega), if_neg (by dsimp; omega)]
                congr 1
              · change 1 ≤ (Fin.cast (congrArg (· + 1) hdim_eq) i).1
                omega
          exact hxy.1 (Subtype.ext hxy_eq)
        · by_cases hjl : j.1 = y.1.dim + 1
          · have hj_eq : j = Fin.last (y.1.dim + 1) := by ext; exact hjl
            have hl := hval_j (Fin.last y.1.dim)
            rw [hj_eq] at hl
            have hsuc : (Fin.last (y.1.dim + 1)).succAbove (Fin.last y.1.dim) =
                (Fin.last y.1.dim).castSucc := by
              rw [Fin.succAbove_of_castSucc_lt]
              simp [Fin.lt_def]
            rw [hsuc] at hl
            have hanti : val (spinePairing.p y).1.simplex (Fin.last (spinePairing.p y).1.dim) <
                val (spinePairing.p y).1.simplex ⟨(Fin.last y.1.dim).1, by omega⟩ := by
              apply val_strictAnti _ (spinePairing.p y).1.nonDegenerate
              simp [Fin.lt_def, hpy]
            have hl_eq : val x.1.simplex (Fin.cast (congrArg (· + 1) hdim_eq.symm) (Fin.last y.1.dim)) =
                val x.1.simplex (Fin.last x.1.dim) := by
              congr 1
              ext
              simp [hdim_eq]
            have hcast_eq : val (spinePairing.p y).1.simplex
                (Fin.cast (congrArg (· + 1) hpy.symm) (Fin.last y.1.dim).castSucc) =
                val (spinePairing.p y).1.simplex ⟨(Fin.last y.1.dim).1, by omega⟩ := by
              congr 1
            rw [hl_eq, hcast_eq] at hl
            rw [hvyl] at hanti
            omega
          · have hj2 : 2 ≤ j.1 := by omega
            have h1 := hval_j ⟨1, by omega⟩
            have hsuc : j.succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
              rw [Fin.succAbove_of_castSucc_lt]
              · rfl
              · simp [Fin.lt_def]; omega
            rw [hsuc, spinePairing_p_val] at h1
            change val x.1.simplex ⟨1, by omega⟩ = insertVal y.1 ⟨1, by omega⟩ at h1
            unfold insertVal at h1
            simp at h1
            have hx2 : 2 ≤ x.1.dim := by omega
            have hx1 : val x.1.simplex ⟨1, by omega⟩ = val x.1.simplex 0 - 1 := by
              convert h1 using 2 <;> omega
            exact x.2 ⟨hx2, hx1⟩

instance : spinePairing.{u}.IsRegular where
  wf := Subrelation.wf ancestral_lex (InvImage.wf _ (wellFounded_lt.prod_lex wellFounded_lt))

def spineProj {m : ℕ} (s : (PosetNerve.{u} ℤᵒᵈ) _⦋m⦌) : ⦋m⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun j => if val s j = val s 0 then 0 else 1, by
    intro i j hij
    have hle := val_antitone s hij
    have h0 := val_antitone s (Fin.zero_le i)
    dsimp
    split_ifs <;> omega⟩

def spineMap {C : SSet.{u}} (X : ℤ → C _⦋0⦌) (e : ∀ n : ℤ, C.Edge (X (n + 1)) (X n)) :
    spineSubcomplex.{u}.toSSet ⟶ C where
  app m := TypeCat.ofHom (fun s => C.map (spineProj s.1).op (e (val s.1 0 - 1)).edge)
  naturality {m k} f := by
    ext ⟨s, hs⟩
    dsimp
    set s' := (PosetNerve.{u} ℤᵒᵈ).map f s
    have hval_s' : ∀ j, val s' j = val s (f.unop.toOrderHom j) := fun _ => rfl
    have hs'0_le : val s' 0 ≤ val s 0 := by
      rw [hval_s']
      exact val_antitone s (Fin.zero_le _)
    have hs0_sub_le : val s 0 - 1 ≤ val s' 0 := by
      have h1 : val s (Fin.last m.unop.len) ≤ val s' 0 := by
        rw [hval_s']
        exact val_antitone s (Fin.le_last _)
      have hs' : val s 0 - val s (Fin.last m.unop.len) ≤ 1 := hs
      omega
    rcases hs0_sub_le.lt_or_eq with hlt | heq
    · have h0_eq : val s' 0 = val s 0 := by omega
      have hproj : spineProj s' = f.unop ≫ spineProj s := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        change (if val s' j = val s' 0 then (0 : Fin 2) else 1) =
          if val s (f.unop.toOrderHom j) = val s 0 then 0 else 1
        rw [hval_s', h0_eq]
      change C.map (spineProj s').op (e (val s' 0 - 1)).edge =
        C.map f (C.map (spineProj s).op (e (val s 0 - 1)).edge)
      rw [← types_comp_apply (C.map (spineProj s).op) (C.map f), ← C.map_comp]
      change C.map (spineProj s').op (e (val s' 0 - 1)).edge =
        C.map (f.unop ≫ spineProj s).op (e (val s 0 - 1)).edge
      rw [h0_eq, hproj]
    · have h_all : ∀ j, val s' j = val s 0 - 1 := by
        intro j
        have h1 : val s' j ≤ val s' 0 := val_antitone s' (Fin.zero_le j)
        have h2 : val s (Fin.last m.unop.len) ≤ val s' j := by
          rw [hval_s']
          exact val_antitone s (Fin.le_last _)
        have hs' : val s 0 - val s (Fin.last m.unop.len) ≤ 1 := hs
        omega
      have hproj_s' : spineProj s' = SimplexCategory.const k.unop ⦋1⦌ 0 := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        change (if val s' j = val s' 0 then (0 : Fin 2) else 1) = 0
        rw [h_all j, h_all 0, if_pos rfl]
      have hproj_comp : f.unop ≫ spineProj s = SimplexCategory.const k.unop ⦋1⦌ 1 := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        change (if val s (f.unop.toOrderHom j) = val s 0 then (0 : Fin 2) else 1) = 1
        rw [← hval_s' j, h_all j, if_neg (by omega)]
      have hconst0 : SimplexCategory.const k.unop ⦋1⦌ 0 =
          SimplexCategory.const k.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        rfl
      have hconst1 : SimplexCategory.const k.unop ⦋1⦌ 1 =
          SimplexCategory.const k.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext j
        rfl
      change C.map (spineProj s').op (e (val s' 0 - 1)).edge =
        C.map f (C.map (spineProj s).op (e (val s 0 - 1)).edge)
      rw [← types_comp_apply (C.map (spineProj s).op) (C.map f), ← C.map_comp]
      change C.map (spineProj s').op (e (val s' 0 - 1)).edge =
        C.map (f.unop ≫ spineProj s).op (e (val s 0 - 1)).edge
      rw [hproj_s', hproj_comp, hconst0, hconst1, op_comp, op_comp, C.map_comp, C.map_comp]
      dsimp
      congr 1
      have hsrc : C.map (SimplexCategory.δ (1 : Fin 2)).op (e (val s' 0 - 1)).edge =
          X (val s 0 - 1) := by
        have h1 : C.map (SimplexCategory.δ (1 : Fin 2)).op (e (val s' 0 - 1)).edge =
            X (val s' 0 - 1 + 1) := (e (val s' 0 - 1)).src_eq
        rw [h1]
        congr 1
        omega
      have htgt : C.map (SimplexCategory.δ (0 : Fin 2)).op (e (val s 0 - 1)).edge =
          X (val s 0 - 1) :=
        (e (val s 0 - 1)).tgt_eq
      exact hsrc.trans htgt.symm

lemma extend_chain {C : SSet.{u}} [SSet.Quasicategory C]
    (X : ℤ → C _⦋0⦌) (e : ∀ n : ℤ, C.Edge (X (n + 1)) (X n)) :
    ∃ D : PosetNerve.{u} ℤᵒᵈ ⟶ C,
      ∃ h : ∀ n : ℤ, vertexAt D (OrderDual.toDual n) = X n,
        ∀ n : ℤ,
          (edgeAt D (p := OrderDual.toDual (n + 1)) (q := OrderDual.toDual n)
            (show n ≤ n + 1 by omega)).ofEq (h (n + 1)) (h n) = e n := by
  have hLift : HasLiftingProperty spineSubcomplex.{u}.ι (Limits.terminal.from C) :=
    spinePairing.{u}.innerAnodyneExtensions _ (SSet.mem_innerFibrations (Limits.terminal.from C))
  let sq : CommSq (spineMap X e) spineSubcomplex.{u}.ι (Limits.terminal.from C)
      (Limits.terminal.from (PosetNerve.{u} ℤᵒᵈ)) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  let D : PosetNerve.{u} ℤᵒᵈ ⟶ C := sq.lift
  have hD : spineSubcomplex.{u}.ι ≫ D = spineMap X e := sq.fac_left
  have hv : ∀ n : ℤ, vertexAt D (OrderDual.toDual n) = X n := by
    intro n
    let v₀ : (PosetNerve.{u} ℤᵒᵈ) _⦋0⦌ := nerveEquiv.symm (⟨OrderDual.toDual n⟩ : ULift.{u} ℤᵒᵈ)
    have hv₀_val : val v₀ 0 = n := rfl
    have hv₀_mem : v₀ ∈ spineSubcomplex.{u}.obj (Opposite.op ⦋0⦌) := by
      change val v₀ 0 - val v₀ (Fin.last 0) ≤ 1
      rw [Fin.last_zero, sub_self]
      omega
    have h_app := congrArg (fun φ : spineSubcomplex.{u}.toSSet ⟶ C =>
      φ.app (Opposite.op ⦋0⦌) ⟨v₀, hv₀_mem⟩) hD
    have h_lhs : (spineSubcomplex.{u}.ι ≫ D).app (Opposite.op ⦋0⦌) ⟨v₀, hv₀_mem⟩ =
        vertexAt D (OrderDual.toDual n) := rfl
    rw [h_lhs] at h_app
    rw [h_app]
    dsimp [spineMap]
    have hproj : spineProj v₀ = SimplexCategory.δ (1 : Fin 2) := by
      refine SimplexCategory.Hom.ext_zero_left _ _ ?_
      change (if val v₀ 0 = val v₀ 0 then (0 : Fin 2) else 1) = 0
      simp
    rw [hproj, hv₀_val]
    have hsrc : C.map (SimplexCategory.δ (1 : Fin 2)).op (e (n - 1)).edge = X (n - 1 + 1) :=
      (e (n - 1)).src_eq
    rw [hsrc]
    congr 1
    omega
  refine ⟨D, hv, ?_⟩
  intro n
  apply SSet.Edge.ext
  change (edgeAt D (p := OrderDual.toDual (n + 1)) (q := OrderDual.toDual n)
    (show n ≤ n + 1 by omega)).edge = (e n).edge
  let e₀ : (PosetNerve.{u} ℤᵒᵈ) _⦋1⦌ :=
    (nerve.edgeMk (homOfLE (show (⟨OrderDual.toDual (n + 1)⟩ : ULift.{u} ℤᵒᵈ) ≤
      ⟨OrderDual.toDual n⟩ from show n ≤ n + 1 by omega))).edge
  have he₀_0 : val e₀ 0 = n + 1 := rfl
  have he₀_1 : val e₀ 1 = n := rfl
  have he₀_mem : e₀ ∈ spineSubcomplex.{u}.obj (Opposite.op ⦋1⦌) := by
    change val e₀ 0 - val e₀ (Fin.last 1) ≤ 1
    change val e₀ 0 - val e₀ 1 ≤ 1
    rw [he₀_0, he₀_1]
    omega
  have h_app := congrArg (fun φ : spineSubcomplex.{u}.toSSet ⟶ C =>
    φ.app (Opposite.op ⦋1⦌) ⟨e₀, he₀_mem⟩) hD
  have h_lhs : (spineSubcomplex.{u}.ι ≫ D).app (Opposite.op ⦋1⦌) ⟨e₀, he₀_mem⟩ =
      (edgeAt D (p := OrderDual.toDual (n + 1)) (q := OrderDual.toDual n)
        (show n ≤ n + 1 by omega)).edge := rfl
  rw [h_lhs] at h_app
  rw [h_app]
  dsimp [spineMap]
  have hproj : spineProj e₀ = 𝟙 ⦋1⦌ := by
    refine SimplexCategory.Hom.ext_one_left _ _ ?_ ?_
    · change (if val e₀ 0 = val e₀ 0 then (0 : Fin 2) else 1) = 0
      simp
    · change (if val e₀ 1 = val e₀ 0 then (0 : Fin 2) else 1) = 1
      rw [he₀_0, he₀_1, if_neg (by omega)]
  rw [hproj, he₀_0]
  have h_sub : (n + 1 - 1 : ℤ) = n := by omega
  rw [h_sub]
  simp

end OMA.P_mo_508048

theorem OMA.solution : type_of% @OMA.S_mo_508048.main := by
  intro C hC _ F _ L
  obtain ⟨D, h, he⟩ := OMA.P_mo_508048.extend_chain
    (fun n => L.shifted n (-n)) (fun n => differential L n)
  exact ⟨D, h, fun n => congrArg homClass (he n)⟩