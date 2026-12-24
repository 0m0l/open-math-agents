import OMAStatements.S_mo_378032
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.Grp.FilteredColimits

open OMA.S_mo_378032
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace OMA.P_mo_378032
open Classical

def ts : TopologicalSpace ℕ where
  IsOpen s := s = ∅ ∨ (0 ∈ s ∧ ∃ n : ℕ, ∀ k ≥ n, k ∈ s)
  isOpen_univ := Or.inr ⟨Set.mem_univ _, 0, fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht
    rcases hs with rfl | ⟨hs, n, hn⟩
    · exact Or.inl (Set.empty_inter _)
    rcases ht with rfl | ⟨ht, m, hm⟩
    · exact Or.inl (Set.inter_empty _)
    exact Or.inr ⟨⟨hs, ht⟩, max n m, fun k hk =>
      ⟨hn k (le_trans (le_max_left _ _) hk), hm k (le_trans (le_max_right _ _) hk)⟩⟩
  isOpen_sUnion := by
    intro S hS
    by_cases h : ⋃₀ S = ∅
    · exact Or.inl h
    obtain ⟨k, hk⟩ := Set.nonempty_iff_ne_empty.mpr h
    obtain ⟨s, hs, hks⟩ := Set.mem_sUnion.mp hk
    rcases hS s hs with he | ⟨h0, n, hn⟩
    · exact False.elim (by simpa [he] using hks)
    exact Or.inr ⟨Set.mem_sUnion_of_mem h0 hs, n,
      fun k hk => Set.mem_sUnion_of_mem (hn k hk) hs⟩

def X : TopCat := @TopCat.of ℕ ts

def pt (k : ℕ) : X := k

def x0 : X := pt 0

lemma hasZero (U : Opens X) {k : X} (hk : k ∈ U) : x0 ∈ U := by
  rcases U.isOpen with h | h
  · change k ∈ (U : Set X) at hk
    rw [h] at hk
    exact hk.elim
  · exact h.1

def tail (n : ℕ) : Opens X :=
  ⟨{k : ℕ | k = 0 ∨ n ≤ k}, Or.inr ⟨Or.inl rfl, n, fun _ hk => Or.inr hk⟩⟩

lemma mem_tail (k n : ℕ) : pt k ∈ tail n ↔ k = 0 ∨ n ≤ k := Iff.rfl

lemma tail_zero (n : ℕ) : x0 ∈ tail n := Or.inl rfl

def G (n : ℕ) (U : Opens X) : AddSubgroup (ℕ → ℤ) where
  carrier := {a | ∀ k, ¬ (k < n ∧ x0 ∈ U ∧ pt (k+1) ∉ U) → a k = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb k hk
    exact show a k + b k = 0 by rw [ha k hk, hb k hk, add_zero]
  neg_mem' := by
    intro a ha k hk
    exact show -a k = 0 by rw [ha k hk, neg_zero]

lemma gz {n U} (a : G n U) (k : ℕ)
    (h : ¬ (k < n ∧ x0 ∈ U ∧ pt (k+1) ∉ U)) : a.val k = 0 :=
  a.property k h

noncomputable def cut {n m : ℕ} {U V : Opens X} (h : V ≤ U) :
    G n U →+ G m V := by
  classical
  refine { toFun := fun a => ⟨fun k => if k < m ∧ x0 ∈ V then a.val k else 0, ?_⟩
           map_zero' := ?_, map_add' := ?_ }
  · intro k hk
    by_cases hkv : k < m ∧ x0 ∈ V
    · simp only [if_pos hkv]
      apply gz
      intro ha
      exact hk ⟨hkv.1, hkv.2, fun hv => ha.2.2 (h hv)⟩
    · simp [hkv]
  · apply Subtype.ext
    funext k
    simp
  · intro a b
    apply Subtype.ext
    funext k
    by_cases hk : k < m ∧ x0 ∈ V <;> simp [hk]

lemma cut_val {n m : ℕ} {U V : Opens X} (h : V ≤ U) (a : G n U) (k : ℕ) :
    (cut (m:=m) h a).val k = if k < m ∧ x0 ∈ V then a.val k else 0 := by
  classical
  rfl

lemma res_val {n : ℕ} {U V : Opens X} (h : V ≤ U) (a : G n U) (hv : x0 ∈ V)
    (k : ℕ) : (cut (m:=n) h a).val k = a.val k := by
  classical
  rw [cut_val]
  by_cases hk : k < n
  · simp [hk, hv]
  · simp [hk, gz a k (fun ha => hk ha.1)]

lemma empty_eq {n : ℕ} {U : Opens X} (hu : x0 ∉ U) (a b : G n U) : a = b := by
  apply Subtype.ext
  funext k
  rw [gz a k (fun h => hu h.2.1), gz b k (fun h => hu h.2.1)]

noncomputable def P (n : ℕ) : X.Presheaf AddCommGrpCat where
  obj U := AddCommGrpCat.of (G n U.unop)
  map f := AddCommGrpCat.ofHom (cut f.unop.le)
  map_id U := by
    classical
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    apply Subtype.ext
    funext k
    change (cut (m:=n) (le_refl U.unop) a).val k = a.val k
    rw [cut_val]
    split_ifs with h
    · rfl
    · exact (gz a k (fun ha => h ⟨ha.1, ha.2.1⟩)).symm
  map_comp {U V W} f g := by
    classical
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    apply Subtype.ext
    funext k
    change (cut (m:=n) (g.unop ≫ f.unop).le a).val k =
      (cut (m:=n) g.unop.le (cut (m:=n) f.unop.le a)).val k
    rw [cut_val, cut_val, cut_val]
    by_cases h : k < n ∧ x0 ∈ W.unop
    · simp [h, h.1, g.unop.le h.2]
    · simp [h]


lemma isSheafP (n : ℕ) : (P n).IsSheaf := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι U sf hc
  change (∀ i, G n (U i)) at sf
  by_cases h : x0 ∈ iSup U
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
    have he (j : ι) (hj : x0 ∈ U j) (k : ℕ) :
        (sf i : G n (U i)).val k = (sf j : G n (U j)).val k := by
      have e := congrArg (fun a : G n (U i ⊓ U j) => a.val k) (hc i j)
      change (cut (m:=n) inf_le_left (sf i)).val k =
        (cut (m:=n) inf_le_right (sf j)).val k at e
      rwa [res_val _ _ (show x0 ∈ U i ⊓ U j from ⟨hi, hj⟩),
        res_val _ _ (show x0 ∈ U i ⊓ U j from ⟨hi, hj⟩)] at e
    let a : G n (iSup U) := ⟨(sf i : G n (U i)).val, by
      intro k hk
      by_cases hn : k < n
      · have hm : pt (k+1) ∈ iSup U := by
          by_contra hh
          exact hk ⟨hn, h, hh⟩
        obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hm
        rw [he j (hasZero _ hj) k]
        exact gz (sf j) k (fun ha => ha.2.2 hj)
      · exact gz (sf i) k (fun ha => hn ha.1)⟩
    refine ⟨a, ?_, ?_⟩
    · intro j
      by_cases hj : x0 ∈ U j
      · apply Subtype.ext
        funext k
        change (cut (m:=n) (le_iSup U j) a).val k = (sf j : G n (U j)).val k
        rw [res_val _ _ hj]
        exact he j hj k
      · exact empty_eq hj _ _
    · intro b hb
      change G n (iSup U) at b
      apply Subtype.ext
      funext k
      have e := congrArg (fun t : G n (U i) => t.val k) (hb i)
      change (cut (m:=n) (le_iSup U i) b).val k = (sf i : G n (U i)).val k at e
      rwa [res_val _ _ hi] at e
  · refine ⟨0, ?_, fun b _ => empty_eq h b 0⟩
    intro j
    exact empty_eq (fun hj => h (Opens.mem_iSup.mpr ⟨j, hj⟩)) _ _

noncomputable def S (n : ℕ) : X.Sheaf AddCommGrpCat := ⟨P n, isSheafP n⟩

noncomputable def T (n m : ℕ) : S n ⟶ S m := ObjectProperty.homMk
  { app U := AddCommGrpCat.ofHom (cut (le_refl U.unop))
    naturality := by
      intro U V f
      classical
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro a
      change G n U.unop at a
      apply Subtype.ext
      funext k
      change (cut (m:=m) (le_refl V.unop) (cut (m:=n) f.unop.le a)).val k =
        (cut (m:=m) f.unop.le (cut (m:=m) (le_refl U.unop) a)).val k
      rw [cut_val, cut_val, cut_val, cut_val]
      by_cases h : k < m ∧ x0 ∈ V.unop
      · simp [h, h.1, f.unop.le h.2, res_val]
        by_cases hn : k < n
        · simp [hn, h.2]
        · simp [hn, gz a k (fun ha => hn ha.1)]
      · simp [h] }

lemma T_id (n : ℕ) : T n n = 𝟙 (S n) := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  change G n U.unop at a
  apply Subtype.ext
  funext k
  change (cut (m:=n) (le_refl U.unop) a).val k = a.val k
  classical
  rw [cut_val]
  split_ifs with h
  · rfl
  · exact (gz a k (fun ha => h ⟨ha.1, ha.2.1⟩)).symm

lemma T_comp (n m l : ℕ) (h : l ≤ m ∨ n ≤ m) : T n m ≫ T m l = T n l := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  change G n U.unop at a
  apply Subtype.ext
  funext k
  classical
  change (cut (m:=l) (le_refl U.unop) (cut (m:=m) (le_refl U.unop) a)).val k =
    (cut (m:=l) (le_refl U.unop) a).val k
  rw [cut_val, cut_val, cut_val]
  by_cases hl : k < l ∧ x0 ∈ U.unop
  · simp [hl]
    by_cases hm : k < m
    · simp [hm, hl.2]
    · simp [hm, gz a k (fun ha => by omega)]
  · simp [hl]

noncomputable def D : ℕᵒᵖ ⥤ X.Sheaf AddCommGrpCat where
  obj i := S i.unop
  map {i j} _ := T i.unop j.unop
  map_id i := T_id _
  map_comp f g := (T_comp _ _ _ (Or.inl g.unop.le)).symm

noncomputable def ones (n : ℕ) : G n (tail (n+1)) := ⟨fun k => if k < n then 1 else 0, by
  intro k hk
  by_cases h : k < n
  · exfalso
    apply hk
    exact ⟨h, tail_zero _, fun ht => by
      rw [mem_tail] at ht
      omega⟩
  · simp [h]⟩

noncomputable def germOnes (i : ℕᵒᵖ) : (D ⋙ atPoint X x0).obj i :=
  (P i.unop).germ (tail (i.unop+1)) x0 (tail_zero _) (ones i.unop)

lemma germ_compat {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (D ⋙ atPoint X x0).map f (germOnes i) = germOnes j := by
  let f' : P i.unop ⟶ P j.unop := (T i.unop j.unop).hom
  change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x0).map f'
    ((P i.unop).germ _ _ _ (ones i.unop)) = _
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change (P j.unop).germ (tail (i.unop+1)) x0 (tail_zero _)
    (f'.app (op (tail (i.unop+1))) (ones i.unop)) =
    (P j.unop).germ (tail (j.unop+1)) x0 (tail_zero _) (ones j.unop)
  have ht : tail (i.unop+1) ≤ tail (j.unop+1) := by
    intro k hk
    change ℕ at k
    change pt k ∈ tail _ at hk
    change pt k ∈ tail _
    rw [mem_tail] at hk ⊢
    have h := f.unop.le
    omega
  refine TopCat.Presheaf.germ_ext (P j.unop) (tail (i.unop+1)) (tail_zero _)
    (𝟙 _) (homOfLE ht) ?_
  change cut (m:=j.unop) (le_refl _) (cut (m:=j.unop) (le_refl _) (ones i.unop)) =
    cut (m:=j.unop) ht (ones j.unop)
  apply Subtype.ext
  funext k
  rw [cut_val, cut_val, cut_val]
  classical
  by_cases hk : k < j.unop
  · have hi : k < i.unop := lt_of_lt_of_le hk f.unop.le
    simp [hk, hi, tail_zero, ones]
  · simp [hk]

end OMA.P_mo_378032

open OMA.P_mo_378032

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_378032.main := by
  classical
  refine ⟨X, x0, D, ?_, ?_⟩
  · intro i j f
    exact ⟨T j.unop i.unop, (T_comp _ _ _ (Or.inr f.unop.le)).trans (T_id _)⟩
  · intro hs
    let F := D ⋙ atPoint X x0
    have hl := isLimitOfPreserves (forget AddCommGrpCat) (limit.isLimit F)
    obtain ⟨y, hy, _⟩ := (Types.isLimit_iff _).mp ⟨hl⟩ (fun i => germOnes i)
      (fun f => germ_compat f)
    obtain ⟨z, hz⟩ := hs y
    obtain ⟨U, hU, a, ha⟩ := (limit D).presheaf.exists_germ_eq z
    have ho := U.isOpen
    change ((U : Set X) = ∅ ∨ (x0 ∈ U ∧ ∃ n : ℕ, ∀ k ≥ n, pt k ∈ U)) at ho
    rcases ho with he | ⟨_, N, hN⟩
    · change x0 ∈ (U : Set X) at hU
      rw [he] at hU
      exact hU
    let i : ℕᵒᵖ := op (N+1)
    have e := congrArg (fun b => limit.π F i b) hz
    change (limit.π F i) (comparison X x0 D z) = (limit.π F i) y at e
    have hproj : comparison X x0 D ≫ limit.π F i = (atPoint X x0).map (limit.π D i) :=
      limit.lift_π _ _
    rw [← ConcreteCategory.comp_apply, hproj] at e
    have hyi : limit.π F i y = germOnes i := hy i
    rw [hyi] at e
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x0).map (limit.π D i).hom z =
      germOnes i at e
    rw [← ha, TopCat.Presheaf.stalkFunctor_map_germ_apply] at e
    obtain ⟨W, hW, p, q, eq⟩ := (P i.unop).germ_eq x0 hU (tail_zero _) _ _ e
    have eqv := congrArg (fun b : G i.unop W => b.val N) eq
    let b : G i.unop U := (limit.π D i).hom.app (op U) a
    change (cut (m:=i.unop) p.le b).val N =
      (cut (m:=i.unop) q.le (ones i.unop)).val N at eqv
    rw [res_val _ _ hW, res_val _ _ hW] at eqv
    rw [gz b N (fun h => h.2.2 (hN (N+1) (by omega)))] at eqv
    simp [ones, i] at eqv
