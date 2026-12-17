import OMAReductions.R_arxiv_2603_05100_R1

namespace ChordalAux

open Classical

variable {V : Type} (G : SimpleGraph V)

def RX (X : Finset V) (u w : V) : Prop := G.Adj u w ∧ u ∈ X ∧ w ∈ X

lemma rtg_symm {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) :
    Relation.ReflTransGen (RX G X) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head ⟨hst.1.symm, hst.2.2, hst.2.1⟩ ih

lemma rtg_mem {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) (hu : u ∈ X) :
    w ∈ X := by
  induction h with
  | refl => exact hu
  | tail _ hst _ => exact hst.2.2

lemma rtg_path {X : Finset V} {u w : V} (h : Relation.ReflTransGen (RX G X) u w) (hu : u ∈ X) :
    ∃ (r : ℕ) (p : ℕ → V), p 0 = u ∧ p r = w ∧ (∀ i ≤ r, p i ∈ X) ∧
      ∀ i < r, G.Adj (p i) (p (i+1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail c d _ hst ih =>
    obtain ⟨r, p, h0, hr, hX, hadj⟩ := ih
    refine ⟨r+1, fun i => if i ≤ r then p i else d, ?_, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro i hi
      by_cases h : i ≤ r
      · simp only [h, if_true]; exact hX i h
      · simp only [h, if_false]; exact hst.2.2
    · intro i hi
      by_cases h : i + 1 ≤ r
      · simp only [h, if_true, show i ≤ r by omega]; exact hadj i (by omega)
      · have : i = r := by omega
        subst this
        simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
        rw [hr]; exact hst.1

def IsPathIn (X : Finset V) (x y : V) (r : ℕ) (p : ℕ → V) : Prop :=
  p 0 = x ∧ p r = y ∧ (∀ i < r, G.Adj (p i) (p (i+1))) ∧ ∀ i, 0 < i → i < r → p i ∈ X

lemma short_adj {X : Finset V} {x y : V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G X x y r p)
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ r) (h : G.Adj (p i) (p j)) :
    IsPathIn G X x y (r - (j - i - 1)) (fun t => if t ≤ i then p t else p (t + (j - i - 1))) := by
  obtain ⟨h0, hr, hadj, hin⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · simp only [show ¬ r - (j - i - 1) ≤ i by omega, if_false]
    rw [show r - (j - i - 1) + (j - i - 1) = r by omega, hr]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · simp only [h1, show t ≤ i by omega, if_true]; exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [show t + 1 + (j - t - 1) = j by omega]; exact h
      · simp only [h1, show ¬ t ≤ i by omega, if_false]
        rw [show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht0 ht
    by_cases h1 : t ≤ i
    · simp only [h1, if_true]; exact hin t ht0 (by omega)
    · simp only [h1, if_false]; exact hin _ (by omega) (by omega)

lemma short_eq {X : Finset V} {x y : V} {r : ℕ} {p : ℕ → V} (hp : IsPathIn G X x y r p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ r) (h : p i = p j) :
    IsPathIn G X x y (r - (j - i)) (fun t => if t ≤ i then p t else p (t + (j - i))) := by
  obtain ⟨h0, hr, hadj, hin⟩ := hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h0]
  · by_cases hc : r - (j - i) ≤ i
    · simp only [hc, if_true]
      have : r - (j - i) = i := by omega
      rw [this, h, show j = r by omega, hr]
    · simp only [hc, if_false]
      rw [show r - (j - i) + (j - i) = r by omega, hr]
  · intro t ht
    by_cases h1 : t + 1 ≤ i
    · simp only [h1, show t ≤ i by omega, if_true]; exact hadj t (by omega)
    · by_cases h2 : t = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [show t + 1 + (j - t) = j + 1 by omega, h]; exact hadj j (by omega)
      · simp only [h1, show ¬ t ≤ i by omega, if_false]
        rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact hadj _ (by omega)
  · intro t ht0 ht
    by_cases h1 : t ≤ i
    · simp only [h1, if_true]; exact hin t ht0 (by omega)
    · simp only [h1, if_false]; exact hin _ (by omega) (by omega)

lemma sub_val_eq {k a b : ℕ} (ha : a < k) (hb : b < k) :
    (k - b + a) % k = if b ≤ a then a - b else k - b + a := by
  split_ifs with h
  · rw [show k - b + a = (a - b) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

lemma no_cycle
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    (k : ℕ) (hk : 4 ≤ k) (g : ℕ → V)
    (hinj : ∀ i j, i < k → j < k → g i = g j → i = j)
    (hadj : ∀ i j, i < k → j < k → (G.Adj (g i) (g j) ↔
      (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = k) ∨ (j = 0 ∧ i + 1 = k)))) : False := by
  have e : SimpleGraph.cycleGraph k ↪g G :=
    { toFun := fun a => g a.val
      inj' := fun a b hab => Fin.ext (hinj a.val b.val a.isLt b.isLt hab)
      map_rel_iff' := by
        intro a b
        show G.Adj (g a.val) (g b.val) ↔ _
        rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub,
          sub_val_eq a.isLt b.isLt, sub_val_eq b.isLt a.isLt]
        rw [hadj a.val b.val a.isLt b.isLt]
        have := a.isLt; have := b.isLt
        split_ifs <;> omega }
  exact (hG k hk).false e

/-- vertices of `U` outside the closed neighbourhood of `b` -/
noncomputable def Xs (U : Finset V) (b : V) : Finset V := U.filter (fun z => z ≠ b ∧ ¬ G.Adj b z)

noncomputable def Cs (U : Finset V) (a b : V) : Finset V :=
  (Xs G U b).filter (fun z => Relation.ReflTransGen (RX G (Xs G U b)) a z)

noncomputable def Ss (U : Finset V) (a b : V) : Finset V :=
  U.filter (fun s => G.Adj b s ∧ ∃ c ∈ Cs G U a b, G.Adj s c)

lemma rtg_to_C {U : Finset V} {a b z : V} (ha : a ∈ Xs G U b)
    (h : Relation.ReflTransGen (RX G (Xs G U b)) a z) :
    Relation.ReflTransGen (RX G (Cs G U a b)) a z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d hac hst ih =>
    refine Relation.ReflTransGen.tail ih ⟨hst.1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hst.2.1, hac⟩
    · exact Finset.mem_filter.mpr ⟨hst.2.2, Relation.ReflTransGen.tail hac hst⟩

lemma C_conn {U : Finset V} {a b x y : V} (ha : a ∈ Xs G U b) (hx : x ∈ Cs G U a b)
    (hy : y ∈ Cs G U a b) : Relation.ReflTransGen (RX G (Cs G U a b)) x y :=
  (rtg_symm G (rtg_to_C G ha (Finset.mem_filter.mp hx).2)).trans
    (rtg_to_C G ha (Finset.mem_filter.mp hy).2)

lemma S_clique
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    {U : Finset V} {a b : V} (ha : a ∈ Xs G U b) :
    ∀ x ∈ Ss G U a b, ∀ y ∈ Ss G U a b, x ≠ y → G.Adj x y := by
  intro x hx y hy hne
  by_contra hxy
  obtain ⟨-, hbx, x', hx'C, hxx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨-, hby, y', hy'C, hyy'⟩ := Finset.mem_filter.mp hy
  obtain ⟨s, q, hq0, hqs, hqC, hqadj⟩ :=
    rtg_path G (C_conn G ha hx'C hy'C) hx'C
  have hex : ∃ r, ∃ p, IsPathIn G (Cs G U a b) x y r p := by
    refine ⟨s + 2, fun i => if i = 0 then x else if i ≤ s + 1 then q (i - 1) else y,
      ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [hq0, hxx']
      · by_cases h1 : i + 1 ≤ s + 1
        · simp only [h0, if_false, show i + 1 ≠ 0 by omega, h1, if_true,
            show i ≤ s + 1 by omega]
          rw [show i + 1 - 1 = i - 1 + 1 by omega]; exact hqadj _ (by omega)
        · have : i = s + 1 := by omega
          subst this
          simp only [h0, if_false, le_refl, if_true, show s + 1 + 1 ≠ 0 by omega,
            show ¬ s + 1 + 1 ≤ s + 1 by omega]
          rw [show s + 1 - 1 = s by omega, hqs]; exact hyy'.symm
    · intro i hi0 hi
      simp only [show i ≠ 0 by omega, show i ≤ s + 1 by omega, if_true, if_false]
      exact hqC _ (by omega)
  classical
  obtain ⟨r, p, hp, hmin⟩ : ∃ r p, IsPathIn G (Cs G U a b) x y r p ∧
      ∀ m, (∃ p, IsPathIn G (Cs G U a b) x y m p) → r ≤ m :=
    ⟨Nat.find hex, (Nat.find_spec hex).choose, (Nat.find_spec hex).choose_spec,
      fun m hm => Nat.find_min' hex hm⟩
  have hp' := hp
  obtain ⟨h0, hr, hadj, hin⟩ := hp'
  have hr2 : 2 ≤ r := by
    by_contra hlt
    rcases (show r = 0 ∨ r = 1 by omega) with h | h
    · apply hne; rw [← h0, ← hr, h]
    · apply hxy; rw [← h0, ← hr, h]; exact hadj 0 (by omega)
  have M1 : ∀ i j, i + 2 ≤ j → j ≤ r → ¬ G.Adj (p i) (p j) := by
    intro i j hij hj h
    have := hmin _ ⟨_, short_adj G hp hij hj h⟩
    omega
  have M2 : ∀ i j, i < j → j ≤ r → p i ≠ p j := by
    intro i j hij hj h
    have := hmin _ ⟨_, short_eq G hp hij hj h⟩
    omega
  have hinX : ∀ i, 0 < i → i < r → p i ≠ b ∧ ¬ G.Adj b (p i) := by
    intro i h1 h2
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp (hin i h1 h2)).1).2
    exact this
  have hpb : ∀ i, i ≤ r → (G.Adj (p i) b ↔ (i = 0 ∨ i = r)) := by
    intro i hi
    constructor
    · intro h
      by_contra hc
      exact (hinX i (by omega) (by omega)).2 h.symm
    · rintro (h | h)
      · subst h; rw [h0]; exact hbx.symm
      · subst h; rw [hr]; exact hby.symm
  have hpb' : ∀ i, i ≤ r → p i ≠ b := by
    intro i hi h
    rcases (show i = 0 ∨ i = r ∨ (0 < i ∧ i < r) by omega) with h' | h' | h'
    · subst h'; rw [h0] at h; subst h; exact G.irrefl hbx
    · subst h'; rw [hr] at h; subst h; exact G.irrefl hby
    · exact (hinX i h'.1 h'.2).1 h
  have hpp : ∀ i j, i ≤ r → j ≤ r → (G.Adj (p i) (p j) ↔ (j = i + 1 ∨ i = j + 1)) := by
    intro i j hi hj
    constructor
    · intro h
      by_contra hc
      rcases (show i + 2 ≤ j ∨ j + 2 ≤ i ∨ i = j by omega) with h' | h' | h'
      · exact M1 i j h' hj h
      · exact M1 j i h' hi h.symm
      · subst h'; exact G.irrefl h
    · rintro (h | h)
      · subst h; exact hadj i (by omega)
      · subst h; exact (hadj j (by omega)).symm
  apply no_cycle G hG (r + 2) (by omega) (fun i => if i ≤ r then p i else b)
  · intro i j hi hj hij
    by_cases h1 : i ≤ r <;> by_cases h2 : j ≤ r <;> simp only [h1, h2, if_true, if_false] at hij
    · by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact M2 i j h h2 hij
      · exact M2 j i h h1 hij.symm
    · exact absurd hij (hpb' i h1)
    · exact absurd hij.symm (hpb' j h2)
    · omega
  · intro i j hi hj
    by_cases h1 : i ≤ r <;> by_cases h2 : j ≤ r <;> simp only [h1, h2, if_true, if_false]
    · rw [hpp i j h1 h2]; omega
    · rw [hpb i h1]; omega
    · rw [G.adj_comm, hpb j h2]; omega
    · simp only [SimpleGraph.irrefl, false_iff]; omega

def Simp (U : Finset V) (v : V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

def Dirac (U : Finset V) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) ∨
    ∃ c ∈ U, ∃ d ∈ U, c ≠ d ∧ ¬ G.Adj c d ∧ Simp G U c ∧ Simp G U d

lemma pick {K S U : Finset V} {k0 : V} (hk0 : k0 ∈ K)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    (hcl : ∀ c ∈ K, ∀ w ∈ U, G.Adj c w → w ∈ K ∨ w ∈ S)
    (hD : Dirac G (K ∪ S)) : ∃ c ∈ K, Simp G U c := by
  have transfer : ∀ c ∈ K, Simp G (K ∪ S) c → Simp G U c := by
    intro c hc hs x hx y hy hcx hcy hxy
    exact hs x (Finset.mem_union.mpr (hcl c hc x hx hcx)) y
      (Finset.mem_union.mpr (hcl c hc y hy hcy)) hcx hcy hxy
  rcases hD with hcomp | ⟨c, hc, d, hd, hcd, hnadj, hsc, hsd⟩
  · refine ⟨k0, hk0, ?_⟩
    intro x hx y hy hcx hcy hxy
    exact hcomp x (Finset.mem_union.mpr (hcl k0 hk0 x hx hcx)) y
      (Finset.mem_union.mpr (hcl k0 hk0 y hy hcy)) hxy
  · by_cases hcK : c ∈ K
    · exact ⟨c, hcK, transfer c hcK hsc⟩
    · by_cases hdK : d ∈ K
      · exact ⟨d, hdK, transfer d hdK hsd⟩
      · exfalso
        have hcS : c ∈ S := by
          rcases Finset.mem_union.mp hc with h | h
          · exact absurd h hcK
          · exact h
        have hdS : d ∈ S := by
          rcases Finset.mem_union.mp hd with h | h
          · exact absurd h hdK
          · exact h
        exact hnadj (hS c hcS d hdS hcd)

noncomputable def Ds (U : Finset V) (a b : V) : Finset V :=
  (U \ Ss G U a b).filter (fun z => Relation.ReflTransGen (RX G (U \ Ss G U a b)) b z)

lemma dirac (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) (U : Finset V) :
    Dirac G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  by_cases hcomp : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y
  · exact Or.inl hcomp
  right
  push Not at hcomp
  obtain ⟨a, haU, b, hbU, hab, hnab⟩ := hcomp
  have haX : a ∈ Xs G U b := Finset.mem_filter.mpr ⟨haU, hab, fun h => hnab h.symm⟩
  have haC : a ∈ Cs G U a b := Finset.mem_filter.mpr ⟨haX, Relation.ReflTransGen.refl⟩
  have hXU : Xs G U b ⊆ U := Finset.filter_subset _ _
  have hCX : Cs G U a b ⊆ Xs G U b := Finset.filter_subset _ _
  have hSU : Ss G U a b ⊆ U := Finset.filter_subset _ _
  have hDU : Ds G U a b ⊆ U := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hbD : b ∈ Ds G U a b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbU, ?_⟩, Relation.ReflTransGen.refl⟩
    intro h; exact G.irrefl (Finset.mem_filter.mp h).2.1
  have hbC : b ∉ Cs G U a b := fun h => (Finset.mem_filter.mp (hCX h)).2.1 rfl
  have hS := S_clique G hG haX
  -- closure of C
  have hclC : ∀ c ∈ Cs G U a b, ∀ w ∈ U, G.Adj c w → w ∈ Cs G U a b ∨ w ∈ Ss G U a b := by
    intro c hc w hw hcw
    have hcX := hCX hc
    by_cases hwX : w ∈ Xs G U b
    · left
      exact Finset.mem_filter.mpr ⟨hwX,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hc).2 ⟨hcw, hcX, hwX⟩⟩
    · right
      have hwb : w ≠ b := by
        rintro rfl; exact (Finset.mem_filter.mp hcX).2.2 hcw.symm
      have hbw : G.Adj b w := by
        by_contra h; exact hwX (Finset.mem_filter.mpr ⟨hw, hwb, h⟩)
      exact Finset.mem_filter.mpr ⟨hw, hbw, c, hc, hcw.symm⟩
  -- D avoids C
  have hDC : ∀ z ∈ Ds G U a b, z ∉ Cs G U a b := by
    intro z hz
    have hr := (Finset.mem_filter.mp hz).2
    induction hr with
    | refl => exact hbC
    | @tail c d _ hst ih =>
      intro hdC
      apply ih
      · exact Finset.mem_filter.mpr ⟨hst.2.1, by assumption⟩
      · rcases hclC d hdC c (Finset.mem_sdiff.mp hst.2.1).1 hst.1.symm with h | h
        · exact h
        · exact absurd h (Finset.mem_sdiff.mp hst.2.1).2
  have hclD : ∀ d ∈ Ds G U a b, ∀ w ∈ U, G.Adj d w → w ∈ Ds G U a b ∨ w ∈ Ss G U a b := by
    intro d hd w hw hdw
    by_cases hwS : w ∈ Ss G U a b
    · exact Or.inr hwS
    · left
      have hdY := (Finset.mem_filter.mp hd).1
      have hwY : w ∈ U \ Ss G U a b := Finset.mem_sdiff.mpr ⟨hw, hwS⟩
      exact Finset.mem_filter.mpr ⟨hwY,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hd).2 ⟨hdw, hdY, hwY⟩⟩
  have hDS : ∀ z ∈ Ds G U a b, z ∉ Ss G U a b := fun z hz =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
  have hlt1 : Cs G U a b ∪ Ss G U a b ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.union_subset (hCX.trans hXU) hSU)]
    refine ⟨b, hbU, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hbC h
    · exact G.irrefl (Finset.mem_filter.mp h).2.1
  have hlt2 : Ds G U a b ∪ Ss G U a b ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (Finset.union_subset hDU hSU)]
    refine ⟨a, haU, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hDC a h haC
    · exact hnab (Finset.mem_filter.mp h).2.1.symm
  obtain ⟨c, hc, hsc⟩ := pick G haC hS hclC (ih _ hlt1)
  obtain ⟨d, hd, hsd⟩ := pick G hbD hS hclD (ih _ hlt2)
  refine ⟨c, hXU (hCX hc), d, hDU hd, ?_, ?_, hsc, hsd⟩
  · rintro rfl; exact hDC c hd hc
  · intro h
    rcases hclC c hc d (hDU hd) h with h' | h'
    · exact hDC d hd h'
    · exact hDS d hd h'

def Cl (K : Finset V) : Prop := ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y

def Bags (U : Finset V) : Prop := ∃ (L : ℕ) (bag : ℕ → Finset V),
  (∀ i < L, bag i ⊆ U) ∧ (∀ i < L, (bag i).Nonempty) ∧ (∀ i < L, Cl G (bag i)) ∧
  (∀ K ⊆ U, K.Nonempty → Cl G K → ∃ i < L, K ⊆ bag i) ∧
  (∀ i < L, ∀ j < L, i ≠ j → ¬ bag i ⊆ bag j) ∧
  (∀ i < L, 0 < i → ∃ j < i, ∀ k < i, bag i ∩ bag k ⊆ bag j)

lemma simp_exists (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G))
    {U : Finset V} (hU : U.Nonempty) : ∃ v ∈ U, Simp G U v := by
  rcases dirac G hG U with h | ⟨c, hc, _, _, _, _, hsc, _⟩
  · obtain ⟨v, hv⟩ := hU
    exact ⟨v, hv, fun x hx y hy _ _ hxy => h x hx y hy hxy⟩
  · exact ⟨c, hc, hsc⟩

lemma bags (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) (U : Finset V) :
    Bags G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst hU
    refine ⟨0, fun _ => ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intros; omega)
    intro K hK hKne
    exact absurd (Finset.subset_empty.mp hK) hKne.ne_empty
  obtain ⟨v, hvU, hsv⟩ := simp_exists G hG hU
  obtain ⟨L, bag, hsub, hne, hcl, hcov, hinc, hrip⟩ := ih (U.erase v) (Finset.erase_ssubset hvU)
  let N := (U.erase v).filter (fun z => G.Adj v z)
  have hvb : ∀ i < L, v ∉ bag i := fun i hi h => (Finset.mem_erase.mp (hsub i hi h)).1 rfl
  have hNU : N ⊆ U.erase v := Finset.filter_subset _ _
  have hvN : v ∉ N := fun h => (Finset.mem_erase.mp (hNU h)).1 rfl
  have hclN : Cl G (insert v N) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp hy).2
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (Finset.mem_filter.mp hx).2.symm
      · exact hsv x (Finset.mem_erase.mp (hNU hx)).2 y (Finset.mem_erase.mp (hNU hy)).2
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
  have hKv : ∀ K ⊆ U, Cl G K → v ∈ K → K ⊆ insert v N := by
    intro K hK hKc hvK z hz
    by_cases hzv : z = v
    · rw [hzv]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hzv, hK hz⟩, hKc v hvK z hz (Ne.symm hzv)⟩)
  have hKnv : ∀ K ⊆ U, K.Nonempty → Cl G K → v ∉ K → ∃ i < L, K ⊆ bag i := by
    intro K hK hKne hKc hvK
    exact hcov K (fun z hz => Finset.mem_erase.mpr ⟨fun h => hvK (h ▸ hz), hK hz⟩) hKne hKc
  by_cases hA : ∃ j < L, bag j = N
  · obtain ⟨j, hjL, hjN⟩ := hA
    refine ⟨L, fun i => if i = j then insert v (bag i) else bag i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · intro i hi
      split_ifs
      · exact Finset.insert_subset hvU ((hsub i hi).trans (Finset.erase_subset _ _))
      · exact (hsub i hi).trans (Finset.erase_subset _ _)
    · intro i hi
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact hne i hi
    · intro i hi
      split_ifs with h
      · subst h; rw [hjN]; exact hclN
      · exact hcl i hi
    · intro K hK hKne hKc
      by_cases hvK : v ∈ K
      · refine ⟨j, hjL, ?_⟩
        simp only [if_true]; rw [hjN]; exact hKv K hK hKc hvK
      · obtain ⟨i, hi, hKi⟩ := hKnv K hK hKne hKc hvK
        refine ⟨i, hi, ?_⟩
        split_ifs
        · exact hKi.trans (Finset.subset_insert _ _)
        · exact hKi
    · intro i hi k hk hik
      have hb : ∀ t < L, bag t ⊆ (if t = j then insert v (bag t) else bag t) := by
        intro t _; split_ifs
        · exact Finset.subset_insert _ _
        · exact le_refl _
      by_cases hij : i = j
      · subst hij
        simp only [if_true, show k ≠ i from Ne.symm hik, if_false]
        intro h; exact hvb k hk (h (Finset.mem_insert_self _ _))
      · simp only [hij, if_false]
        intro h
        by_cases hkj : k = j
        · subst hkj
          simp only [if_true] at h
          apply hinc i hi k hk hik
          intro z hz
          rcases Finset.mem_insert.mp (h hz) with rfl | h'
          · exact absurd hz (hvb i hi)
          · exact h'
        · simp only [hkj, if_false] at h
          exact hinc i hi k hk hik h
    · intro i hi hi0
      obtain ⟨j', hj', hrip'⟩ := hrip i hi hi0
      refine ⟨j', hj', ?_⟩
      intro k hk z hz
      have hz' : z ∈ bag i ∩ bag k := by
        rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
        have h1' : z ∈ bag i ∨ z = v := by
          split_ifs at h1
          · rcases Finset.mem_insert.mp h1 with h | h
            · exact Or.inr h
            · exact Or.inl h
          · exact Or.inl h1
        have h2' : z ∈ bag k ∨ z = v := by
          split_ifs at h2
          · rcases Finset.mem_insert.mp h2 with h | h
            · exact Or.inr h
            · exact Or.inl h
          · exact Or.inl h2
        rcases h1' with h1' | rfl
        · rcases h2' with h2' | rfl
          · exact Finset.mem_inter.mpr ⟨h1', h2'⟩
          · exact absurd h1' (hvb i hi)
        · exfalso
          have hki : k ≠ i := by omega
          by_cases hij : i = j
          · subst hij
            simp only [hki, if_false] at h2
            exact hvb k (by omega) h2
          · simp only [hij, if_false] at h1
            exact hvb i hi h1
      have := hrip' k hk hz'
      split_ifs
      · exact Finset.mem_insert_of_mem this
      · exact this
  · push Not at hA
    refine ⟨L + 1, fun i => if i = L then insert v N else bag i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try dsimp only
    · intro i hi
      split_ifs
      · exact Finset.insert_subset hvU (hNU.trans (Finset.erase_subset _ _))
      · exact (hsub i (by omega)).trans (Finset.erase_subset _ _)
    · intro i hi
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact hne i (by omega)
    · intro i hi
      split_ifs
      · exact hclN
      · exact hcl i (by omega)
    · intro K hK hKne hKc
      by_cases hvK : v ∈ K
      · exact ⟨L, by omega, by simp only [if_true]; exact hKv K hK hKc hvK⟩
      · obtain ⟨i, hi, hKi⟩ := hKnv K hK hKne hKc hvK
        exact ⟨i, by omega, by simp only [show i ≠ L by omega, if_false]; exact hKi⟩
    · intro i hi k hk hik
      by_cases hiL : i = L
      · subst hiL
        simp only [if_true, show k ≠ i by omega, if_false]
        intro h; exact hvb k (by omega) (h (Finset.mem_insert_self _ _))
      · simp only [hiL, if_false]
        by_cases hkL : k = L
        · subst hkL
          simp only [if_true]
          intro h
          have hiN : bag i ⊆ N := by
            intro z hz
            rcases Finset.mem_insert.mp (h hz) with rfl | h'
            · exact absurd hz (hvb i (by omega))
            · exact h'
          obtain ⟨z, hz⟩ := hne i (by omega)
          obtain ⟨j', hj', hNj⟩ := hcov N (hNU) ⟨z, hiN hz⟩ (fun x hx y hy hxy =>
            hclN x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          by_cases hij' : i = j'
          · subst hij'
            exact hA i hj' (Finset.Subset.antisymm hiN hNj)
          · exact hinc i (by omega) j' hj' hij' (hiN.trans hNj)
        · simp only [hkL, if_false]
          exact hinc i (by omega) k (by omega) hik
    · intro i hi hi0
      by_cases hiL : i = L
      · subst hiL
        rcases N.eq_empty_or_nonempty with hN0 | hN0
        · refine ⟨0, hi0, ?_⟩
          intro k hk z hz
          simp only [if_true, show k ≠ i by omega, if_false, hN0] at hz
          rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
          have hzv : z = v := by simpa using h1
          rw [hzv] at h2
          exact absurd h2 (hvb k (by omega))
        · obtain ⟨j', hj', hNj⟩ := hcov N (hNU) hN0 (fun x hx y hy hxy =>
            hclN x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          refine ⟨j', hj', ?_⟩
          intro k hk z hz
          simp only [if_true, show k ≠ i by omega, show j' ≠ i by omega, if_false] at hz ⊢
          rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
          rcases Finset.mem_insert.mp h1 with rfl | h1
          · exact absurd h2 (hvb k (by omega))
          · exact hNj h1
      · obtain ⟨j', hj', hrip'⟩ := hrip i (by omega) hi0
        refine ⟨j', hj', ?_⟩
        intro k hk
        simp only [hiL, show k ≠ L by omega, show j' ≠ L by omega, if_false]
        exact hrip' k hk

theorem final {n : ℕ} (G : SimpleGraph (Fin n)) (hne : G ≠ ⊤)
    (hG : ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)) :
    ∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j) := by
  obtain ⟨L, bag, -, -, hcl, hcov, hinc, hrip⟩ := bags G hG Finset.univ
  have hxy : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    apply hne
    ext x y
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h' => G.ne_of_adj h', h x y⟩
  have hsing : ∀ x : Fin n, ∃ i < L, x ∈ bag i := by
    intro x
    obtain ⟨i, hi, h⟩ := hcov {x} (Finset.subset_univ _) (Finset.singleton_nonempty _)
      (by intro a ha b hb hab; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
          exact absurd rfl hab)
    exact ⟨i, hi, h (Finset.mem_singleton_self _)⟩
  have hL : 2 ≤ L := by
    obtain ⟨x, y, hxy, hnadj⟩ := hxy
    obtain ⟨i, hi, hxi⟩ := hsing x
    obtain ⟨j, hj, hyj⟩ := hsing y
    by_contra h
    have : i = j := by omega
    subst this
    exact hnadj (hcl i hi x hxi y hyj hxy)
  refine ⟨L - 2, fun i => bag i.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx y hy hxy
    exact hcl i.val (by omega) x hx y hy hxy
  · intro x y hadj
    obtain ⟨i, hi, h⟩ := hcov {x, y} (Finset.subset_univ _) (Finset.insert_nonempty _ _) (by
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab)
    exact ⟨⟨i, by omega⟩, h (by simp), h (by simp)⟩
  · intro x
    obtain ⟨i, hi, h⟩ := hsing x
    exact ⟨⟨i, by omega⟩, h⟩
  · intro i j hij
    exact hinc i.val (by omega) j.val (by omega) (fun h => hij (Fin.ext h))
  · intro i hi
    obtain ⟨j, hj, h⟩ := hrip i.val (by omega) hi
    refine ⟨⟨j, by omega⟩, Fin.mk_lt_of_lt_val hj, ?_⟩
    intro k hk z hz
    have h2 := @h k.val hk z
    simp only [Finset.mem_inter] at h2 hz
    exact h2 hz

end ChordalAux

theorem OMA.solution : OMA.R_arxiv_2603_05100_R1.H2 := by
  intro n G hne hch
  exact ChordalAux.final G hne hch
